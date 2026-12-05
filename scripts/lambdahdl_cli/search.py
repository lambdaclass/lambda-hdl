"""Search a study's declared design space and retain independently verified measurements."""
import itertools
import json
import math
import os
import urllib.request

from .explore import ProofFailure, digest, emit, measure, pareto, run, verify


# Elaborate the builder type and parse the proof tactic in the baseline driver, before any model call.
STUDY_CHECKS = """
private def checkSearchBuilder {t : LambdaHDL.HType} (_ : LambdaHDL.Explore.Study t)
    (_ : List Nat → LambdaHDL.HExpr t) : Unit := ()
example := checkSearchBuilder study propose
example : Lean.MacroM (Lean.TSyntax `tactic) := `(tactic| prove_candidate)
"""


def load_space(source):
    path = source.with_suffix(".search.json")
    space = json.loads(path.read_text())
    if not isinstance(space, dict):
        raise ValueError(f"{path} must contain a search space object")
    parameters = space.get("parameters")
    if not isinstance(space.get("description"), str) or not isinstance(parameters, list) or not parameters:
        raise ValueError(f"{path} needs a description and a nonempty parameters list")
    choices = {}
    for param in parameters:
        if not isinstance(param, dict):
            raise ValueError(f"invalid parameter in {path}: {param!r}")
        name, values = param.get("name"), param.get("choices")
        if (not isinstance(name, str) or not name or name in choices or not isinstance(values, list)
                or not values or not all(isinstance(v, str) for v in values) or len(set(values)) != len(values)):
            raise ValueError(f"invalid parameter in {path}: {param!r}")
        choices[name] = values
    return space["description"], choices


def propose(model, endpoint, context, choices):
    schema = {"type": "object", "properties": {key: {"type": "string", "enum": values}
                                               for key, values in choices.items()},
              "required": list(choices), "additionalProperties": False}
    instruction = ("Suggest one untried hardware configuration using the supplied parameter values. "
                   "Preserve the specified behavior and seek a Pareto improvement in the reported metrics. "
                   "Learn from failed proofs and measured costs. Return only the configuration as JSON.")
    data = {"model": model, "stream": False, "format": schema, "messages": [
        {"role": "system", "content": instruction},
        {"role": "user", "content": json.dumps(context)},
    ]}
    request = urllib.request.Request(endpoint.rstrip("/") + "/api/chat", data=json.dumps(data).encode(),
                                     headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=180) as response:
        body = json.load(response)
    message = body.get("message") if isinstance(body, dict) else None
    content = message.get("content") if isinstance(message, dict) else None
    if not isinstance(content, str):
        raise ValueError("Ollama response is missing message.content")
    return content


def indices(proposal, choices):
    if not isinstance(proposal, dict) or proposal.keys() != choices.keys():
        raise ValueError("expected exactly these parameters: " + ", ".join(choices))
    result = []
    for key, values in choices.items():
        if proposal[key] not in values:
            raise ValueError(f"{key} must be one of {values}")
        result.append(values.index(proposal[key]))
    return tuple(result)


def evaluate(work, body, settings, candidates, mapped):
    # The model controls only the validated integer literals in this driver.
    extension = ("\ndef trialStudy := { study with alternatives := "
                 f'[⟨"proposed", propose {list(settings)}, by prove_candidate⟩] }}\n')
    try:
        emit(work, body + extension, "trialStudy")
    except ProofFailure:
        log = (work / "lean.log").read_text()
        return {"status": "rejected", "stage": "lean", "detail": log.replace(str(work) + "/", "")[:1200]}
    if digest(work / "0.sv") != candidates[0]["rtl_sha256"]:
        raise ValueError(f"trial reference differs from the measured study in {work}")
    try:
        verify(work, 1)
    except RuntimeError:
        log = (work / "equivalence-1.log").read_text()
        if "proof did fail" not in log.lower():
            raise
        return {"status": "rejected", "stage": "rtl", "detail": "RTL equivalence failed; see equivalence-1.log"}
    fingerprint = digest(work / "1.sv")
    for candidate in candidates:
        if candidate["rtl_sha256"] == fingerprint:
            return {"status": "verified", "rtl_sha256": fingerprint, "cost": candidate["cost"],
                    "cost_reused_from": candidate["name"]}
    if mapped:
        (work / "cells.lib").symlink_to(work.parent / "cells.lib")
    return {"status": "verified", "rtl_sha256": fingerprint, "cost": measure(work, 1, mapped)}


def checkpoint(work, report):
    temp = work / "search.tmp"
    temp.write_text(json.dumps(report, indent=2) + "\n")
    os.replace(temp, work / "search.json")


def search(source, out, liberty, *, model, endpoint, trials, replay, exhaustive=False, route_platform=None):
    description, choices = load_space(source)
    # Freeze the reference, driver and Liberty corner before the first request.
    total = math.prod(map(len, choices.values()))
    offline = None
    mode = "ollama"
    limit = trials or 5
    if exhaustive:
        mode = "enumerate"
        points = itertools.product(*choices.values())
        offline = (json.dumps(dict(zip(choices, point))) for point in points)
        limit = min(trials or total, total)
    elif replay is not None:
        mode = "replay"
        lines = replay.read_text().splitlines()
        if not lines:
            raise ValueError("the replay file contains no proposals")
        offline = iter(lines)
        limit = min(trials or len(lines), len(lines))
    work = run(source, out, liberty, study_checks=STUDY_CHECKS)
    baseline = json.loads((work / "report.json").read_text())
    body = (work / "Experiment.lean").read_text().removesuffix(STUDY_CHECKS + "\n#export_study study\n")
    candidates = list(baseline["candidates"])
    report = {"mode": mode, "model": model, "space_size": total, "settings_tried": 0, "description": description, "parameters": choices,
              "baseline_report": "report.json", "attempts": [], "candidates": candidates, "pareto": pareto(candidates)}
    seen = set()
    checkpoint(work, report)
    for n in range(1, limit + 1):
        if offline is None and len(seen) == total:
            break
        trial = work / f"trial-{n}"
        trial.mkdir()
        if offline is None:
            context = {"study": description, "parameters": choices, "previous_attempts": report["attempts"],
                       "measured": candidates, "pareto": report["pareto"]}
            (trial / "request.json").write_text(json.dumps(context, indent=2) + "\n")
            raw = propose(model, endpoint, context, choices)
        else:
            raw = next(offline)
        (trial / "response.txt").write_text(raw)
        attempt = {"trial": n}
        try:
            config = json.loads(raw)
            attempt["settings"] = config
            settings = indices(config, choices)
        except ValueError as exc:
            attempt.update(status="rejected", stage="parameters", detail=str(exc))
        else:
            if settings in seen:
                attempt.update(status="duplicate")
            else:
                seen.add(settings)
                attempt.update(evaluate(trial, body, settings, candidates, liberty is not None))
        if attempt["status"] == "verified":
            name = trial.name
            while any(c["name"] == name for c in candidates):
                name += "-proposed"
            candidates.append({"name": name, "rtl_sha256": attempt["rtl_sha256"], "cost": attempt["cost"]})
            attempt["name"] = name
            report["pareto"] = pareto(candidates)
        report["settings_tried"] = len(seen)
        report["attempts"].append(attempt)
        checkpoint(work, report)
        # One JSON value per line, including a recoverable rejected value for malformed replies.
        with (work / "proposals.jsonl").open("a") as output:
            output.write(json.dumps(attempt.get("settings", raw)) + "\n")
        print(f"Trial {n}: {attempt['status']}", attempt.get("cost", attempt.get("stage", "")), flush=True)
    print(f"Distinct settings tried: {len(seen)}/{total}")
    print("Pareto frontier:", ", ".join(report["pareto"]))
    print(f"Search report: {work / 'search.json'}")
    if route_platform:
        from .route import route_finalists
        route_finalists(work, report, route_platform)
    return any(a["status"] == "verified" for a in report["attempts"])
