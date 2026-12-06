"""Local, offline index of LambdaHDL evidence produced by the existing tools."""
from .workbench import def_view
from datetime import datetime, timezone
from html import escape
import json
import math
import os
import re
from pathlib import Path
import subprocess
import tempfile
from urllib.parse import quote
import webbrowser
import xml.etree.ElementTree as ET


TARGETS = {"audit": "Lean axiom audit", "bmc": "Z3, Spacer, covers and mutants",
           "lec": "Sequential RTL equivalence", "asic": "Sky130 flow through gate-level simulation"}


def revision(root):
    commit = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=root,
                            capture_output=True, text=True, check=False)
    if commit.returncode:
        return ""
    state = subprocess.run(["git", "status", "--porcelain"], cwd=root,
                           capture_output=True, text=True, check=False)
    return commit.stdout.strip()[:12] + (" (working tree)" if state.stdout.strip() else "")


def record_check(root, target, directory):
    directory.mkdir(parents=True, exist_ok=True)
    before = revision(root)
    started = datetime.now(timezone.utc).isoformat(timespec="seconds")
    with tempfile.NamedTemporaryFile(dir=directory, prefix=target + "-", suffix=".log", delete=False) as log:
        result = subprocess.run(["make", target], cwd=root, stdout=log, stderr=subprocess.STDOUT)
    after = revision(root)
    record = {"revision": before if before == after else before + " → " + after, "limited": target == "asic" and os.getenv("ASIC_SKIP_PNR") == "1",
              "target": target, "started": started, "exit_code": result.returncode,
              "log": Path(log.name).name}
    with tempfile.NamedTemporaryFile(mode="w", dir=directory, delete=False) as f:
        json.dump(record, f)
    os.replace(f.name, directory / (target + ".json"))
    return result.returncode


def signal_layers(path):
    """Display regular routed nets from the final DEF alongside the full KLayout render."""
    geo = def_view(path)
    groups = {}
    for _, layer, points in geo["wires"]:
        groups.setdefault(layer, []).append("M" + " ".join(f"{x},{-y}" for x, y in points))
    colors = ["#9aabc2", "#68dbcd", "#cea8ef", "#ffbb74", "#ef91ae", "#a7da82"]
    controls, paths = [], []
    for i, layer in enumerate(sorted(groups)):
        color = colors[i % len(colors)]
        controls.append(f'<label><input type="checkbox" checked data-index="{i}">{escape(layer)}</label>')
        paths.append(f'<path stroke="{color}" d="{" ".join(groups[layer])}"/>')
    x, y, right, top = geo["die"]
    return ('<details id="sky-map"><summary>Inspect routed signal layers</summary>'
            + f'<p>{len(groups)} layers · {geo["wire_um"]:,.1f} µm of signal routes · {len(geo["vias"]):,} vias</p>'
            + " ".join(controls) + f'<svg viewBox="{x} {-top} {right-x} {top-y}" role="img" aria-label="Sky130 routed signals" '
            + f'fill="none" stroke-width="{geo["units"] * 0.20}">' + "".join(paths) + '</svg></details>')


def page(root, output, explore):
    asic = root / "build/asic"
    final = asic / "tt_project/src/runs/lambdahdl/final"
    evidence = root / "build/cockpit/checks"

    def url(path):
        return escape(quote(os.path.relpath(path, output.parent)), quote=True)

    def link(path, label):
        return f'<a href="{url(path)}">{escape(label)}</a>'

    def status(value):
        style = {"Passed": "pass", "Failed": "fail", "Violations": "fail"}.get(value, "missing")
        return f'<span class="{style}">{value}</span>'

    def row(name, value, detail):
        return f'<tr><th>{escape(name)}</th><td>{status(value)}</td><td>{detail}</td></tr>'

    checks = []
    for target, name in TARGETS.items():
        record = evidence / (target + ".json")
        try:
            item = json.loads(record.read_text())
            log = evidence / Path(item["log"]).name
            if item["target"] != target or type(item["exit_code"]) is not int or not log.is_file():
                raise ValueError("Incomplete record")
            verdict = "Failed" if item["exit_code"] else ("Partial" if item.get("limited") else "Passed")
            label = str(item["started"]) + " · " + item.get("revision", "") + " · log"
            checks.append(row(name, verdict, link(log, label)))
        except FileNotFoundError:
            checks.append(row(name, "Unrecorded", f'<code>lambda-hdl ui --check {target}</code>'))
        except (ValueError, KeyError, TypeError):
            checks.append(row(name, "Unreadable", link(record, "Inspect record")))

    report = asic / "signoff.rpt"
    physical = {}
    if report.is_file():
        for line in report.read_text().splitlines():
            if line.startswith("  ") and ":" in line:
                key, value = line.strip().split(":", 1)
                physical[key.strip()] = value.strip()

    metrics = "".join(f'<div><dt>{escape(k)}</dt><dd>{escape(physical.get(k, "Unrecorded"))}</dd></div>'
                      for k in ("std-cell instances", "std-cell area", "clock period constraint",
                                "setup WS worst corner", "hold WS worst corner"))
    for key in ("routing DRC errors", "Magic DRC errors", "KLayout DRC errors", "LVS errors (Netgen)",
                "setup / hold violations", "max slew / cap / fanout"):
        value = physical.get(key, "")
        fields = [field.strip() for field in value.split("/")]
        expected = {"setup / hold violations": 2, "max slew / cap / fanout": 3}.get(key, 1)
        verdict = "Unrecorded"
        if len(fields) == expected and all(field.isdecimal() for field in fields):
            verdict = "Passed" if all(int(field) == 0 for field in fields) else "Violations"
        elif value.startswith("not run"):
            verdict = "Skipped"
        checks.append(row(key, verdict, escape(value or "—")))

    for name, suffix, success in [
        ("Post-route induction", "induct", r"Of those cells [1-9][0-9]* are proven and 0 are unproven"),
        ("Post-route 24-cycle miter", "miter", r"SAT proof finished - no model found: SUCCESS"),
        ("Post-route mutant rejected", "mutant", r"ERROR: Called with -verify and proof did fail"),
    ]:
        path = final / "nl" / f"lec_postroute_{suffix}.log"
        verdict, detail = "Unrecorded", "—"
        if path.is_file():
            text = path.read_text(errors="replace")
            matched = re.search(success, text)
            if "ERROR:" in text and suffix != "mutant":
                verdict = "Failed"
            elif matched:
                verdict = "Passed"
            else:
                verdict = "Inconclusive"
            detail = link(path, path.name)
        checks.append(row(name, verdict, detail))

    path = asic / "postroute-cocotb.xml"
    verdict, detail = "Unrecorded", "—"
    if path.is_file():
        detail = link(path, path.name)
        try:
            cases = ET.parse(path).findall(".//testcase")
            if any(case.find(tag) is not None for case in cases for tag in ("failure", "error")):
                verdict = "Failed"
            elif cases and all(case.find("skipped") is None for case in cases):
                verdict = "Passed"
            else:
                verdict = "Incomplete"
        except ET.ParseError:
            verdict = "Unreadable"
    checks.append(row("Post-route gate simulation", verdict, detail))

    # check_metrics writes signoff.rpt before its final pass/fail decision.
    # The recorded exit code above is the whole-flow verdict.
    previews = sorted((final / "render").glob("*.png"))
    layout = "".join(f'<a href="{url(p)}"><img src="{url(p)}" alt="KLayout render of {escape(p.stem)}"></a>'
                     for p in previews) or '<p>KLayout preview unavailable.</p>'
    artifacts = [report, final / "metrics.json", *sorted(asic.glob("*.gds"))]
    if report.is_file():
        stamp = datetime.fromtimestamp(report.stat().st_mtime, timezone.utc).isoformat(timespec="seconds")
        layout += f"<p>Signoff report modified {stamp}</p>"
    layout += " ".join(link(p, p.name) for p in artifacts if p.is_file())

    routed_def = next((final / "def").glob("*.def"), None)
    if routed_def:
        layout += signal_layers(routed_def) + link(routed_def, "Download routed DEF")

    studies = []
    if (explore / "report.json").is_file():
        runs = [explore]
    else:
        runs = sorted(explore.glob("run-*"), reverse=True, key=lambda p: p.stat().st_mtime)
    for run in runs:
        routed = run / "route/report.json"
        data = routed if routed.is_file() else run / "report.json"
        if not data.is_file():
            continue
        title = f'<h3>{link(data, run.name)}</h3>'
        try:
            studies.append(title + plot(json.loads(data.read_text()), routed.is_file(), len(studies)))
        except (KeyError, TypeError, ValueError, IndexError):
            studies.append(title + "<p>Unreadable exploration report.</p>")
        inspector = run / "route/index.html"
        if inspector.is_file():
            studies[-1] += link(inspector, "Inspect routed layouts →")
    template = Path(__file__).with_name("cockpit.html").read_text()
    return template.format(layout=layout, metrics=metrics, checks="".join(checks),
                           studies="".join(studies) or "<p>No exploration reports found.</p>")


def plot(report, routed, index):
    candidates = report["candidates"]
    if not candidates:
        return "<p>No measured candidates.</p>"
    mapped = "cell_area" in candidates[0]["cost"]
    xkey, xlabel = ("cell_area", "Mapped area") if mapped else ("generic_cells", "Generic cells")
    ykey, ylabel = ("logic_levels", "Logic levels")
    if mapped:
        ykey, ylabel = ("extracted_delay_ps", "Routed delay (ps)") if routed else ("abc_delay_ps", "Synthesis delay (ps)")
    points = [(r["name"], float(r["cost"][xkey]), float(r["cost"][ykey])) for r in candidates]
    if not all(math.isfinite(x) and math.isfinite(y) for _, x, y in points):
        raise ValueError("Invalid cost")
    xs, ys = [x for _, x, _ in points], [y for _, _, y in points]
    def fraction(value, values):
        lo, hi = min(values), max(values)
        return (value - lo) / (hi - lo) if hi != lo else 0.5
    marks, rows = [], []
    for i, (name, x, y) in enumerate(points):
        px, py = 50 + fraction(x, xs)*355, 145 - fraction(y, ys)*115
        frontier = name in report["pareto"]
        anchor = f"candidate-{index}-{i}"
        title = escape(f"{name} · {x:g} / {y:g}")
        marks.append(f'<a href="#{anchor}" aria-label="{title}"><circle cx="{px}" cy="{py}" r="5" '
                     f'fill="{"#9eecc0" if frontier else "#91afca"}"><title>{title}</title></circle></a>')
        rows.append(f'<tr id="{anchor}"><th>{escape(name)}</th><td>{x:g}</td><td>{y:g}</td>'
                    f'<td>{"Yes" if frontier else "—"}</td></tr>')
    return (f'<div class="study"><svg viewBox="0 0 445 185" aria-label="Candidate costs">'
            f'<path d="M40 16V155H420" fill="none" stroke="#798792"/><text x="14" y="13">{ylabel}</text>'
            f'<text x="340" y="178">{xlabel}</text>{"".join(marks)}</svg><div class="scroll"><table>'
            f'<thead><tr><th>Implementation</th><th>{xlabel}</th><th>{ylabel}</th><th>Frontier</th>'
            f'</tr></thead><tbody>{"".join(rows)}</tbody></table></div></div>')


def run_ui(args):
    root = args.root.resolve()
    output = (args.out or root / "build/cockpit/index.html").resolve()
    explore = (args.explore_dir or root / "gen/explore").resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    failed = False
    for target in dict.fromkeys(args.check):
        if record_check(root, target, root / "build/cockpit/checks"):
            failed = True
    output.write_text(page(root, output, explore))
    print(output.as_uri(), flush=True)
    if not args.no_open:
        webbrowser.open(output.as_uri())
    return int(failed)
