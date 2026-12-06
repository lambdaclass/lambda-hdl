#!/usr/bin/env python3
"""Prove, emit, and compare alternative implementations of a combinational Study."""
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def yosys(work, label, script):
    recipe = work / (label + ".ys")
    recipe.write_text(script + "\n")
    log = work / (label + ".log")
    with log.open("w") as output:
        result = subprocess.run(["yosys", "-Q", "-s", recipe.name], cwd=work,
                                stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"Yosys failed in {label}. See {log}")
    return log.read_text()


def verify(work, index):
    yosys(work, f"equivalence-{index}", f"""read_verilog -sv 0.sv
rename ExploreTop gold
read_verilog -sv {index}.sv
rename ExploreTop gate
miter -equiv -flatten gold gate miter
prep -top miter
check -assert
sat -verify -enable_undef -set-def-inputs -prove trigger 0 -show-inputs -show-outputs miter""")


def measure(work, index, mapped):
    stats_file = f"stat-{index}.json"
    mapping = ("abc -liberty cells.lib -script +strash;dch,-f;map;topo;stime"
               if mapped else "abc")
    stat_args = "-liberty cells.lib" if mapped else ""
    log = yosys(work, f"synth-{index}", f"""read_verilog -sv {index}.sv
hierarchy -check -top ExploreTop
synth -top ExploreTop -noabc
{mapping}
opt_clean
{f'write_verilog -noattr -noexpr -nohex mapped-{index}.v' if mapped else ''}
tee -o {stats_file} stat -json {stat_args}
{'' if mapped else 'ltp -noff'}""")
    stats = json.loads((work / stats_file).read_text())["modules"]["\\ExploreTop"]
    count = stats["num_cells"]
    if mapped:
        if count == 0:
            return {"cell_area": 0, "abc_delay_ps": 0}
        area = stats["area"]
        delay = re.search(r"^ABC: WireLoad.*?Delay\s*=\s*([\d.]+)\s+ps", log, re.M)
        if delay is None or area <= 0:
            raise ValueError(f"incomplete Liberty metrics in synth-{index}.log")
        return {"cell_area": area, "abc_delay_ps": float(delay[1])}
    depth = re.search(r"Longest topological path in ExploreTop \(length=(\d+)\)", log)
    if count and depth is None:
        raise ValueError(f"missing logic depth in synth-{index}.log")
    return {"generic_cells": count, "logic_levels": int(depth[1]) if count else 0}


def dominates(left, right):
    return (all(left[k] <= right[k] for k in right)
            and any(left[k] < right[k] for k in right))


class ProofFailure(ValueError):
    """Lean rejected a generated driver. The full diagnostic is in lean.log."""


def emit(work, body, declaration, *, allow_reference_only=False):
    driver = work / "Experiment.lean"
    suffix = " allow_reference_only" if allow_reference_only else ""
    driver.write_text(body + f"\n#export_study {declaration}{suffix}\n")
    with (work / "lean.log").open("w") as log:
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", driver, work],
                                stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        message = (work / "lean.log").read_text()[-2000:].strip()
        raise ProofFailure(f"{driver}\n{message}")


def pareto(candidates):
    return [c["name"] for c in candidates
            if not any(dominates(other["cost"], c["cost"]) for other in candidates)]


def discover(work, body, compare=False):
    driver = work / "Discover.lean"
    mode = "true" if compare else "false"
    driver.write_text(body + f"""
def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected one output directory"
  LambdaHDL.Explore.EGraph.discover study dir {mode}
""")
    with (work / "discover.log").open("w") as log:
        result = subprocess.run(["lake", "env", "lean", "--run", driver, work],
                                stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError((work / "discover.log").read_text()[-2000:].strip())
    return (work / "alternatives.lean").read_text()


def run(source, out, liberty, *, study_checks="", egraph=False, compare=False):
    out.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=out.resolve(), prefix="run-"))
    print(f"Experiment directory {work}", flush=True)
    body = source.read_text() + study_checks
    if egraph or compare:
        body = "import LambdaHDL.Explore.EGraph\n" + body
        emit(work, body + discover(work, body, compare), "egraphStudy", allow_reference_only=True)
    else:
        emit(work, body, "study")
    names = json.loads((work / "names.json").read_text())
    for i in range(1, len(names)):
        verify(work, i)
    if liberty:
        shutil.copyfile(liberty, work / "cells.lib")
    candidates = [
        {"name": name, "rtl_sha256": digest(work / f"{i}.sv"),
         "cost": measure(work, i, liberty is not None)}
        for i, name in enumerate(names)
    ]
    frontier = pareto(candidates)
    report = {
        "lean": subprocess.check_output(["lake", "env", "lean", "--version"], text=True).strip(),
        "yosys": subprocess.check_output(["yosys", "-V"], text=True).strip(),
        "experiment_sha256": digest(work / "Experiment.lean"),
        "liberty_sha256": digest(work / "cells.lib") if liberty else None,
        "candidates": candidates, "pareto": frontier,
    }
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    for c in candidates:
        print(c["name"], c["cost"])
    print("Pareto frontier:", ", ".join(frontier))
    return work
