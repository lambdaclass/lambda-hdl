#!/usr/bin/env python3
"""Prove, emit, and compare alternative implementations of a combinational Study."""
import argparse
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


def run(source, out, liberty):
    out.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=out.resolve(), prefix="run-"))
    print(f"Experiment directory {work}", flush=True)
    driver = work / "Experiment.lean"
    driver.write_text(source.read_text() + "\n#export_study study\n")
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", driver, work], check=True)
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
    frontier = [c["name"] for c in candidates
                if not any(dominates(other["cost"], c["cost"]) for other in candidates)]
    report = {
        "lean": subprocess.check_output(["lake", "env", "lean", "--version"], text=True).strip(),
        "yosys": subprocess.check_output(["yosys", "-V"], text=True).strip(),
        "experiment_sha256": digest(driver),
        "liberty_sha256": digest(work / "cells.lib") if liberty else None,
        "candidates": candidates, "pareto": frontier,
    }
    (work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    for c in candidates:
        print(c["name"], c["cost"])
    print("Pareto frontier:", ", ".join(frontier))
    return work


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", type=Path, help="Lean file defining a top-level 'study'")
    p.add_argument("--out", type=Path, default=Path("gen/explore"), help="parent of fresh run directories")
    p.add_argument("--liberty", type=Path, help="map with ABC using this Liberty corner")
    args = p.parse_args()
    run(args.study, args.out, args.liberty)
