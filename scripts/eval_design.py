#!/usr/bin/env python3
"""
LambdaHDL Verified Hardware Synthesis Loop Evaluator (`eval_design.py`)

Runs a fail-closed verification + real post-route Lattice ECP5 PPA pipeline on any
generated LambdaHDL design and outputs structured machine-readable JSON for autonomous
AI chip-design loops (CEGIS counterexample feedback + post-route critical-path analysis).
"""

import argparse
import glob
import json
import os
import re
import subprocess
import sys
from pathlib import Path


def run_cmd(cmd, timeout=120):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "TIMEOUT"


def run_z3_file(path: Path, expected: str):
    rc, out, err = run_cmd(["z3", str(path)], timeout=60)
    combined = (out + err).strip()
    lines = [ln.strip() for ln in combined.splitlines() if ln.strip()]
    first = lines[0] if lines else ""
    ok = (rc == 0) and (first == expected) and (err.strip() == "")
    res = {"file": str(path), "expected": expected, "result": first or combined, "rc": rc, "ok": ok}
    if not ok and first == "sat" and len(lines) > 1:
        res["counterexample_raw"] = "\n".join(lines[1:])[:2000]
    return res


def run_rtl_lec(design: str, gen_dir: Path, is_autopipe: bool):
    sv_direct = gen_dir / f"{design}.sv"
    sv_firtool = gen_dir / f"{design}_firtool.sv"
    if not sv_direct.exists() or not sv_firtool.exists():
        return {"ok": False, "skipped": True, "reason": "missing .sv or _firtool.sv"}
    if is_autopipe:
        script = (
            f"read_verilog -sv -DSYNTHESIS {sv_direct}; prep -top {design}; opt; rename {design} gold; design -stash gold; "
            f"read_verilog -sv -DSYNTHESIS {sv_firtool}; prep -top {design}; opt; rename {design} gate; "
            f"design -copy-from gold -as gold gold; equiv_make gold gate equiv; prep -top equiv; "
            f"equiv_simple -undef; equiv_induct -undef; equiv_status -assert"
        )
    else:
        script = (
            f"read_verilog -sv -DSYNTHESIS {sv_direct}; prep -top {design}; memory_map; flatten; rename {design} gold; design -stash gold; "
            f"read_verilog -sv -DSYNTHESIS {sv_firtool}; prep -top {design}; memory_map; flatten; rename {design} gate; "
            f"design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; "
            f"hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"
        )
    rc, _, err = run_cmd(["yosys", "-q", "-p", script], timeout=90)
    return {"ok": rc == 0, "method": "equiv_induct" if is_autopipe else "sat_miter_seq8", "rc": rc, "err": err.strip()[:300]}


def run_ecp5_synth_and_gate_lec(design: str, gen_dir: Path, sv_override: Path = None):
    sv_path = sv_override if sv_override else (gen_dir / f"{design}.sv")
    json_path = gen_dir / f"{design}_eval_ecp5.json"
    gates_path = gen_dir / f"{design}_eval_ecp5_gates.v"
    if not sv_path.exists():
        return {"synth_ok": False, "gate_lec_ok": False, "reason": f"missing {sv_path}"}
    synth_script = (
        f"read_verilog -sv -DSYNTHESIS {sv_path}; "
        f"synth_ecp5 -top {design} -json {json_path}; "
        f"write_verilog -noattr {gates_path}"
    )
    rc_s, _, err_s = run_cmd(["yosys", "-q", "-p", synth_script], timeout=90)
    if rc_s != 0:
        return {"synth_ok": False, "gate_lec_ok": False, "rc": rc_s, "err": err_s.strip()[:300]}

    # Prove RTL === post-synth_ecp5 gate-level netlist using Yosys ECP5 cell simulation models!
    lec_script = (
        f"read_verilog -sv -DSYNTHESIS {sv_path}; prep -top {design}; memory_map; flatten; rename {design} gold; design -stash gold; "
        f"read_verilog +/ecp5/cells_sim.v; read_verilog {gates_path}; "
        f"hierarchy -top {design}; proc; memory_map; flatten; opt; rename {design} gate; "
        f"design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; "
        f"hierarchy -top miter; sat -verify -prove-asserts -prove-skip 1 -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"
    )
    rc_l, _, err_l = run_cmd(["yosys", "-q", "-p", lec_script], timeout=90)
    return {
        "synth_ok": True,
        "gate_lec_ok": rc_l == 0,
        "json_path": str(json_path),
        "gates_path": str(gates_path),
        "gate_lec_err": "" if rc_l == 0 else err_l.strip()[:300],
    }


def run_nextpnr_ecp5(json_path: Path, freq_mhz: float = 100.0):
    rc, out, err = run_cmd(
        ["nextpnr-ecp5", "--85k", "--package", "CABGA381", "--json", str(json_path),
         "--out-of-context", "--freq", str(freq_mhz)],
        timeout=120,
    )
    log = out + "\n" + err
    fmax_matches = re.findall(r"Max frequency for clock '([^']+)':\s+([0-9.]+)\s+MHz", log)
    post_route_fmax = float(fmax_matches[-1][1]) if fmax_matches else None
    pre_route_fmax = float(fmax_matches[0][1]) if fmax_matches else None

    def grab_util(cell):
        m = re.search(rf"{cell}:\s+(\d+)/\s*(\d+)", log)
        return int(m.group(1)) if m else 0

    # Parse final post-route critical path
    crit_src = None
    crit_sink = None
    crit_total_ns = None
    crit_logic_ns = 0.0
    crit_route_ns = 0.0
    crit_nets = []
    # Grab last "Critical path report for clock" section
    sections = log.split("Critical path report for clock")
    if len(sections) > 1:
        tail = sections[-1].split("Info: Max frequency for clock")[0]
        for line in tail.splitlines():
            ms = re.search(r"clk-to-q\s+([0-9.]+)\s+([0-9.]+)\s+Source\s+(\S+)", line)
            if ms and crit_src is None:
                crit_src = ms.group(3)
            ml = re.search(r"logic\s+([0-9.]+)\s+([0-9.]+)\s+Source", line)
            if ml:
                crit_logic_ns += float(ml.group(1))
            mr = re.search(r"routing\s+([0-9.]+)\s+([0-9.]+)\s+Net\s+(\S+)", line)
            if mr:
                crit_route_ns += float(mr.group(1))
                crit_nets.append(mr.group(3))
            mk = re.search(r"setup\s+([0-9.]+)\s+([0-9.]+)\s+Source\s+(\S+)", line)
            if mk:
                crit_total_ns = float(mk.group(2))
                crit_sink = mk.group(3)

    return {
        "pnr_ok": rc == 0 and post_route_fmax is not None,
        "pre_route_fmax_mhz": pre_route_fmax,
        "post_route_fmax_mhz": post_route_fmax,
        "luts_trellis_comb": grab_util("TRELLIS_COMB"),
        "ffs_trellis_ff": grab_util("TRELLIS_FF"),
        "brams_dp16kd": grab_util("DP16KD"),
        "dsps_mult18x18d": grab_util("MULT18X18D"),
        "critical_path": {
            "source": crit_src,
            "sink": crit_sink,
            "total_ns": crit_total_ns,
            "logic_ns": round(crit_logic_ns, 3),
            "routing_ns": round(crit_route_ns, 3),
            "nets": crit_nets[:6],
        },
    }


def evaluate_design(design: str, gen_dir: Path, sv_override: Path = None, skip_pnr: bool = False):
    is_autopipe = "Pipe" in design
    z3_checks = []
    for suffix in ["bmc", "kind", "refine_base", "refine_kind"]:
        p = gen_dir / f"{design}_{suffix}.smt2"
        if p.exists():
            z3_checks.append(run_z3_file(p, "unsat"))
    for p_str in sorted(glob.glob(str(gen_dir / f"{design}_cover_*.smt2"))):
        z3_checks.append(run_z3_file(Path(p_str), "sat"))
    spacer_p = gen_dir / f"Spacer_{design}_chc.smt2"
    if spacer_p.exists():
        z3_checks.append(run_z3_file(spacer_p, "sat"))

    z3_all_ok = all(c["ok"] for c in z3_checks) if z3_checks else True

    if sv_override is not None:
        # Compare candidate SV against firtool golden reference!
        sv_firtool = gen_dir / f"{design}_firtool.sv"
        if sv_firtool.exists():
            script = (
                f"read_verilog -sv -DSYNTHESIS {sv_override}; prep -top {design}; memory_map; flatten; rename {design} gold; design -stash gold; "
                f"read_verilog -sv -DSYNTHESIS {sv_firtool}; prep -top {design}; memory_map; flatten; rename {design} gate; "
                f"design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; "
                f"hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"
            )
            rc, _, err = run_cmd(["yosys", "-q", "-p", script], timeout=90)
            rtl_lec = {"ok": rc == 0, "method": "sat_miter_seq8_candidate", "rc": rc, "err": err.strip()[:300]}
        else:
            rtl_lec = {"ok": False, "skipped": True, "reason": "no reference firtool SV"}
    else:
        rtl_lec = run_rtl_lec(design, gen_dir, is_autopipe)

    gate_res = run_ecp5_synth_and_gate_lec(design, gen_dir, sv_override=sv_override)
    pnr_res = None
    if not skip_pnr and gate_res.get("synth_ok"):
        pnr_res = run_nextpnr_ecp5(Path(gate_res["json_path"]))

    verified_pass = (
        z3_all_ok
        and bool(rtl_lec.get("ok"))
        and bool(gate_res.get("synth_ok"))
        and bool(gate_res.get("gate_lec_ok"))
        and (skip_pnr or bool(pnr_res and pnr_res.get("pnr_ok")))
    )

    return {
        "design": design,
        "sv_source": str(sv_override) if sv_override else str(gen_dir / f"{design}.sv"),
        "verified_pass": verified_pass,
        "z3_checks_count": len(z3_checks),
        "z3_all_ok": z3_all_ok,
        "z3_checks": z3_checks,
        "rtl_lec": rtl_lec,
        "gate_lec": gate_res,
        "ecp5_pnr": pnr_res,
    }


def main():
    ap = argparse.ArgumentParser(description="LambdaHDL fail-closed formal + ECP5 PPA JSON evaluator")
    ap.add_argument("design", help="Design module name in gen/")
    ap.add_argument("--gen-dir", default="gen")
    ap.add_argument("--sv", default=None, help="Optional candidate SystemVerilog file to evaluate against design spec")
    ap.add_argument("--skip-pnr", action="store_true")
    ap.add_argument("--json-out", default=None)
    args = ap.parse_args()

    res = evaluate_design(args.design, Path(args.gen_dir), Path(args.sv) if args.sv else None, args.skip_pnr)
    txt = json.dumps(res, indent=2)
    if args.json_out:
        Path(args.json_out).write_text(txt + "\n")
    print(txt)
    sys.exit(0 if res["verified_pass"] else 1)


if __name__ == "__main__":
    main()
