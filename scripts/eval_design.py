#!/usr/bin/env python3
"""
LambdaHDL Verified Hardware Synthesis Loop Evaluator (`eval_design.py`)

Runs a fail-closed verification + multi-seed post-route Lattice ECP5 PPA pipeline on any
generated LambdaHDL design and outputs structured machine-readable JSON for autonomous
AI chip-design loops (tool-version provenance, CEGIS counterexample feedback, multi-seed
Fmax distribution, and Lean HModule critical-path signal attribution).
"""

import argparse
import glob
import json
import re
import statistics
import subprocess
import sys
from pathlib import Path


def run_cmd(cmd, timeout=120):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except FileNotFoundError:
        return 127, "", f"NOT_FOUND: {cmd[0]}"
    except subprocess.TimeoutExpired:
        return 124, "", "TIMEOUT"


def get_tool_versions():
    versions = {}
    for name, cmd in [
        ("yosys", ["yosys", "-V"]),
        ("nextpnr_ecp5", ["nextpnr-ecp5", "--version"]),
        ("firtool", ["firtool", "--version"]),
        ("z3", ["z3", "--version"]),
        ("ecppack", ["ecppack", "--help"]),
    ]:
        rc, out, err = run_cmd(cmd, timeout=10)
        text = (out + "\n" + err).strip()
        lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
        if rc == 127:
            versions[name] = "unavailable"
        elif name == "ecppack":
            versions[name] = "available (Project Trellis)"
        elif name == "firtool":
            # Extract the actual CIRCT/firtool version line (not the generic LLVM header)
            circt_ln = next((ln for ln in lines if "CIRCT" in ln or "firtool" in ln.lower()), lines[0] if lines else "unknown")
            versions[name] = circt_ln
        else:
            versions[name] = lines[0] if lines else "unknown"
    return versions


def map_cell_to_lean_signal(cell_name: str):
    """Map a Yosys/nextpnr-ecp5 FF/LUT instance name back to its Lean HModule signal name.
    Avoids false port attribution on packed PFUMX/LUT-FF cells."""
    if not cell_name:
        return None
    s = cell_name.split(".")[0].lstrip("\\")
    # If nextpnr packed an FF behind a PFUMX/LUT4, mark it honestly rather than blaming an input port
    if "_PFUMX_" in s or "_LUT4_" in s:
        m_ff = re.match(r"^([A-Za-z0-9_]+?)_(?:PFUMX|LUT4)_", s)
        base = m_ff.group(1) if m_ff else s[:28]
        return f"<packed_ff:{base}>"
    s = re.sub(r"_TRELLIS_FF_.*$", "", s)
    s = re.sub(r"_TRELLIS_COMB.*$", "", s)
    s = re.sub(r"\$TRELLIS_FF.*$", "", s)
    s = re.sub(r"\$nextpnr_.*$", "", s)
    s = re.sub(r"\[\d+\]$", "", s)
    if s.startswith("_sv_"):
        s = s[4:]
    m_vec = re.match(r"^([A-Za-z][A-Za-z0-9_]*)_(\d+)$", s)
    if m_vec and m_vec.group(1) in {"buf", "mem", "ref_q", "tag", "data"}:
        return f"{m_vec.group(1)}[{m_vec.group(2)}]"
    if s.startswith("$"):
        return f"<synth:{s[:32]}>"
    return s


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


def run_rtl_lec(design: str, gen_dir: Path, is_autopipe: bool, sv_override: Path = None):
    sv_gold = sv_override if sv_override else (gen_dir / f"{design}.sv")
    sv_firtool = gen_dir / f"{design}_firtool.sv"
    if not sv_gold.exists() or not sv_firtool.exists():
        return {"ok": False, "skipped": True, "reason": f"missing {sv_gold} or {sv_firtool}"}
    if is_autopipe:
        script = (
            f"read_verilog -sv -DSYNTHESIS {sv_gold}; prep -top {design}; opt; rename {design} gold; design -stash gold; "
            f"read_verilog -sv -DSYNTHESIS {sv_firtool}; prep -top {design}; opt; rename {design} gate; "
            f"design -copy-from gold -as gold gold; equiv_make gold gate equiv; prep -top equiv; "
            f"equiv_simple -undef; equiv_induct -undef; equiv_status -assert"
        )
        method = "equiv_induct_candidate" if sv_override else "equiv_induct"
    else:
        script = (
            f"read_verilog -sv -DSYNTHESIS {sv_gold}; prep -top {design}; memory_map; flatten; rename {design} gold; design -stash gold; "
            f"read_verilog -sv -DSYNTHESIS {sv_firtool}; prep -top {design}; memory_map; flatten; rename {design} gate; "
            f"design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; "
            f"hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"
        )
        method = "sat_miter_seq8_candidate" if sv_override else "sat_miter_seq8"
    rc, _, err = run_cmd(["yosys", "-q", "-p", script], timeout=90)
    return {"ok": rc == 0, "method": method, "rc": rc, "err": err.strip()[:300]}


def run_ecp5_synth_and_gate_lec(design: str, gen_dir: Path, sv_override: Path = None):
    sv_path = sv_override if sv_override else (gen_dir / f"{design}.sv")
    # Never clobber verified artifacts when evaluating a candidate/mutant SV override!
    stem = sv_override.stem if sv_override else design
    json_path = gen_dir / f"{stem}_eval_ecp5.json"
    gates_path = gen_dir / f"{stem}_eval_ecp5_gates.v"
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


def _run_nextpnr_single_seed(json_path: Path, freq_mhz: float, seed: int):
    rc, out, err = run_cmd(
        ["nextpnr-ecp5", "--85k", "--package", "CABGA381", "--json", str(json_path),
         "--out-of-context", "--freq", str(freq_mhz), "--seed", str(seed)],
        timeout=120,
    )
    log = out + "\n" + err
    # Capture final post-route Fmax per clock (take worst-case min across clocks if multi-clock)
    route_split = log.split("Routing..")
    post_log = route_split[-1] if len(route_split) > 1 else log
    post_fmax_matches = re.findall(r"Max frequency for clock '([^']+)':\s+([0-9.]+)\s+MHz", post_log)
    all_fmax_matches = re.findall(r"Max frequency for clock '([^']+)':\s+([0-9.]+)\s+MHz", log)
    post_route_fmax = min(float(m[1]) for m in post_fmax_matches) if post_fmax_matches else (
        float(all_fmax_matches[-1][1]) if all_fmax_matches else None
    )
    pre_route_fmax = float(all_fmax_matches[0][1]) if all_fmax_matches else None

    def grab_util(cell):
        m = re.search(rf"{cell}:\s+(\d+)/\s*(\d+)", log)
        return int(m.group(1)) if m else 0

    crit_src = None
    crit_sink = None
    crit_total_ns = None
    crit_clk_to_q_ns = 0.0
    crit_setup_ns = 0.0
    crit_logic_ns = 0.0
    crit_route_ns = 0.0
    crit_nets = []
    # Isolate ONLY the final synchronous clock critical-path section (stop before cross-domain or Max frequency)
    sections = post_log.split("Critical path report for clock")
    if len(sections) > 1:
        tail = sections[-1]
        for stop_tok in ["Critical path report for cross-domain", "Info: Max frequency for clock"]:
            if stop_tok in tail:
                tail = tail.split(stop_tok)[0]
        for line in tail.splitlines():
            ms = re.search(r"clk-to-q\s+([0-9.]+)\s+([0-9.]+)\s+Source\s+(\S+)", line)
            if ms and crit_src is None:
                crit_clk_to_q_ns = float(ms.group(1))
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
                crit_setup_ns = float(mk.group(1))
                crit_total_ns = float(mk.group(2))
                crit_sink = mk.group(3)

    return {
        "seed": seed,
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
            "source_signal": map_cell_to_lean_signal(crit_src),
            "sink_signal": map_cell_to_lean_signal(crit_sink),
            "total_ns": crit_total_ns,
            "clk_to_q_ns": round(crit_clk_to_q_ns, 3),
            "logic_ns": round(crit_logic_ns, 3),
            "routing_ns": round(crit_route_ns, 3),
            "setup_ns": round(crit_setup_ns, 3),
            "nets": crit_nets[:6],
        },
    }


def run_nextpnr_ecp5(json_path: Path, freq_mhz: float = 100.0, seeds=None):
    if not seeds:
        seeds = [1]
    runs = [_run_nextpnr_single_seed(json_path, freq_mhz, s) for s in seeds]
    all_ok = all(r["pnr_ok"] for r in runs)
    fmaxs = [r["post_route_fmax_mhz"] for r in runs if r["post_route_fmax_mhz"] is not None]
    if fmaxs:
        med = round(statistics.median(fmaxs), 2)
        fmin = round(min(fmaxs), 2)
        fmax = round(max(fmaxs), 2)
        rep = min(runs, key=lambda r: abs((r["post_route_fmax_mhz"] or 0.0) - med))
    else:
        med = fmin = fmax = None
        rep = runs[0]
    return {
        "pnr_ok": all_ok,
        "seeds": list(seeds),
        "per_seed_fmax_mhz": fmaxs,
        "fmax_min_mhz": fmin,
        "fmax_median_mhz": med,
        "fmax_max_mhz": fmax,
        "pre_route_fmax_mhz": rep["pre_route_fmax_mhz"],
        "post_route_fmax_mhz": med,
        "luts_trellis_comb": rep["luts_trellis_comb"],
        "ffs_trellis_ff": rep["ffs_trellis_ff"],
        "brams_dp16kd": rep["brams_dp16kd"],
        "dsps_mult18x18d": rep["dsps_mult18x18d"],
        "critical_path": rep["critical_path"],
    }


def evaluate_design(
    design: str,
    gen_dir: Path,
    sv_override: Path = None,
    skip_pnr: bool = False,
    seeds=None,
    require_z3: bool = True,
):
    is_autopipe = "Pipe" in design
    z3_checks = []
    for suffix in ["bmc", "kind", "refine_base", "refine_kind", "queue_base", "queue_kind"]:
        p = gen_dir / f"{design}_{suffix}.smt2"
        if p.exists():
            z3_checks.append(run_z3_file(p, "unsat"))
    for p_str in sorted(glob.glob(str(gen_dir / f"{design}_cover_*.smt2"))):
        z3_checks.append(run_z3_file(Path(p_str), "sat"))
    spacer_p = gen_dir / f"Spacer_{design}_chc.smt2"
    if spacer_p.exists():
        z3_checks.append(run_z3_file(spacer_p, "sat"))

    # Fail-closed when require_z3=True: missing SMT2 proofs cannot silently pass!
    z3_all_ok = (len(z3_checks) > 0 and all(c["ok"] for c in z3_checks)) if require_z3 else all(c["ok"] for c in z3_checks)

    rtl_lec = run_rtl_lec(design, gen_dir, is_autopipe, sv_override=sv_override)
    gate_res = run_ecp5_synth_and_gate_lec(design, gen_dir, sv_override=sv_override)
    pnr_res = None
    if not skip_pnr and gate_res.get("synth_ok"):
        pnr_res = run_nextpnr_ecp5(Path(gate_res["json_path"]), seeds=seeds or [1])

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
    ap = argparse.ArgumentParser(description="LambdaHDL fail-closed formal + multi-seed ECP5 PPA JSON evaluator")
    ap.add_argument("design", help="Design module name in gen/")
    ap.add_argument("--gen-dir", default="gen")
    ap.add_argument("--sv", default=None, help="Optional candidate SystemVerilog file to evaluate against design spec")
    ap.add_argument("--seeds", default="1,2,3", help="Comma-separated nextpnr-ecp5 seeds (default: 1,2,3)")
    ap.add_argument("--allow-no-z3", action="store_true", help="Allow designs without SMT2 proofs (default: fail-closed)")
    ap.add_argument("--skip-pnr", action="store_true")
    ap.add_argument("--json-out", default=None)
    args = ap.parse_args()

    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    res = evaluate_design(
        args.design,
        Path(args.gen_dir),
        Path(args.sv) if args.sv else None,
        args.skip_pnr,
        seeds=seeds,
        require_z3=not args.allow_no_z3,
    )
    res["tool_versions"] = get_tool_versions()
    txt = json.dumps(res, indent=2)
    if args.json_out:
        Path(args.json_out).write_text(txt + "\n")
    print(txt)
    sys.exit(0 if res["verified_pass"] else 1)


if __name__ == "__main__":
    main()
