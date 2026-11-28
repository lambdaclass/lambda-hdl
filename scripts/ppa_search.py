#!/usr/bin/env python3
"""
LambdaHDL Closed-Loop Verified AI Chip Synthesis & PPA Pareto Search (`ppa_search.py`)

Demonstrates a genuine fail-closed autonomous hardware search loop:
1. Evaluates each candidate through Z3 formal proofs + Yosys RTL LEC + Post-Synthesis ECP5
   Gate-Level LEC + real Lattice ECP5-85F nextpnr-ecp5 post-route place & route.
2. AUTOMATICALLY REJECTS any candidate that fails formal verification or LEC (verified live
   with an injected buggy mutant candidate `SkidBuffer32_mutant.sv`!).
3. Ranks surviving verified candidates on real post-route Fmax (MHz) vs LUTs/FFs and writes
   structured JSON (`gen/ai_loop_pareto.json`) with exact critical-path feedback!
"""

import json
import sys
from pathlib import Path
from eval_design import evaluate_design


def main():
    gen_dir = Path("gen")
    # Candidate pool: 6 Z3+RTL-LEC+Gate-LEC verified RTL IP blocks + 1 injected buggy mutant!
    candidates = [
        ("SkidBuffer32", None),
        ("AXISSkid32", None),
        ("GuardedFIFO4", None),
        ("UARTTx", None),
        ("SPIMaster", None),
        ("DirectMappedCache16", None),
        ("SkidBuffer32", gen_dir / "SkidBuffer32_mutant.sv"),  # MUST BE REJECTED by gate!
    ]

    results = []
    rejected = []
    verified = []

    print("=== LambdaHDL Closed-Loop Verified Hardware Synthesis & PPA Search (ECP5-85F) ===")
    for name, sv_override in candidates:
        label = f"{name} (MUTANT)" if sv_override else name
        res = evaluate_design(name, gen_dir, sv_override=sv_override, skip_pnr=(sv_override is not None))
        res["label"] = label
        results.append(res)
        if res["verified_pass"]:
            verified.append(res)
            pnr = res["ecp5_pnr"]
            cp = pnr["critical_path"]
            print(
                f"  [ACCEPT] {label:<26} | Z3={res['z3_checks_count']} OK | RTL-LEC=OK | Gate-LEC=OK | "
                f"LUTs={pnr['luts_trellis_comb']:>4} FFs={pnr['ffs_trellis_ff']:>3} | "
                f"Post-Route Fmax={pnr['post_route_fmax_mhz']:>6.2f} MHz | "
                f"Crit: {cp['source']} -> {cp['sink']}"
            )
        else:
            rejected.append(res)
            print(
                f"  [REJECT] {label:<26} | FAILED VERIFICATION GATE "
                f"(Z3={res['z3_all_ok']}, RTL-LEC={res['rtl_lec']['ok']}, Gate-LEC={res['gate_lec']['gate_lec_ok']})"
            )

    # Sanity checks: all 6 real designs MUST be accepted, mutant MUST be rejected!
    if len(verified) != 6 or len(rejected) != 1:
        print(f"[FAIL] Expected 6 verified & 1 rejected mutant, got {len(verified)} verified, {len(rejected)} rejected!")
        sys.exit(1)

    verified_sorted = sorted(verified, key=lambda r: r["ecp5_pnr"]["post_route_fmax_mhz"], reverse=True)
    report = {
        "target_fpga": "Lattice ECP5-85F (CABGA381, nextpnr-ecp5)",
        "accepted_count": len(verified),
        "rejected_count": len(rejected),
        "best_fmax_design": verified_sorted[0]["design"],
        "best_fmax_mhz": verified_sorted[0]["ecp5_pnr"]["post_route_fmax_mhz"],
        "candidates": results,
    }
    out_path = gen_dir / "ai_loop_pareto.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"=== AI LOOP PASS: {len(verified)}/6 verified candidates ranked (top: {report['best_fmax_design']} @ {report['best_fmax_mhz']:.2f} MHz), {len(rejected)}/1 mutant REJECTED -> {out_path} ===")


if __name__ == "__main__":
    main()
