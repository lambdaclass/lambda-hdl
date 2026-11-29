#!/usr/bin/env python3
"""
LambdaHDL Closed-Loop Verified AI Chip Synthesis & Parameterized Multi-Seed PPA Search (`ppa_search.py`)

Demonstrates a reproducible, fail-closed autonomous hardware search loop:
1. Records exact toolchain provenance (`yosys`, `nextpnr-ecp5`, `firtool`, `z3`, `ecppack`).
2. Evaluates a parameterized microarchitectural sweep (`GuardedFIFO4/8/16`, `SkidBuffer32/64`,
   `AXISSkid32`, `UARTTx`, `SPIMaster`, `DirectMappedCache16`) through Z3 formal proofs +
   Yosys RTL LEC + Post-Synthesis ECP5 Gate-Level LEC + multi-seed (`--seed 1,2,3`) Lattice
   ECP5-85F nextpnr-ecp5 post-route place & route.
3. AUTOMATICALLY REJECTS any candidate that fails formal verification or LEC (verified live
   with an injected buggy mutant candidate `SkidBuffer32_mutant.sv`!).
4. Maps critical-path FFs back to Lean HModule register/wire names and writes structured
   Pareto JSON (`gen/ai_loop_pareto.json`).
"""

import json
import sys
from pathlib import Path
from eval_design import evaluate_design, get_tool_versions


def main():
    gen_dir = Path("gen")
    seeds = [1, 2, 3]
    tool_versions = get_tool_versions()

    mutant_sv = gen_dir / "SkidBuffer32_mutant.sv"
    if not mutant_sv.exists():
        print(f"[FAIL] Mandatory non-vacuity mutant file {mutant_sv} does not exist (run `make lec` first)!")
        sys.exit(1)

    # Parameterized verified candidate pool (9 real IP blocks + 1 injected buggy mutant!)
    candidates = [
        ("SkidBuffer32", "skid_family", None),
        ("SkidBuffer64", "skid_family", None),
        ("AXISSkid32", "skid_family", None),
        ("GuardedFIFO4", "fifo_family", None),
        ("GuardedFIFO8", "fifo_family", None),
        ("GuardedFIFO16", "fifo_family", None),
        ("UARTTx", "peripherals", None),
        ("SPIMaster", "peripherals", None),
        ("DirectMappedCache16", "memory", None),
        ("SkidBuffer32", "mutant_gate", mutant_sv),  # MUST BE REJECTED by RTL-LEC!
    ]

    results = []
    rejected = []
    verified = []

    print("=== LambdaHDL Closed-Loop Verified Hardware Synthesis & Multi-Seed PPA Search (ECP5-85F, seeds=1,2,3) ===")
    for name, family, sv_override in candidates:
        label = f"{name} (MUTANT)" if sv_override else name
        res = evaluate_design(
            name,
            gen_dir,
            sv_override=sv_override,
            skip_pnr=(sv_override is not None),
            seeds=seeds,
            require_z3=True,
        )
        res["label"] = label
        res["family"] = family
        results.append(res)
        if res["verified_pass"]:
            verified.append(res)
            pnr = res["ecp5_pnr"]
            cp = pnr["critical_path"]
            print(
                f"  [ACCEPT] {label:<22} | Z3={res['z3_checks_count']} OK | RTL/Gate-LEC=OK | "
                f"LUTs={pnr['luts_trellis_comb']:>4} FFs={pnr['ffs_trellis_ff']:>3} | "
                f"Fmax med={pnr['fmax_median_mhz']:>6.2f} MHz [{pnr['fmax_min_mhz']:.2f}..{pnr['fmax_max_mhz']:.2f}] | "
                f"Lean Crit: {cp['source_signal']} -> {cp['sink_signal']}"
            )
        else:
            rejected.append(res)
            print(
                f"  [REJECT] {label:<22} | FAILED VERIFICATION GATE "
                f"(Z3={res['z3_all_ok']}, RTL-LEC={res['rtl_lec']['ok']}, Gate-LEC={res['gate_lec']['gate_lec_ok']})"
            )

    # Strict per-candidate verification: all 9 real designs accepted, specifically the mutant rejected by RTL-LEC!
    if (
        len(verified) != 9
        or len(rejected) != 1
        or rejected[0]["label"] != "SkidBuffer32 (MUTANT)"
        or rejected[0]["rtl_lec"]["ok"]
    ):
        print(
            f"[FAIL] Expected 9 verified & specifically SkidBuffer32 (MUTANT) rejected by RTL-LEC; "
            f"got verified={len(verified)}, rejected={[r['label'] for r in rejected]}!"
        )
        sys.exit(1)

    verified_sorted = sorted(verified, key=lambda r: r["ecp5_pnr"]["fmax_median_mhz"], reverse=True)
    families = {}
    for fam in ["fifo_family", "skid_family"]:
        families[fam] = [
            {
                "design": r["design"],
                "luts": r["ecp5_pnr"]["luts_trellis_comb"],
                "ffs": r["ecp5_pnr"]["ffs_trellis_ff"],
                "fmax_min_mhz": r["ecp5_pnr"]["fmax_min_mhz"],
                "fmax_median_mhz": r["ecp5_pnr"]["fmax_median_mhz"],
                "fmax_max_mhz": r["ecp5_pnr"]["fmax_max_mhz"],
                "crit_source_signal": r["ecp5_pnr"]["critical_path"]["source_signal"],
                "crit_sink_signal": r["ecp5_pnr"]["critical_path"]["sink_signal"],
            }
            for r in verified if r["family"] == fam
        ]

    report = {
        "target_fpga": "Lattice ECP5-85F (CABGA381, nextpnr-ecp5)",
        "seeds": seeds,
        "tool_versions": tool_versions,
        "accepted_count": len(verified),
        "rejected_count": len(rejected),
        "best_fmax_design": verified_sorted[0]["design"],
        "best_fmax_median_mhz": verified_sorted[0]["ecp5_pnr"]["fmax_median_mhz"],
        "parameterized_families": families,
        "candidates": results,
    }
    out_path = gen_dir / "ai_loop_pareto.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"=== AI LOOP PASS: {len(verified)}/9 verified candidates ranked "
        f"(top: {report['best_fmax_design']} @ {report['best_fmax_median_mhz']:.2f} MHz median), "
        f"{len(rejected)}/1 mutant REJECTED -> {out_path} ==="
    )


if __name__ == "__main__":
    main()
