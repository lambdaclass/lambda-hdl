#!/usr/bin/env python3
"""Fail-closed sign-off check of a LibreLane run (final/metrics.json) + PPA report.

Usage: check_metrics.py <run-dir> <top> <clock-period-ns> <report-out>

FAILS (exit 1) on: any routing DRC, Magic DRC, KLayout DRC (if run), LVS error, illegal overlap,
setup or hold violation in ANY corner, missing GDS / LEF / netlists. Antenna, max-slew, max-cap
and max-fanout violations are reported (Tiny Tapeout's precheck does not reject them either).
"""

import json
import os
import sys


def main():
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    run_dir, top, period, report = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]
    final = os.path.join(run_dir, "final")
    with open(os.path.join(final, "metrics.json")) as fh:
        m = json.load(fh)

    errors = []

    def need(key):
        if key not in m:
            errors.append(f"metric {key} missing from final/metrics.json")
            return None
        return m[key]

    for key in ("route__drc_errors", "magic__drc_error__count", "design__lvs_error__count",
                "magic__illegal_overlap__count", "timing__setup_vio__count",
                "timing__hold_vio__count"):
        v = need(key)
        if v is not None and v != 0:
            errors.append(f"{key} = {v} (must be 0)")
    if m.get("klayout__drc_error__count", 0) not in (0, None):
        errors.append(f"klayout__drc_error__count = {m['klayout__drc_error__count']}")
    if m.get("design__lvs_unmatched_device__count", 0) not in (0, None):
        errors.append(f"design__lvs_unmatched_device__count = {m['design__lvs_unmatched_device__count']}")
    for key, v in m.items():
        if key.startswith("timing__setup_vio__count__corner:") or key.startswith("timing__hold_vio__count__corner:"):
            if v != 0:
                errors.append(f"{key} = {v}")

    artifacts = [
        os.path.join(final, "gds", f"{top}.gds"),
        os.path.join(final, "lef", f"{top}.lef"),
        os.path.join(final, "pnl", f"{top}.pnl.v"),
        os.path.join(final, "nl", f"{top}.nl.v"),
    ]
    for a in artifacts:
        if not os.path.isfile(a) or os.path.getsize(a) == 0:
            errors.append(f"missing artifact {a}")

    setup_ws = m.get("timing__setup__ws")
    hold_ws = m.get("timing__hold__ws")
    nom_ws = m.get("timing__setup__ws__corner:nom_tt_025C_1v80")
    nom_tns = m.get("timing__setup__tns__corner:nom_tt_025C_1v80")

    def fmax(ws):
        if ws is None or period - ws <= 0:
            return None
        return 1000.0 / (period - ws)

    lines = [
        f"Tiny Tapeout sky130A ({top}) LibreLane sign-off",
        f"  die area                 : {m.get('design__die__area')} um^2 (bbox {m.get('design__die__bbox')})",
        f"  core area                : {m.get('design__core__area')} um^2",
        f"  std-cell instances       : {m.get('design__instance__count__stdcell', m.get('design__instance__count'))}",
        "  cell classes             : "
        + ", ".join(
            f"{name} {m.get('design__instance__count__class:' + key)}"
            for name, key in (("flops", "sequential_cell"), ("logic", "multi_input_combinational_cell"),
                              ("buf", "buffer"), ("inv", "inverter"),
                              ("repair-buf", "timing_repair_buffer"), ("clock-buf", "clock_buffer"),
                              ("tap", "tap_cell"))
            if m.get("design__instance__count__class:" + key) is not None
        ),
        f"  std-cell area            : {m.get('design__instance__area__stdcell', m.get('design__instance__area'))} um^2",
        f"  core utilization         : {100 * float(m.get('design__instance__utilization', 0)):.1f} %",
        f"  clock period constraint  : {period} ns ({1000 / period:.1f} MHz)",
        f"  setup WS nom_tt_025C_1v80: {nom_ws} ns (TNS {nom_tns}) -> Fmax ~ {fmax(nom_ws) and round(fmax(nom_ws), 1)} MHz",
        f"  setup WS worst corner    : {setup_ws} ns -> Fmax ~ {fmax(setup_ws) and round(fmax(setup_ws), 1)} MHz (all corners)",
        f"  hold WS worst corner     : {hold_ws} ns",
        f"  setup / hold violations  : {m.get('timing__setup_vio__count')} / {m.get('timing__hold_vio__count')}",
        f"  routing DRC errors       : {m.get('route__drc_errors')}",
        f"  Magic DRC errors         : {m.get('magic__drc_error__count')}",
        f"  KLayout DRC errors       : {m.get('klayout__drc_error__count', 'not run (TT config: RUN_KLAYOUT_DRC=0)')}",
        f"  LVS errors (Netgen)      : {m.get('design__lvs_error__count')}",
        f"  antenna violating nets   : {m.get('antenna__violating__nets')}",
        f"  max slew / cap / fanout  : {m.get('design__max_slew_violation__count')} / "
        f"{m.get('design__max_cap_violation__count')} / {m.get('design__max_fanout_violation__count')}",
        f"  power (nom, total)       : {m.get('power__total')} W",
        f"  wire length              : {m.get('route__wirelength')} um",
        f"  GDS                      : {artifacts[0]}",
    ]
    text = "\n".join(lines) + "\n"
    with open(report, "w") as fh:
        fh.write(text)
    print(text, end="")
    if errors:
        print("[SIGNOFF FAIL]")
        for e in errors:
            print(f"  - {e}")
        sys.exit(1)
    print("[SIGNOFF PASS] 0 DRC / 0 LVS / 0 setup / 0 hold violations across all corners")


if __name__ == "__main__":
    main()
