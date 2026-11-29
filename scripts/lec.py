#!/usr/bin/env python3
"""Unbounded sequential equivalence check: Yosys miter -> AIGER -> ABC dprove/PDR.

usage: scripts/lec.py TOP REF CAND [--cand-cells ecp5|<cell-models.v>] [--reset NAME]
                      [--reset-active-low] [--no-reset] [--workdir DIR] [--timeout S]

REF  is the reference RTL (gold). Its 'x constants are fixed to 0 (a spec choice).
CAND is the candidate RTL or gate netlist (gate). Its 'x constants become free inputs,
     so a candidate that drives X must match the reference for EVERY resolution of X.

What is proved (exit 0 only on ABC "Property proved"):
  Power-up: every flip-flop and memory word without an explicit init value starts at 0
  (cells with explicit init values, e.g. ECP5 TRELLIS_FF REGSET=SET, keep them).
  Cycle 0: reset is forced asserted and outputs are not compared.
  Cycles >= 1: ALL inputs, including reset, are unconstrained, and every output must
  match in EVERY reachable state (unbounded IC3/PDR proof, not a bounded unrolling).
Single global clock only: all flip-flops are treated as clocked by one clock.
Exit codes: 0 proved, 1 counterexample / undecided / timeout, 2 usage or tool error.
"""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path


def sh(cmd, timeout, log):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        log.write_text("TIMEOUT\n")
        return 124, "TIMEOUT"
    log.write_text(p.stdout + p.stderr)
    return p.returncode, p.stdout + p.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("top")
    ap.add_argument("ref")
    ap.add_argument("cand")
    ap.add_argument("--cand-cells", default=None, help="'ecp5' or path to cell simulation models")
    ap.add_argument("--reset", default=None, help="reset port name (default: auto-detect reset / rst_n)")
    ap.add_argument("--reset-active-low", action="store_true")
    ap.add_argument("--no-reset", action="store_true", help="do not force reset in cycle 0")
    ap.add_argument("--workdir", default="gen/lec")
    ap.add_argument("--timeout", type=int, default=600)
    a = ap.parse_args()

    work = Path(a.workdir)
    work.mkdir(parents=True, exist_ok=True)
    stem = work / f"{a.top}__{Path(a.cand).stem}"
    prep = f"prep -top {a.top}; memory_map; flatten; async2sync; opt_clean"
    if a.cand_cells is None:
        cand_read = f"read_verilog -sv -DSYNTHESIS {a.cand}; {prep}"
    else:
        models = "+/ecp5/cells_sim.v" if a.cand_cells == "ecp5" else a.cand_cells
        cand_read = f"read_verilog -lib {models}; read_verilog {models}; read_verilog {a.cand}; hierarchy -top {a.top}; proc; flatten; {prep}"

    # Step 1: build the miter once to learn its port list.
    miter_j = stem.with_suffix(".miter.json")
    rc, out = sh(["yosys", "-q", "-p",
                  f"read_verilog -sv -DSYNTHESIS {a.ref}; {prep}; setundef -zero; rename {a.top} gold; design -stash gold; "
                  f"{cand_read}; setundef -anyseq; rename {a.top} gate; "
                  f"design -copy-from gold -as gold gold; "
                  f"miter -equiv -flatten gold gate lec_miter; hierarchy -top lec_miter; flatten; opt_clean; "
                  f"write_json {miter_j}"], 300, stem.with_suffix(".miter.log"))
    if rc != 0:
        print(f"  [LEC ERROR] {a.top}: yosys miter construction failed (log: {stem}.miter.log)")
        sys.exit(2)

    mod = json.loads(miter_j.read_text())["modules"]["lec_miter"]
    inputs = []
    for n, pinfo in mod["ports"].items():
        if pinfo["direction"] == "input":
            w = len(pinfo["bits"])
            inputs.append((f"[{w - 1}:0] " if w > 1 else "", n))
    names = {n for _, n in inputs}
    reset, active_low = None, a.reset_active_low
    if not a.no_reset:
        if a.reset:
            reset = f"in_{a.reset}"
        elif "in_reset" in names:
            reset = "in_reset"
        elif "in_rst_n" in names:
            reset, active_low = "in_rst_n", True
        if reset and reset not in names:
            print(f"  [LEC ERROR] {a.top}: reset port {reset} not found")
            sys.exit(2)

    # Step 2: wrapper forcing reset in cycle 0 and masking the cycle-0 comparison.
    decl = ",\n  ".join(f"input {rng}{n}" for rng, n in inputs if n != reset)
    conns = []
    for _, n in inputs:
        if n == reset:
            conns.append(f".{n}({'(' + n + '_free & ~first)' if active_low else '(' + n + '_free | first)'})")
        else:
            conns.append(f".{n}({n})")
    clk = "in_clock" if "in_clock" in names else None
    wrapper = stem.with_suffix(".wrap.v")
    wrapper.write_text(
        "module lec_top(\n  " + decl + (",\n  " if decl else "")
        + (f"input {reset}_free,\n  " if reset else "") + "output bad);\n"
        "  reg first = 1'b1;\n"
        + (f"  always @(posedge {clk}) first <= 1'b0;\n" if clk else "  always @* ;\n")
        + "  wire trigger;\n"
        f"  lec_miter m({', '.join(conns)}, .trigger(trigger));\n"
        "  assign bad = trigger & ~first;\n"
        "endmodule\n")
    if not clk:
        print(f"  [LEC ERROR] {a.top}: no in_clock port; purely combinational designs use yosys equiv instead")
        sys.exit(2)

    aig = stem.with_suffix(".aig")
    # Rebuild the miter in the same session as the wrapper (a Verilog round-trip loses $anyseq cells).
    rc, _ = sh(["yosys", "-q", "-p",
                f"read_verilog -sv -DSYNTHESIS {a.ref}; {prep}; setundef -zero; rename {a.top} gold; design -stash gold; "
                f"{cand_read}; setundef -anyseq; rename {a.top} gate; "
                f"design -copy-from gold -as gold gold; "
                f"miter -equiv -flatten gold gate lec_miter; "
                f"read_verilog {wrapper}; hierarchy -top lec_top; proc; flatten; "
                f"setundef -zero -init; techmap; opt -fast; dffunmap; aigmap; setundef -undriven -anyseq; opt_clean; "
                f"write_aiger -zinit -map {stem}.map {aig}"], 300, stem.with_suffix(".aiger.log"))
    if rc != 0:
        print(f"  [LEC ERROR] {a.top}: AIGER export failed (log: {stem}.aiger.log)")
        sys.exit(2)

    # ABC dprove (sequential sweeping + induction + PDR portfolio) first, then plain PDR.
    # Both are unbounded. dprove prints "Networks are equivalent" / "UNSATISFIABLE" on success;
    # pdr prints "Property proved". Either prints "asserted in frame N" for a counterexample.
    def proved(text):
        return bool(re.search(r"Property proved|Networks are equivalent|^UNSATISFIABLE", text, re.M))

    rc, out = sh(["yosys-abc", "-c", f"read_aiger {aig}; print_stats; dprove"], a.timeout, stem.with_suffix(".abc.log"))
    if not proved(out) and "asserted in frame" not in out:
        rc, out2 = sh(["yosys-abc", "-c", f"read_aiger {aig}; pdr"], a.timeout, stem.with_suffix(".pdr.log"))
        out += "\n" + out2
    if proved(out) and "asserted in frame" not in out:
        out += "\nProperty proved"
    what = f"{Path(a.ref).name} == {Path(a.cand).name}"
    if "Property proved" in out:
        print(f"  [LEC PROVED] {a.top}: {what} (unbounded; reset at cycle 0, then all inputs free)")
        sys.exit(0)
    m = re.search(r"asserted in frame (\d+)", out)
    why = f"counterexample at cycle {m.group(1)}" if m else ("timeout" if rc == 124 else "undecided")
    print(f"  [LEC FAIL] {a.top}: {Path(a.ref).name} vs {Path(a.cand).name}: {why} (log: {stem}.abc.log)")
    sys.exit(1)


if __name__ == "__main__":
    main()
