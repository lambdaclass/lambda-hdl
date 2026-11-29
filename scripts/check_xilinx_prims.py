#!/usr/bin/env python3
"""Fail-closed cross-check of LambdaHDL's Xilinx primitive pin lists against yosys.

Usage: check_xilinx_prims.py gen/xilinx_prims.txt <yosys-datdir>/xilinx/cells_xtra.v

`gen/xilinx_prims.txt` (emitted by lambda-hdl-gen from `Protocols.Xilinx.unisimSpecs`) has one
`<module> <input|output> <pin> <width>` line per pin. For every module it must match the yosys
`cells_xtra.v` declaration EXACTLY (same pin set, directions and widths).
"""

import re
import sys


def parse_yosys(path, wanted):
    text = open(path).read()
    out = {}
    for mod in wanted:
        m = re.search(r"^module %s\(.*?^endmodule" % re.escape(mod), text, re.S | re.M)
        if not m:
            sys.exit(f"[FAIL] module {mod} not found in {path}")
        pins = {}
        for d, msb, lsb, name in re.findall(
                r"^\s*(input|output)\s+(?:\[(\d+):(\d+)\]\s+)?(\w+)\s*;", m.group(0), re.M):
            w = int(msb) - int(lsb) + 1 if msb else 1
            pins[name] = (d, w)
        out[mod] = pins
    return out


def main():
    ours = {}
    for ln in open(sys.argv[1]):
        if not ln.strip():
            continue
        mod, d, name, w = ln.split()
        if name in ours.setdefault(mod, {}):
            sys.exit(f"[FAIL] duplicate pin {mod}.{name}")
        ours[mod][name] = (d, int(w))
    if not ours:
        sys.exit("[FAIL] empty primitive pin list")
    ref = parse_yosys(sys.argv[2], ours.keys())
    for mod, pins in ours.items():
        r = ref[mod]
        missing = sorted(set(r) - set(pins))
        extra = sorted(set(pins) - set(r))
        bad = sorted(n for n in set(pins) & set(r) if pins[n] != r[n])
        if missing or extra or bad:
            sys.exit(f"[FAIL] {mod}: missing={missing} extra={extra} mismatched={[(n, pins[n], r[n]) for n in bad]}")
        print(f"  [PRIM PASS] {mod}: {len(pins)} pins match yosys cells_xtra.v exactly")


if __name__ == "__main__":
    main()
