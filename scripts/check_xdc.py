#!/usr/bin/env python3
"""Fail-closed static lint for generated Vivado .xdc files (no Vivado required).

Usage: check_xdc.py <file.xdc> <top.sv> <top_module> [--expect CMD=N ...]

Checks: only known XDC commands/flags, balanced [] {} "", every `get_clocks` name was created by
an earlier `create_clock`, every `create_clock`/`get_ports` target is a real port of
<top_module> in <top.sv>, periods/delays are positive numbers, and optional exact command counts.
"""

import re
import sys

FLAGS = {
    "create_clock": {"-name", "-period", "-waveform", "-add"},
    "set_clock_groups": {"-asynchronous", "-group", "-name", "-logically_exclusive", "-physically_exclusive"},
    "set_false_path": {"-from", "-to", "-through", "-setup", "-hold"},
    "set_max_delay": {"-from", "-to", "-through", "-datapath_only"},
    "set_bus_skew": {"-from", "-to", "-through"},
    "set_input_delay": {"-clock", "-max", "-min", "-add_delay", "-clock_fall"},
    "set_output_delay": {"-clock", "-max", "-min", "-add_delay", "-clock_fall"},
    "set_property": set(),
}
NEEDS_VALUE = {"set_max_delay", "set_bus_skew", "set_input_delay", "set_output_delay"}


def tokenize(line):
    """Split a Tcl command into words, keeping [..] {..} ".." groups (nested) intact."""
    toks, i, n = [], 0, len(line)
    pairs = {"[": "]", "{": "}"}
    while i < n:
        if line[i].isspace():
            i += 1
            continue
        j, stack, inq = i, [], False
        while j < n:
            c = line[j]
            if inq:
                if c == "\"":
                    inq = False
            elif c == "\"":
                inq = True
            elif c in pairs:
                stack.append(pairs[c])
            elif c in "]}":
                if not stack or stack.pop() != c:
                    raise ValueError(f"unbalanced {c}")
            elif c.isspace() and not stack:
                break
            j += 1
        if stack or inq:
            raise ValueError("unbalanced brackets/quotes")
        toks.append(line[i:j])
        i = j
    return toks


def sv_ports(sv, top):
    m = re.search(r"^module\s+%s\s*\((.*?)\);" % re.escape(top), open(sv).read(), re.S | re.M)
    if not m:
        sys.exit(f"[FAIL] module {top} not found in {sv}")
    return set(re.findall(r"(\w+)\s*(?:,|$)", m.group(1), re.M))


def main():
    xdc, sv, top = sys.argv[1:4]
    expects = {}
    args = sys.argv[4:]
    for k in range(len(args)):
        if args[k] == "--expect":
            c, v = args[k + 1].split("=")
            expects[c] = int(v)
    ports = sv_ports(sv, top)
    clocks, counts = set(), {}
    for lno, raw in enumerate(open(xdc), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        ctx = f"{xdc}:{lno}"
        try:
            toks = tokenize(line)
        except ValueError as e:
            sys.exit(f"[FAIL] {ctx}: {e}")
        cmd = toks[0]
        if cmd not in FLAGS:
            sys.exit(f"[FAIL] {ctx}: unknown XDC command {cmd}")
        counts[cmd] = counts.get(cmd, 0) + 1
        for t in toks[1:]:
            if t.startswith("-") and not re.match(r"^-?\d", t[1:]) and cmd != "set_property":
                if t not in FLAGS[cmd]:
                    sys.exit(f"[FAIL] {ctx}: flag {t} not valid for {cmd}")
        for q in re.findall(r"\[get_clocks \{?([\w]+)\}?\]", line):
            if q not in clocks:
                sys.exit(f"[FAIL] {ctx}: clock {q} referenced before create_clock")
        for q in re.findall(r"\[get_ports \{?([\w]+)(?:\[\*\]|_\*)?\}?\]", line):
            base = q
            if base not in ports and not any(p.startswith(base + "_") for p in ports):
                sys.exit(f"[FAIL] {ctx}: port {q} is not a port of {top} in {sv}")
        if cmd == "create_clock":
            name = toks[toks.index("-name") + 1]
            per = float(toks[toks.index("-period") + 1])
            if per <= 0:
                sys.exit(f"[FAIL] {ctx}: non-positive period")
            clocks.add(name)
        if cmd in NEEDS_VALUE:
            nums = [t for t in toks[1:] if re.fullmatch(r"\d+(\.\d+)?", t)]
            if not nums or float(nums[-1]) < 0:
                sys.exit(f"[FAIL] {ctx}: missing/negative delay value")
        if cmd == "set_max_delay" and "-datapath_only" in toks and "-from" not in toks:
            sys.exit(f"[FAIL] {ctx}: -datapath_only requires -from")
        if cmd == "set_bus_skew" and "[get_clocks" in line:
            sys.exit(f"[FAIL] {ctx}: set_bus_skew does not accept clock objects (Vivado Constraints 18-611); use cell/port queries")
        if cmd == "set_property" and toks[1:3] != ["ASYNC_REG", "TRUE"]:
            sys.exit(f"[FAIL] {ctx}: unexpected set_property {toks[1:3]}")
    for c, n in expects.items():
        if counts.get(c, 0) != n:
            sys.exit(f"[FAIL] {xdc}: expected {n} x {c}, got {counts.get(c, 0)}")
    if not clocks:
        sys.exit(f"[FAIL] {xdc}: no create_clock")
    summary = ", ".join(f"{k}={v}" for k, v in sorted(counts.items()))
    print(f"  [XDC PASS] {xdc}: {summary}")


if __name__ == "__main__":
    main()
