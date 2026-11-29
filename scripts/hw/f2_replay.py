#!/usr/bin/env python3
"""Replay difftest traces through the F2 harness (scripts/hw/f2_harness.py) and compare with Lean.

usage:
  f2_replay.py script CASES_JSON OUT_CMDS     # compile traces into a flat command list
  f2_replay.py run    CASES_JSON CMDS --pci DBDF   # execute on an F2 FPGA (needs root for BAR0 mmap)

Command list format (one per line):
  W addr value            write a 32-bit OCL register
  R addr expect mask tag  read, compare (value & mask) == expect, tag = case:cycle:signal:word
  S                       one clock edge on every case (write 0x10)
The same list is executed by the Verilator testbench (sim/hw/tb_f2_harness.cpp) and on hardware,
so a hardware pass means the board matched the Lean `stepModule` trace cycle for cycle.
"""

import ctypes
import json
import mmap
import os
import sys
from pathlib import Path


def to_words(hexstr, w):
    v = int(hexstr, 16)
    return [(v >> (32 * q)) & 0xFFFFFFFF for q in range((w + 31) // 32)]


def compile_script(cases_json, out_path):
    lay = json.loads(Path(cases_json).read_text())
    cmds = ["R 0x0 0x%08x 0xffffffff harness:magic" % lay["magic"],
            "R 0x4 0x%x 0xffffffff harness:ncases" % len(lay["cases"])]
    traces = []
    for c in lay["cases"]:
        d = Path(c["dir"])
        stim = [ln.split() for ln in (d / "stim.txt").read_text().splitlines() if ln.strip()]
        exp = [ln.split() for ln in (d / "expected.txt").read_text().splitlines() if ln.strip()]
        traces.append((c, stim, exp))
    # Reset phase: reset asserted, inputs 0, two edges, reset released (difftest testbench protocol).
    for c, _, _ in traces:
        r = c["reset"]
        for k in range(c["n_in_words"]):
            val = (1 if r["active_high"] else 0) if k == r["word"] else 0
            cmds.append(f"W 0x{c['base'] + 4 * k:x} 0x{val:x}")
    cmds += ["S", "S"]
    for c, _, _ in traces:
        r = c["reset"]
        cmds.append(f"W 0x{c['base'] + 4 * r['word']:x} 0x{0 if r['active_high'] else 1:x}")
    nmax = max(len(s) for _, s, _ in traces)
    for t in range(nmax):
        for c, stim, _ in traces:
            if t < len(stim):
                for p, tok in zip(c["inputs"], stim[t]):
                    for q, wv in enumerate(to_words(tok, p["w"])):
                        cmds.append(f"W 0x{c['base'] + 4 * (p['word'] + q):x} 0x{wv:x}")
        for c, _, exp in traces:
            if t < len(exp):
                # expected.txt: "C <cycle> v0 v1 ..." or plain values
                vals = exp[t][2:] if exp[t][0] == "C" else exp[t]
                for p, tok in zip(c["outputs"], vals):
                    for q, wv in enumerate(to_words(tok, p["w"])):
                        bits = min(32, p["w"] - 32 * q)
                        mask = (1 << bits) - 1
                        cmds.append(f"R 0x{c['base'] + 0x400 + 4 * (p['word'] + q):x} 0x{wv & mask:x} "
                                    f"0x{mask:x} {c['case']}:{t}:{p['name']}:{q}")
        cmds.append("S")
    Path(out_path).write_text("\n".join(cmds) + "\n")
    nr = sum(1 for x in cmds if x[0] == "R")
    print(f"[f2_replay] {len(lay['cases'])} cases, {nmax} cycles, {len(cmds)} commands ({nr} checked reads) -> {out_path}")


def run_hw(cases_json, cmds_path, dbdf):
    """Execute the command list on the FPGA.

    AXI4-Lite read and write channels are independent, so a read can be serviced before an earlier
    posted write has reached the harness. Ordering is enforced explicitly:
      - before the first read after any write, a FENCE writes a sequence number into the unused
        upper bits of case 0's reset word and polls until it reads back (the harness applies writes
        in order, so every earlier write has landed);
      - after every STEP, poll the edge counter (0x14) until it shows that edge.
    """
    lay = json.loads(Path(cases_json).read_text())
    res = f"/sys/bus/pci/devices/{dbdf}/resource0"
    fd = os.open(res, os.O_RDWR | os.O_SYNC)
    mm = mmap.mmap(fd, 0x100000, mmap.MAP_SHARED, mmap.PROT_READ | mmap.PROT_WRITE)
    # One aligned 32-bit load/store per access. `struct.pack_into` on an mmap copies bytes and can
    # reach the device as several partial PCIe writes, which the harness would count as several
    # writes (it does not decode WSTRB).
    word = lambda a: ctypes.c_uint32.from_buffer(mm, a)
    rd = lambda a: word(a).value
    def wr(a, v):
        word(a).value = v

    def poll(addr, want, what):
        for _ in range(1_000_000):
            if rd(addr) == want:
                return
        raise SystemExit(f"[f2_replay] timeout waiting for {what} (0x{addr:x} != 0x{want:x})")

    c0 = lay["cases"][0]
    fence_addr = c0["base"] + 4 * c0["reset"]["word"]
    last = {}  # last value written per address (to keep the fence word's real bit 0)
    edges, seq, dirty = rd(0x14), 0, False
    fails, checked = [], 0
    for ln in Path(cmds_path).read_text().splitlines():
        f = ln.split()
        if f[0] == "W":
            a, v = int(f[1], 16), int(f[2], 16)
            wr(a, v)
            last[a] = v
            dirty = True
        elif f[0] == "S":
            wr(0x10, 1)
            edges = (edges + 1) & 0xFFFFFFFF
            poll(0x14, edges, "STEP edge")
            dirty = False
        elif f[0] == "R":
            if dirty:
                seq = (seq + 1) & 0x7FFFFFFF
                val = (seq << 1) | (last.get(fence_addr, 0) & 1)
                wr(fence_addr, val)
                last[fence_addr] = val
                poll(fence_addr, val, "write fence")
                dirty = False
            checked += 1
            got = rd(int(f[1], 16)) & int(f[3], 16)
            if got != int(f[2], 16):
                fails.append((f[4], int(f[2], 16), got))
    per_case = {}
    for tag, e, g in fails:
        per_case.setdefault(tag.split(":")[0], []).append((tag, e, g))
    for c in lay["cases"]:
        bad = per_case.get(c["case"])
        if bad:
            tag, e, g = bad[0]
            print(f"  [HW FAIL] {c['case']}: {len(bad)} mismatching words, first {tag} expected 0x{e:x} got 0x{g:x}")
        else:
            print(f"  [HW PASS] {c['case']}")
    print(f"[f2_replay] {checked} checked reads, {len(fails)} mismatches, "
          f"{len(lay['cases']) - len(per_case)}/{len(lay['cases'])} cases bit-exact vs Lean")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    if sys.argv[1] == "script":
        compile_script(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == "run":
        run_hw(sys.argv[2], sys.argv[3], sys.argv[sys.argv.index("--pci") + 1])
    else:
        raise SystemExit(__doc__)
