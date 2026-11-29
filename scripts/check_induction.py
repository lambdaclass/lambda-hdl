#!/usr/bin/env python3
"""Induction-strength audit for the k-induction scripts in `make bmc`.

For every given `*_kind.smt2` file, drop the induction hypotheses (the lines
`(assert _assert_...)` and `(assert _obl_...)` that assume the properties at
earlier cycles of the window) and re-run Z3. Environment assumptions
(`_assume_...`) and the target obligation are kept.

  - `unsat` without hypotheses: the property is a ONE-STEP fact (it holds after
    one transition from any state, so the "induction" never used the IH).
  - `sat`   without hypotheses: the proof genuinely NEEDS induction.

The original file must still be `unsat` (otherwise it is not a proof at all).
Every file is reported. The command fails only if a file named with
`--require-inductive` turns out one-step, or if any solver answer is unexpected.

Usage: check_induction.py [--require-inductive NAME ...] -- FILE.smt2 ...
"""

import os
import re
import subprocess
import sys
import tempfile

HYP = re.compile(r"^\(assert (_assert_|_obl_)[A-Za-z0-9_]+\)\s*$")


def z3(path):
    p = subprocess.run(["z3", path], capture_output=True, text=True, timeout=600)
    return p.returncode, p.stdout.strip().splitlines()[0] if p.stdout.strip() else p.stderr.strip()


def main(argv):
    required = set()
    files = []
    mode = None
    for a in argv:
        if a == "--require-inductive":
            mode = "req"
        elif a == "--":
            mode = "files"
        elif mode == "req":
            required.add(a)
        else:
            files.append(a)
    if not files:
        sys.exit("[FAIL] check_induction.py: no files given")
    names = {os.path.basename(f)[: -len(".smt2")] for f in files}
    missing = sorted(required - names)
    if missing:
        sys.exit(f"[FAIL] --require-inductive names not among the checked files: {missing}")

    one_step, inductive, bad = [], [], []
    with tempfile.TemporaryDirectory() as td:
        for f in files:
            name = os.path.basename(f)[: -len(".smt2")]
            with open(f) as fh:
                lines = fh.read().splitlines()
            kept = [ln for ln in lines if not HYP.match(ln)]
            dropped = len(lines) - len(kept)
            rc, out = z3(f)
            if rc != 0 or out != "unsat":
                bad.append(f"{name}: original proof returned '{out}' (rc={rc}), expected unsat")
                continue
            stripped = os.path.join(td, name + "_noih.smt2")
            with open(stripped, "w") as fh:
                fh.write("\n".join(kept) + "\n")
            rc, out = z3(stripped)
            if rc != 0 or out not in ("sat", "unsat"):
                bad.append(f"{name}: hypothesis-free check returned '{out}' (rc={rc})")
                continue
            tag = "REQUIRED-INDUCTIVE" if name in required else "legacy"
            if out == "unsat":
                one_step.append(name)
                print(f"  [IND] {name}: ONE-STEP (unsat with all {dropped} induction hypotheses removed) [{tag}]")
            else:
                inductive.append(name)
                print(f"  [IND] {name}: NEEDS INDUCTION (sat once its {dropped} hypotheses are removed) [{tag}]")
    print(f"=== Induction audit: {len(inductive)} genuinely inductive, {len(one_step)} one-step "
          f"({', '.join(one_step) if one_step else 'none'}) ===")
    for b in bad:
        print(f"[FAIL] {b}")
    weak = sorted(required & set(one_step))
    for w in weak:
        print(f"[FAIL] {w} is declared inductive but holds without its induction hypotheses")
    if bad or weak:
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
