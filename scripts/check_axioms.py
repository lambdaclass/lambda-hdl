#!/usr/bin/env python3
"""Strict Lean 4 axiom allowlist gate for `make audit`.

Fails closed on ANY axiom outside `{propext, Classical.choice, Quot.sound}`
(blocking `sorryAx`, `_native.bv_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
and any custom user `axiom` declarations).
"""

import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    lines = [ln.strip() for ln in sys.stdin if ln.strip()]
    count = 0
    for ln in lines:
        if "error:" in ln.lower():
            sys.exit(f"[FAIL] Lean error during audit: {ln}")
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        if m:
            axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
            disallowed = sorted(axioms - ALLOWED)
            if disallowed:
                sys.exit(f"[FAIL] Disallowed axioms {disallowed} in: {ln}")
            count += 1
        elif "does not depend on any axioms" in ln:
            count += 1
    if count < 130:
        sys.exit(f"[FAIL] Expected >= 130 audited theorems, got {count}!")
    print(f"=== AXIOM AUDIT PASS: {count} theorems verified with STRICT ALLOWLIST (propext / Classical.choice / Quot.sound ONLY)! ===")


if __name__ == "__main__":
    main()
