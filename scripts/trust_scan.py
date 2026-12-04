#!/usr/bin/env python3
"""List every place in the Lean sources that widens the trusted base.

`make audit` runs this after the axiom allowlist check. The allowlist only covers the theorems
listed in `LambdaHDL/Proofs/Audit.lean`; this scan covers every `.lean` file, so a proof that
uses `bv_decide` (or `native_decide`) somewhere else is still reported with its file and line.

Reported tokens:
  bv_decide        SAT + LRAT certificate checked by compiled code (Lean.ofReduceBool)
  native_decide    `decide` evaluated by compiled code (Lean.ofReduceBool)
  decide +native   same as native_decide
  ofReduceBool / ofReduceNat   the underlying axioms, used directly
  sorry            unfinished proof
  axiom            a user-declared axiom

Comments and string literals are ignored. By default the scan only reports; pass
`--fail-on bv_decide,native_decide` (any subset of the tags above) to make it fail when one of
them is found.
"""

import argparse
import pathlib
import re
import sys

PATTERNS = {
    "bv_decide": re.compile(r"\bbv_decide\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "decide +native": re.compile(r"\bdecide\s*\+native\b"),
    "ofReduceBool": re.compile(r"\bofReduce(Bool|Nat)\b"),
    "sorry": re.compile(r"\bsorry\b"),
    "axiom": re.compile(r"^\s*(private\s+|protected\s+)?axiom\s", re.MULTILINE),
}

DEFAULT_ROOTS = ["LambdaHDL", "examples"]


def strip_comments_and_strings(src: str) -> str:
    """Blank out comments and string literals, keeping newlines so line numbers survive."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif src.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('"' + " " * (min(j, n - 1) - i - 1) + '"')
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan(root: pathlib.Path, dirs):
    hits = []
    for d in dirs:
        base = root / d
        if not base.exists():
            continue
        for path in sorted(base.rglob("*.lean")):
            if ".lake" in path.parts:
                continue
            code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
            for tag, pat in PATTERNS.items():
                for m in pat.finditer(code):
                    line = code.count("\n", 0, m.start()) + 1
                    hits.append((tag, path.relative_to(root), line))
    return hits


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=pathlib.Path(__file__).resolve().parent.parent, type=pathlib.Path)
    ap.add_argument("--fail-on", default="", help="comma-separated tags that make the scan fail")
    ap.add_argument("dirs", nargs="*", default=DEFAULT_ROOTS)
    args = ap.parse_args()

    fail_on = {t.strip() for t in args.fail_on.split(",") if t.strip()}
    unknown = fail_on - PATTERNS.keys()
    if unknown:
        sys.exit(f"[FAIL] unknown tags for --fail-on: {sorted(unknown)}")

    hits = scan(args.root, args.dirs)
    print("=== Trusted-base scan (bv_decide / native_decide / ofReduceBool / sorry / axiom) ===")
    for tag in PATTERNS:
        tagged = [h for h in hits if h[0] == tag]
        print(f"  {tag:15s} {len(tagged)} use(s)")
        for _, path, line in tagged:
            print(f"    {path}:{line}")
    bad = [h for h in hits if h[0] in fail_on]
    if bad:
        sys.exit(f"[FAIL] {len(bad)} use(s) of {sorted(fail_on)} found")


if __name__ == "__main__":
    main()
