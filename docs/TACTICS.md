# Kernel-checked bit-vector tactics

`import LambdaHDL.Tactics.BitBlast` (or `import LambdaHDL`) provides tactics for bit-vector goals
whose proofs the Lean kernel checks directly. Tests are in `LambdaHDL/Tests/BitBlast.lean`.

| Tactic | Goal | How |
|---|---|---|
| `bv_bits` | `x = y` with `x y : BitVec n`, `n` a numeral | one Boolean goal per bit, closed by `simp` |
| `bv_bits_all` | `∧`/`∨`/`¬`/`→` of such equations, using equations in the hypotheses | every equation in the goal and context is split into bits, then `simp_all` |
| `bv_cases x` | any goal mentioning `x : BitVec n`, `n ≤ 10` a numeral | `2 ^ n` goals with `x` replaced by `0#n`, `1#n`, … (hypotheses about `x` included) |
| `bv1_cases` … `bv4_cases` | — | lemmas: `x = 0#n ∨ x = 1#n ∨ …`, for `rcases` |
| `bv_omega` (core Lean) | linear arithmetic, comparisons, `toNat` | `omega` on `toNat` |

`bv_bits` and `bv_bits_all` know `++`, `extractLsb'`, `setWidth`, `>>>` and `<<<` by a constant,
`&&&`, `|||`, `^^^`, `~~~` and literals. Pass further simp lemmas in brackets:
`bv_bits [myDef]`.

```lean
example (x : BitVec 8) : x.extractLsb' 4 4 ++ x.extractLsb' 0 4 = x := by bv_bits

example (x y : BitVec 8) (hhi : x.extractLsb' 4 4 = y.extractLsb' 4 4)
    (hlo : x.extractLsb' 0 4 = y.extractLsb' 0 4) : x = y := by bv_bits_all

example (x y : BitVec 3) (h : x ^^^ (x >>> 1) = y ^^^ (y >>> 1)) : x = y := by
  revert h; bv_cases x <;> bv_cases y <;> decide
```

## When to use these instead of `bv_decide`

`bv_decide` sends the goal to a SAT solver and checks the solver's LRAT certificate with
compiled code. The proof term it produces depends on the axiom `Lean.ofReduceBool`, which says
"whatever the compiled evaluator returns for this Boolean is true". That trusts the Lean compiler,
the runtime and every `@[implemented_by]`/`@[extern]` function the checker reaches, on top of the
kernel. `make audit` rejects any audited theorem that depends on it.

Use the kernel-checked tactics when:

- the theorem is listed in `LambdaHDL/Proofs/Audit.lean`, or a downstream project wants the same
  allowlist (`propext`, `Classical.choice`, `Quot.sound`);
- the goal is structural: wiring, slicing, concatenation, masking, constant shifts, bitwise logic.
  `bv_bits` cost grows linearly with the width, and each bit is usually a one-line `simp`;
- the goal is linear arithmetic on `toNat` (`bv_omega`);
- a small field (a 2-bit state, a 4-bit opcode) can be enumerated with `bv_cases` and each case
  closed by `decide` or `simp`. Enumeration is exponential: split `x` and `y` of width 3 and you
  have 64 goals. `bv_cases` refuses widths above 10.

`bv_decide` is still the practical choice for wide non-linear arithmetic (a 32-bit multiplier
identity, an adder carry chain checked against `+` at 64 bits) where none of the above finishes.
If you use it, the theorem cannot be added to the audit list; say so next to the theorem.

`make audit` prints every use of `bv_decide`, `native_decide`, `decide +native`,
`Lean.ofReduceBool`, `sorry` and `axiom` in the Lean sources (`scripts/trust_scan.py`). It fails
on `sorry` and `axiom`; the others are reported with file and line. The library currently has no
use of any of them. To make a project fail on `bv_decide` as well, run
`python3 scripts/trust_scan.py --fail-on bv_decide,native_decide`.

## Performance notes

- `bv_bits` on a 32-bit equation of bitwise operations takes well under a second. Proofs that go
  through `+` or `*` are not handled by `bv_bits`; use `bv_omega` or split the arithmetic first.
- Simplify `HExpr.eval` and `HEnv.lookup` before `bv_bits` (see `hexpr_cat_slice` in the tests).
- `bv_cases x <;> decide` evaluates each case in the kernel; keep the per-case goal closed (no free
  variables other than `x`), or use `simp` per case.
