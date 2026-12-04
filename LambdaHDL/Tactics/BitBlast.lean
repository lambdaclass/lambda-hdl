import Lean

/-!
# Kernel-checked bit-blasting tactics (`LambdaHDL.Tactics.BitBlast`)

`bv_decide` proves bit-vector goals by running a SAT solver and checking its LRAT certificate
with compiled code. The resulting proof depends on the axiom `Lean.ofReduceBool`, which trusts
the Lean compiler and runtime. The tactics here prove the same kinds of goals with proofs that the
kernel checks term by term. Every theorem proved with them depends only on `propext`,
`Classical.choice` and `Quot.sound`, so `make audit` accepts it.

* `bv_bits` proves an equation between bit-vectors of literal width by splitting it into one
  Boolean goal per bit index (`BitVec.eq_of_getLsbD_eq`) and evaluating each with `simp`. It
  handles `++`, `extractLsb'`, `setWidth`, constant shifts, `&&&`, `|||`, `^^^`, `~~~` and
  literals.
* `bv_bits_all` does the same for a propositional combination of bit-vector equations, and uses
  the bit-vector equations among the hypotheses.
* `bv_cases x` splits a goal over a variable `x : BitVec n` of small literal width into `2 ^ n`
  goals, one per value, with `x` replaced by the literal `k#n`. `bv1_cases` … `bv4_cases` are
  the same enumeration as disjunctions.

See `docs/TACTICS.md` for when to use each one instead of `bv_decide`.
-/

namespace LambdaHDL.BitBlast

theorem forall_lt_succ {P : Nat → Prop} {n : Nat} :
    (∀ i, i < n + 1 → P i) ↔ (∀ i, i < n → P i) ∧ P n := by
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · intro ⟨h1, h2⟩ i hi
    by_cases h : i < n
    · exact h1 i h
    · have : i = n := by omega
      subst this; exact h2

theorem forall_lt_zero {P : Nat → Prop} : (∀ i, i < 0 → P i) ↔ True := by
  simp

theorem eq_iff_bits {w : Nat} {x y : BitVec w} :
    x = y ↔ ∀ i, i < w → x.getLsbD i = y.getLsbD i :=
  ⟨fun h _ _ => h ▸ rfl, BitVec.eq_of_getLsbD_eq⟩

theorem ne_iff_bits {w : Nat} {x y : BitVec w} :
    x ≠ y ↔ ¬ ∀ i, i < w → x.getLsbD i = y.getLsbD i := by
  rw [Ne, eq_iff_bits]

/-- Every value of `BitVec n` is `BitVec.ofNat n k` for some `k < N`, where `N = 2 ^ n`. -/
theorem forall_bv_of_lt {n N : Nat} {P : BitVec n → Prop} (hN : 2 ^ n = N)
    (h : ∀ k, k < N → P (BitVec.ofNat n k)) : ∀ x : BitVec n, P x := by
  intro x
  have hx : BitVec.ofNat n x.toNat = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  rw [← hx]
  exact h x.toNat (hN ▸ x.isLt)

theorem nat_lt_succ_cases {P : Nat → Prop} {n : Nat} (h0 : ∀ i, i < n → P i) (hn : P n) :
    ∀ i, i < n + 1 → P i :=
  forall_lt_succ.mpr ⟨h0, hn⟩

theorem nat_lt_zero_cases {P : Nat → Prop} : ∀ i, i < 0 → P i :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- Every 1-bit value is one of the two literals. -/
theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  bv_omega

/-- Every 2-bit value is one of the four literals. -/
theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  bv_omega

/-- Every 3-bit value is one of the eight literals. -/
theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  bv_omega

/-- Every 4-bit value is one of the sixteen literals. -/
theorem bv4_cases (x : BitVec 4) :
    x = 0x0#4 ∨ x = 0x1#4 ∨ x = 0x2#4 ∨ x = 0x3#4 ∨
    x = 0x4#4 ∨ x = 0x5#4 ∨ x = 0x6#4 ∨ x = 0x7#4 ∨
    x = 0x8#4 ∨ x = 0x9#4 ∨ x = 0xA#4 ∨ x = 0xB#4 ∨
    x = 0xC#4 ∨ x = 0xD#4 ∨ x = 0xE#4 ∨ x = 0xF#4 := by
  bv_omega

/-- Largest width `bv_cases` accepts (`2 ^ 10 = 1024` goals). -/
def bvCasesMaxWidth : Nat := 10

open Lean Meta Elab Tactic in
/-- Split the main goal on `x : BitVec n` (`n` a literal, at most `bvCasesMaxWidth`): one goal
    per value `k < 2 ^ n`, in increasing order, with `x` replaced by `k#n`. Hypotheses that
    mention `x` are reverted first and reintroduced in every case. -/
def bvCasesCore (x : TSyntax `ident) : TacticM Unit := withMainContext do
  let fv ← getFVarId x
  let ty ← whnfR (← instantiateMVars (← fv.getType))
  unless ty.isAppOfArity ``BitVec 1 do
    throwError "bv_cases: {x} has type {ty}, not BitVec n"
  let some w ← (evalNat (ty.getArg! 0)).run
    | throwError "bv_cases: the width of {x} must be a numeral, got {ty}"
  if w > bvCasesMaxWidth then
    throwError "bv_cases: width {w} gives {(2 ^ w : Nat)} goals; split the vector first or use bv_omega"
  let g0 :: rest ← getGoals | throwError "bv_cases: no goals"
  let (reverted, g) ← g0.revert #[fv]
  let N := 2 ^ w
  setGoals [g]
  evalTactic (← `(tactic|
    refine LambdaHDL.BitBlast.forall_bv_of_lt (N := $(quote N)) (by rfl) ?_))
  let mut cur ← getMainGoal
  let mut cases : List MVarId := []
  for j in (List.range N).reverse do
    setGoals [cur]
    evalTactic (← `(tactic|
      refine LambdaHDL.BitBlast.nat_lt_succ_cases (n := $(quote j)) ?_ ?_))
    let [h0, hn] ← getGoals | throwError "bv_cases: unexpected goals after splitting at {j}"
    cases := hn :: cases
    cur := h0
  setGoals [cur]
  evalTactic (← `(tactic| exact LambdaHDL.BitBlast.nat_lt_zero_cases))
  let mut out : List MVarId := []
  for c in cases do
    let c ← c.replaceTargetDefEq (← instantiateMVars (← c.getType)).headBeta
    let (_, c) ← c.introNP (reverted.size - 1)
    out := out ++ [c]
  setGoals (out ++ rest)

/-- `bv_cases x` splits the goal on `x : BitVec n` for a small literal `n`: `2 ^ n` goals, the
    `k`-th with `x` replaced by `k#n`. Kernel-checked. Usually followed by `<;> decide` or
    `<;> simp`. -/
syntax (name := bvCases) "bv_cases " ident : tactic

open Lean Elab Tactic in
@[tactic bvCases] def evalBvCases : Tactic := fun stx =>
  match stx with
  | `(tactic| bv_cases $x:ident) => bvCasesCore x
  | _ => throwUnsupportedSyntax

end LambdaHDL.BitBlast

/-- Prove an equation between bit-vectors of literal width bit by bit: one Boolean goal per bit
    index, each closed by `simp`. Kernel-checked (no `Lean.ofReduceBool`). Extra simp lemmas can
    be passed: `bv_bits [foo, bar]`. -/
syntax "bv_bits" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| bv_bits) => `(tactic| bv_bits [])
  | `(tactic| bv_bits [$ls,*]) => `(tactic| (
      apply BitVec.eq_of_getLsbD_eq
      simp -index only [LambdaHDL.BitBlast.forall_lt_succ, LambdaHDL.BitBlast.forall_lt_zero,
        BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.extractLsb'_toNat, $ls,*]
      simp))

/-- Like `bv_bits`, for a propositional combination (`∧`, `∨`, `¬`, `→`) of bit-vector equations
    of literal width, using the bit-vector equations in the local context: every equation in the
    goal and in the hypotheses is split into one equation per bit, then `simp_all` closes the
    Boolean goal. Kernel-checked. -/
syntax "bv_bits_all" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| bv_bits_all) => `(tactic| bv_bits_all [])
  | `(tactic| bv_bits_all [$ls,*]) => `(tactic| (
      try simp only [LambdaHDL.BitBlast.eq_iff_bits, LambdaHDL.BitBlast.forall_lt_succ,
        LambdaHDL.BitBlast.forall_lt_zero] at *
      try simp -index only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not,
        BitVec.getElem_append, BitVec.getElem_extractLsb', BitVec.getElem_and,
        BitVec.getElem_or, BitVec.getElem_xor, BitVec.getElem_not, BitVec.getElem_ushiftRight,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, ↓reduceDIte, $ls,*] at *
      simp_all))
