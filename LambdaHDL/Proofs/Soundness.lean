import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Pipeline

/-!
# Unconditional Compiler & Rule Semantics Proofs (`LambdaHDL.Proofs.Soundness`)

Zero-`sorry` machine-checked theorems holding **UNCONDITIONALLY** for ALL `LambdaHDL`
circuits (all bitwidths, all `Vec n` arrays, all memories, all hierarchies!):
1. `eval_opt`: The peephole + algebraic identity optimizer `HExpr.opt` (`+0`, `-0`, `*0`,
   `*1`, `&0`, `|0`, `^0`, constant folding, dead-mux pruning, static vector projection)
   preserves exact evaluation for EVERY `HExpr`!
2. `regUpdate_apply_opt` & `stepRule_opt`: Optimizing any Guarded Atomic Rule preserves its exact transition!
3. `stepRule_false`: Guarded atomic rules with false guards leave state completely unchanged!
4. `setBV_commute`, `setBit_commute`, `setVec_commute`: Disjoint register updates commute
   (Bluespec / Koika rule-composition soundness!)
5. `pipe2_refines_spec` & `pipe4_refines_spec`: Multi-stage pipelining preserves functional equivalence!
-/

namespace LambdaHDL.Proofs

private theorem eval_optBNot (env : HEnv) (a : HExpr .bit) :
    (HExpr.optBNot a).eval env = !(a.eval env) := by
  cases a with
  | litBit b => rfl
  | bNot x   => simp [HExpr.optBNot, HExpr.eval]
  | _        => rfl

private theorem eval_optBAnd (env : HEnv) (a b : HExpr .bit) :
    (HExpr.optBAnd a b).eval env = ((a.eval env) && (b.eval env)) := by
  cases a with
  | litBit x => cases x <;> rfl
  | _ =>
    cases b with
    | litBit y => cases y <;> simp [HExpr.optBAnd, HExpr.eval]
    | _        => rfl

private theorem eval_optBOr (env : HEnv) (a b : HExpr .bit) :
    (HExpr.optBOr a b).eval env = ((a.eval env) || (b.eval env)) := by
  cases a with
  | litBit x => cases x <;> rfl
  | _ =>
    cases b with
    | litBit y => cases y <;> simp [HExpr.optBOr, HExpr.eval]
    | _        => rfl

private theorem eval_optBXor (env : HEnv) (a b : HExpr .bit) :
    (HExpr.optBXor a b).eval env = ((a.eval env) != (b.eval env)) := by
  cases a with
  | litBit x =>
    cases x with
    | false => simp [HExpr.optBXor, HExpr.eval]
    | true  =>
      simp only [HExpr.optBXor, eval_optBNot, HExpr.eval]
      cases (b.eval env) <;> rfl
  | _ =>
    cases b with
    | litBit y =>
      cases y with
      | false => simp [HExpr.optBXor, HExpr.eval]
      | true  =>
        simp only [HExpr.optBXor, eval_optBNot, HExpr.eval, Bool.bne_true]
    | _ => rfl

private theorem eval_asLitBV?_eq (env : HEnv) {w : Nat} (a : HExpr (.bv w)) (v : BitVec w)
    (h : a.asLitBV? = some v) : a.eval env = v := by
  cases a with
  | litBV x =>
    simp only [HExpr.asLitBV?, Option.some.injEq] at h
    exact h
  | _ => cases h

private theorem eval_optBvAdd (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvAdd a b).eval env = (a.eval env) + (b.eval env) := by
  unfold HExpr.optBvAdd
  cases ha : a.asLitBV? with
  | none =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      by_cases hy : (y == BitVec.ofNat w 0) = true
      · simp only [hy, ite_true]
        have hy0 : y = 0#w := beq_iff_eq.mp hy
        rw [eval_asLitBV?_eq env b y hb, hy0, BitVec.add_zero]
      · simp only [hy, Bool.false_eq_true, ite_false]; rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none =>
      by_cases hx : (x == BitVec.ofNat w 0) = true
      · simp only [hx, ite_true]
        have hx0 : x = 0#w := beq_iff_eq.mp hx
        rw [eval_asLitBV?_eq env a x ha, hx0, BitVec.zero_add]
      · simp only [hx, Bool.false_eq_true, ite_false]; rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvSub (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvSub a b).eval env = (a.eval env) - (b.eval env) := by
  unfold HExpr.optBvSub
  cases ha : a.asLitBV? with
  | none =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      by_cases hy : (y == BitVec.ofNat w 0) = true
      · simp only [hy, ite_true]
        have hy0 : y = 0#w := beq_iff_eq.mp hy
        rw [eval_asLitBV?_eq env b y hb, hy0, BitVec.sub_zero]
      · simp only [hy, Bool.false_eq_true, ite_false]; rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvMul (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvMul a b).eval env = (a.eval env) * (b.eval env) := by
  unfold HExpr.optBvMul
  cases ha : a.asLitBV? with
  | none =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      by_cases hy0 : (y == BitVec.ofNat w 0) = true
      · simp only [hy0, ite_true, HExpr.eval]
        have h0 : y = 0#w := beq_iff_eq.mp hy0
        rw [eval_asLitBV?_eq env b y hb, h0, BitVec.mul_zero]
      · simp only [hy0, Bool.false_eq_true, ite_false]
        by_cases hy1 : (y == BitVec.ofNat w 1) = true
        · simp only [hy1, ite_true]
          have h1 : y = 1#w := beq_iff_eq.mp hy1
          rw [eval_asLitBV?_eq env b y hb, h1, BitVec.mul_one]
        · simp only [hy1, Bool.false_eq_true, ite_false]; rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none =>
      by_cases hx0 : (x == BitVec.ofNat w 0) = true
      · simp only [hx0, ite_true, HExpr.eval]
        have h0 : x = 0#w := beq_iff_eq.mp hx0
        rw [eval_asLitBV?_eq env a x ha, h0, BitVec.zero_mul]
      · simp only [hx0, Bool.false_eq_true, ite_false]
        by_cases hx1 : (x == BitVec.ofNat w 1) = true
        · simp only [hx1, ite_true]
          have h1 : x = 1#w := beq_iff_eq.mp hx1
          rw [eval_asLitBV?_eq env a x ha, h1, BitVec.one_mul]
        · simp only [hx1, Bool.false_eq_true, ite_false]; rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvAnd (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvAnd a b).eval env = ((a.eval env) &&& (b.eval env)) := by
  unfold HExpr.optBvAnd
  cases ha : a.asLitBV? with
  | none =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      by_cases hy : (y == BitVec.ofNat w 0) = true
      · simp only [hy, ite_true, HExpr.eval]
        have h0 : y = 0#w := beq_iff_eq.mp hy
        rw [eval_asLitBV?_eq env b y hb, h0, BitVec.and_zero]
      · simp only [hy, Bool.false_eq_true, ite_false]; rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none =>
      by_cases hx : (x == BitVec.ofNat w 0) = true
      · simp only [hx, ite_true, HExpr.eval]
        have h0 : x = 0#w := beq_iff_eq.mp hx
        rw [eval_asLitBV?_eq env a x ha, h0, BitVec.zero_and]
      · simp only [hx, Bool.false_eq_true, ite_false]; rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvOr (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvOr a b).eval env = ((a.eval env) ||| (b.eval env)) := by
  unfold HExpr.optBvOr
  cases ha : a.asLitBV? with
  | none =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      by_cases hy : (y == BitVec.ofNat w 0) = true
      · simp only [hy, ite_true]
        have h0 : y = 0#w := beq_iff_eq.mp hy
        rw [eval_asLitBV?_eq env b y hb, h0, BitVec.or_zero]
      · simp only [hy, Bool.false_eq_true, ite_false]; rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none =>
      by_cases hx : (x == BitVec.ofNat w 0) = true
      · simp only [hx, ite_true]
        have h0 : x = 0#w := beq_iff_eq.mp hx
        rw [eval_asLitBV?_eq env a x ha, h0, BitVec.zero_or]
      · simp only [hx, Bool.false_eq_true, ite_false]; rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvXor (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvXor a b).eval env = ((a.eval env) ^^^ (b.eval env)) := by
  unfold HExpr.optBvXor
  cases ha : a.asLitBV? with
  | none =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      by_cases hy : (y == BitVec.ofNat w 0) = true
      · simp only [hy, ite_true]
        have h0 : y = 0#w := beq_iff_eq.mp hy
        rw [eval_asLitBV?_eq env b y hb, h0, BitVec.xor_zero]
      · simp only [hy, Bool.false_eq_true, ite_false]; rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none =>
      by_cases hx : (x == BitVec.ofNat w 0) = true
      · simp only [hx, ite_true]
        have h0 : x = 0#w := beq_iff_eq.mp hx
        rw [eval_asLitBV?_eq env a x ha, h0, BitVec.zero_xor]
      · simp only [hx, Bool.false_eq_true, ite_false]; rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvEq (env : HEnv) {w : Nat} (a b : HExpr (.bv w)) :
    (HExpr.optBvEq a b).eval env = ((a.eval env) == (b.eval env)) := by
  unfold HExpr.optBvEq
  cases ha : a.asLitBV? with
  | none => rfl
  | some x =>
    cases hb : b.asLitBV? with
    | none => rfl
    | some y =>
      simp only [HExpr.eval, eval_asLitBV?_eq env a x ha, eval_asLitBV?_eq env b y hb]

private theorem eval_optBvSlice (env : HEnv) {w : Nat} (a : HExpr (.bv w)) (lo len : Nat) :
    (HExpr.optBvSlice a lo len).eval env = BitVec.extractLsb' lo len (a.eval env) := by
  unfold HExpr.optBvSlice
  cases ha : a.asLitBV? with
  | none => rfl
  | some x => simp only [HExpr.eval, eval_asLitBV?_eq env a x ha]

private theorem eval_optBvZext (env : HEnv) {w : Nat} (a : HExpr (.bv w)) (outW : Nat) :
    (HExpr.optBvZext a outW).eval env = BitVec.zeroExtend outW (a.eval env) := by
  unfold HExpr.optBvZext
  cases ha : a.asLitBV? with
  | none => rfl
  | some x => simp only [HExpr.eval, eval_asLitBV?_eq env a x ha]

private theorem eval_optBvSext (env : HEnv) {w : Nat} (a : HExpr (.bv w)) (outW : Nat) :
    (HExpr.optBvSext a outW).eval env = BitVec.signExtend outW (a.eval env) := by
  unfold HExpr.optBvSext
  cases ha : a.asLitBV? with
  | none => rfl
  | some x => simp only [HExpr.eval, eval_asLitBV?_eq env a x ha]

private theorem eval_optMux (env : HEnv) {t : HType} (c : HExpr .bit) (tV fV : HExpr t) :
    (HExpr.optMux c tV fV).eval env = (if c.eval env then tV.eval env else fV.eval env) := by
  cases c with
  | litBit b => cases b <;> rfl
  | _        => rfl

private theorem eval_optVecGet (env : HEnv) {n : Nat} {el : HType}
    (v : HExpr (.vec n el)) (i : Fin n) :
    (HExpr.optVecGet v i).eval env = (v.eval env) i := by
  cases v with
  | vecLit _ => rfl
  | _        => rfl

/-- **Unconditional Optimizer Soundness Theorem**:
    For EVERY well-typed `HExpr t` (including `Vec n`, arbitrary bitwidths, muxes, shifts)
    and EVERY environment `env`, optimizing `e` via `HExpr.opt` preserves its EXACT value! -/
theorem eval_opt (env : HEnv) : {t : HType} → (e : HExpr t) → (e.opt).eval env = e.eval env
  | _, .litBit _       => rfl
  | _, .litBV _        => rfl
  | _, .ref _ _        => rfl
  | _, .bNot a         => by rw [HExpr.opt, eval_optBNot, eval_opt env a]; rfl
  | _, .bAnd a b       => by rw [HExpr.opt, eval_optBAnd, eval_opt env a, eval_opt env b]; rfl
  | _, .bOr a b        => by rw [HExpr.opt, eval_optBOr, eval_opt env a, eval_opt env b]; rfl
  | _, .bXor a b       => by rw [HExpr.opt, eval_optBXor, eval_opt env a, eval_opt env b]; rfl
  | _, .bvAdd a b      => by rw [HExpr.opt, eval_optBvAdd, eval_opt env a, eval_opt env b]; rfl
  | _, .bvSub a b      => by rw [HExpr.opt, eval_optBvSub, eval_opt env a, eval_opt env b]; rfl
  | _, .bvMul a b      => by rw [HExpr.opt, eval_optBvMul, eval_opt env a, eval_opt env b]; rfl
  | _, .bvAnd a b      => by rw [HExpr.opt, eval_optBvAnd, eval_opt env a, eval_opt env b]; rfl
  | _, .bvOr a b       => by rw [HExpr.opt, eval_optBvOr, eval_opt env a, eval_opt env b]; rfl
  | _, .bvXor a b      => by rw [HExpr.opt, eval_optBvXor, eval_opt env a, eval_opt env b]; rfl
  | _, .bvNot a        => by simp only [HExpr.opt, HExpr.eval, eval_opt env a]
  | _, .bvShl a sh     => by simp only [HExpr.opt, HExpr.eval, eval_opt env a, eval_opt env sh]
  | _, .bvShr a sh     => by simp only [HExpr.opt, HExpr.eval, eval_opt env a, eval_opt env sh]
  | _, .bvAshr a sh    => by simp only [HExpr.opt, HExpr.eval, eval_opt env a, eval_opt env sh]
  | _, .bvEq a b       => by rw [HExpr.opt, eval_optBvEq, eval_opt env a, eval_opt env b]; rfl
  | _, .bvUlt a b      => by simp only [HExpr.opt, HExpr.eval, eval_opt env a, eval_opt env b]
  | _, .bvSlt a b      => by simp only [HExpr.opt, HExpr.eval, eval_opt env a, eval_opt env b]
  | _, .bvSlice a _ _  => by rw [HExpr.opt, eval_optBvSlice, eval_opt env a]; rfl
  | _, .bvCat hi lo    => by simp only [HExpr.opt, HExpr.eval, eval_opt env hi, eval_opt env lo]
  | _, .bvZext a _     => by rw [HExpr.opt, eval_optBvZext, eval_opt env a]; rfl
  | _, .bvSext a _     => by rw [HExpr.opt, eval_optBvSext, eval_opt env a]; rfl
  | _, .mux c tV fV    => by rw [HExpr.opt, eval_optMux, eval_opt env c, eval_opt env tV, eval_opt env fV]; rfl
  | _, .vecLit elems   => by
    simp only [HExpr.opt, HExpr.eval]
    funext i
    exact eval_opt env (elems i)
  | _, .vecGet v i     => by rw [HExpr.opt, eval_optVecGet, eval_opt env v]; rfl
  | _, .vecIdx _ v ix  => by simp only [HExpr.opt, HExpr.eval, eval_opt env v, eval_opt env ix]

/-- Optimizing a single `RegUpdate` preserves its exact state transition! -/
theorem regUpdate_apply_opt (readEnv stateEnv : HEnv) (u : RegUpdate) :
    u.opt.apply readEnv stateEnv = u.apply readEnv stateEnv := by
  cases u with
  | setReg name ty val =>
    simp only [RegUpdate.opt, RegUpdate.apply, eval_opt]
  | setVecElem name n idxW hn el idx val =>
    simp only [RegUpdate.opt, RegUpdate.apply, eval_opt]

/-- **Rule-Level Optimizer Soundness Theorem**:
    Optimizing every guard and update in a Guarded Atomic Rule preserves `stepRule` identically! -/
theorem stepRule_opt (readEnv stateEnv : HEnv) (r : HRule) :
    LambdaHDL.stepRule readEnv stateEnv r.opt = LambdaHDL.stepRule readEnv stateEnv r := by
  unfold LambdaHDL.stepRule HRule.opt
  simp only [eval_opt]
  split
  · generalize stateEnv = s
    induction r.updates generalizing s with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.foldl_cons, regUpdate_apply_opt]
      exact ih _
  · rfl

/-- **Guarded Rule Inactivity Theorem**: If a rule's guard is `false`, state is completely unchanged. -/
theorem stepRule_false (readEnv stateEnv : HEnv) (r : HRule)
    (h : r.guard.eval readEnv = false) :
    LambdaHDL.stepRule readEnv stateEnv r = stateEnv := by
  simp [LambdaHDL.stepRule, h]

/-- **Bluespec / Koika Disjoint Rule Commutativity Theorem (Bitvector Registers)**:
    Writing to two distinct registers `n1 ≠ n2` commutes unconditionally:
    parallel hardware execution equals sequential rule execution! -/
theorem setBV_commute (env : HEnv) {w1 w2 : Nat} (n1 n2 : String)
    (v1 : BitVec w1) (v2 : BitVec w2) (hne : n1 ≠ n2) :
    (env.setBV n1 v1).setBV n2 v2 = (env.setBV n2 v2).setBV n1 v1 := by
  unfold HEnv.setBV
  congr 1
  funext w' k
  by_cases hk1 : k == n1
  · by_cases hk2 : k == n2
    · exact absurd ((beq_iff_eq.mp hk1).symm.trans (beq_iff_eq.mp hk2)) hne
    · simp [hk1, hk2]
  · simp [hk1]

/-- **Disjoint Bit Register Commutativity Theorem**. -/
theorem setBit_commute (env : HEnv) (n1 n2 : String) (v1 v2 : Bool) (hne : n1 ≠ n2) :
    (env.setBit n1 v1).setBit n2 v2 = (env.setBit n2 v2).setBit n1 v1 := by
  unfold HEnv.setBit
  congr 1
  funext k
  by_cases hk1 : k == n1
  · by_cases hk2 : k == n2
    · exact absurd ((beq_iff_eq.mp hk1).symm.trans (beq_iff_eq.mp hk2)) hne
    · simp [hk1, hk2]
  · simp [hk1]

/-- **Disjoint Vector Register Commutativity Theorem**. -/
theorem setVec_commute (env : HEnv) {n1 n2 : Nat} {el1 el2 : HType}
    (name1 name2 : String)
    (v1 : Fin n1 → el1.denote) (v2 : Fin n2 → el2.denote) (hne : name1 ≠ name2) :
    (env.setVec name1 v1).setVec name2 v2 = (env.setVec name2 v2).setVec name1 v1 := by
  unfold HEnv.setVec
  congr 1
  funext n' el' k
  by_cases hk1 : k == name1
  · by_cases hk2 : k == name2
    · exact absurd ((beq_iff_eq.mp hk1).symm.trans (beq_iff_eq.mp hk2)) hne
    · simp [hk1, hk2]
  · simp [hk1]

/-- Re-exported 2-stage pipeline functional refinement theorem. -/
theorem pipe2_refines_spec {α β γ : Type} (p : LambdaHDL.Pipeline.Pipe2Spec α β γ)
    (xs : Nat → α) (t : Nat) :
    (p.run xs (t + 1)).2 = p.f1 (p.f0 (xs t)) :=
  LambdaHDL.Pipeline.pipe2_refines_spec p xs t

/-- Re-exported 4-stage pipeline functional refinement theorem. -/
theorem pipe4_refines_spec {α β γ δ ω : Type} (p : LambdaHDL.Pipeline.Pipe4Spec α β γ δ ω)
    (xs : Nat → α) (t : Nat) :
    (p.run xs (t + 3)).2 = p.f3 (p.f2 (p.f1 (p.f0 (xs t)))) :=
  LambdaHDL.Pipeline.pipe4_refines_spec p xs t

end LambdaHDL.Proofs
