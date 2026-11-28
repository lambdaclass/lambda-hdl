import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.DAG

/-!
# Verified Dead-Code Elimination Pass (`LambdaHDL.Core.DCE`)

Total backward-liveness dead-wire elimination pass (`dceWires`, `dceModule`) with
machine-checked, zero-`sorry`, zero-axiom soundness proofs:

- **`dceWires_sound`**: Evaluating the pruned wire list `dceWires roots wires` agrees
  **bit-for-bit** with evaluating the full wire list `wires` on EVERY live root signal
  `nm ∈ roots` — for **ARBITRARY** wire lists and **ARBITRARY** initial environments!
- **`dceWires_eval_expr_sound`**: Any `HExpr t` whose free references are in `roots`
  evaluates **identically** after dead-wire elimination!
-/

namespace LambdaHDL.DCE

open LambdaHDL LambdaHDL.DAG

/-- Single backward-liveness step over a `WireDecl`: keeps `w` iff `w.name` is live,
    and marks all signals referenced by `w.expr` as live. -/
def dceWiresStep (w : WireDecl) (acc : List String × List WireDecl) :
    List String × List WireDecl :=
  let (live, kept) := acc
  if live.contains w.name then
    (w.expr.freeRefs.map (·.1) ++ live, w :: kept)
  else
    (live, kept)

/-- Eliminate all dead wires not transitively reachable from `roots`. -/
def dceWires (roots : List String) (wires : List WireDecl) : List WireDecl :=
  (wires.foldr dceWiresStep (roots, [])).2

/-- Collect all externally-observable live signal roots of an `HModule` (outputs,
    rules, memories, submodules, assertions, and assumptions). -/
def moduleLiveRoots (m : HModule) : List String :=
  let outRefs := m.outputs.flatMap fun o => o.expr.freeRefs.map (·.1)
  let ruleRefs := m.rules.flatMap fun r =>
    r.guard.freeRefs.map (·.1) ++ r.updates.flatMap fun u => u.freeRefs.map (·.1)
  let memRefs := m.mems.flatMap fun mem =>
    (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
     mem.wAddr.freeRefs ++ mem.wData.freeRefs).map (·.1)
  let subRefs := m.submods.flatMap fun sub =>
    sub.inWires.flatMap fun iw => iw.expr.freeRefs.map (·.1)
  let assertRefs := m.asserts.flatMap fun a => a.cond.freeRefs.map (·.1)
  let assumeRefs := m.assumes.flatMap fun a => a.cond.freeRefs.map (·.1)
  (outRefs ++ ruleRefs ++ memRefs ++ subRefs ++ assertRefs ++ assumeRefs).eraseDups

/-- Apply verified dead-wire elimination to an `HModule`. -/
def dceModule (m : HModule) : HModule :=
  { m with wires := dceWires (moduleLiveRoots m) m.wires }

/-! ## Machine-Checked Soundness Proofs (Zero `sorry`) -/

/-- Two hardware environments agree on every signal name in `S`. -/
def EnvAgreeOn (S : List String) (e1 e2 : HEnv) : Prop :=
  ∀ (t : HType) (nm : String), nm ∈ S → e1.lookup t nm = e2.lookup t nm

private theorem lookup_setVal_ne' (env : HEnv) {t1 t2 : HType} (nm1 nm2 : String)
    (v : t1.denote) (hne : nm2 ≠ nm1) :
    (env.setVal (t := t1) nm1 v).lookup t2 nm2 = env.lookup t2 nm2 := by
  cases t1 <;> cases t2 <;>
    simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec, hne]

private theorem lookup_setVal_eq_of_eq (e1 e2 : HEnv) {t1 t2 : HType} (nm1 nm2 : String)
    (v : t1.denote) (hEq : e1.lookup t2 nm2 = e2.lookup t2 nm2) :
    (e1.setVal (t := t1) nm1 v).lookup t2 nm2 = (e2.setVal (t := t1) nm1 v).lookup t2 nm2 := by
  by_cases hnm : nm2 = nm1
  · subst hnm
    cases t1 <;> cases t2 <;>
      simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec] at hEq ⊢ <;>
      repeat (first | rfl | exact hEq | split)
  · rw [lookup_setVal_ne' e1 nm1 nm2 v hnm, lookup_setVal_ne' e2 nm1 nm2 v hnm]
    exact hEq

/-- If `e1` and `e2` agree on all signal names in `S`, and every free ref of `e` lies in `S`,
    then `e.eval e1 = e.eval e2`! -/
theorem eval_eq_of_envAgreeOn {t : HType} (e : HExpr t) (S : List String) (e1 e2 : HEnv)
    (hSub : ∀ p ∈ e.freeRefs, p.1 ∈ S) (hAgree : EnvAgreeOn S e1 e2) :
    e.eval e1 = e.eval e2 := by
  induction e with
  | litBit _ => rfl
  | litBV _ => rfl
  | ref ty nm =>
    exact hAgree ty nm (hSub (nm, ty) (by simp [HExpr.freeRefs]))
  | bNot a ih =>
    simp only [HExpr.eval]; rw [ih hSub]
  | bvNot a ih | bvSlice a _ _ ih | bvZext a _ ih | bvSext a _ ih | vecGet a _ ih =>
    simp only [HExpr.eval]; rw [ih hSub]
  | bAnd a b iha ihb | bOr a b iha ihb | bXor a b iha ihb
  | bvAdd a b iha ihb | bvSub a b iha ihb | bvMul a b iha ihb
  | bvAnd a b iha ihb | bvOr a b iha ihb | bvXor a b iha ihb
  | bvShl a b iha ihb | bvShr a b iha ihb | bvAshr a b iha ihb
  | bvEq a b iha ihb | bvUlt a b iha ihb | bvSlt a b iha ihb
  | bvCat a b iha ihb =>
    simp only [HExpr.eval]
    rw [iha (fun p hp => hSub p (List.mem_append_left _ hp)),
        ihb (fun p hp => hSub p (List.mem_append_right _ hp))]
  | mux c a b ihc iha ihb =>
    simp only [HExpr.eval]
    rw [ihc (fun p hp => hSub p (List.mem_append_left _ (List.mem_append_left _ hp))),
        iha (fun p hp => hSub p (List.mem_append_left _ (List.mem_append_right _ hp))),
        ihb (fun p hp => hSub p (List.mem_append_right _ hp))]
  | vecLit elems ih =>
    simp only [HExpr.eval]; funext i
    exact ih i (fun p hp => hSub p (by
      simp only [HExpr.freeRefs, List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, hp⟩))
  | vecIdx hn v ix ihv ihix =>
    have hv := ihv (fun p hp => hSub p (List.mem_append_left _ hp))
    have hix := ihix (fun p hp => hSub p (List.mem_append_right _ hp))
    simp only [HExpr.eval, hv, hix]

private theorem dceWires_foldr_sound (roots : List String) (ws : List WireDecl) :
    ∀ (e1 e2 : HEnv),
      EnvAgreeOn (ws.foldr dceWiresStep (roots, [])).1 e1 e2 →
      EnvAgreeOn roots (evalWires e1 ws) (evalWires e2 (ws.foldr dceWiresStep (roots, [])).2) := by
  induction ws with
  | nil =>
    intro e1 e2 hAgree
    exact hAgree
  | cons w ws ih =>
    intro e1 e2 hAgree
    simp only [List.foldr_cons, dceWiresStep] at hAgree ⊢
    cases hCont : (ws.foldr dceWiresStep (roots, [])).1.contains w.name with
    | true =>
      simp only [hCont, ↓reduceIte] at hAgree ⊢
      have hValEq : w.expr.eval e1 = w.expr.eval e2 := by
        apply eval_eq_of_envAgreeOn w.expr
          (w.expr.freeRefs.map (·.1) ++ (ws.foldr dceWiresStep (roots, [])).1) e1 e2
        · intro p hp
          exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        · exact hAgree
      have hTailAgree : EnvAgreeOn (ws.foldr dceWiresStep (roots, [])).1
          (e1.setVal (t := w.ty) w.name (w.expr.eval e1))
          (e2.setVal (t := w.ty) w.name (w.expr.eval e2)) := by
        rw [hValEq]
        intro t nm hnm
        exact lookup_setVal_eq_of_eq e1 e2 w.name nm _ (hAgree t nm (List.mem_append_right _ hnm))
      exact ih _ _ hTailAgree
    | false =>
      simp only [hCont] at hAgree ⊢
      have hNotMem : w.name ∉ (ws.foldr dceWiresStep (roots, [])).1 := by
        intro hmem
        have : (ws.foldr dceWiresStep (roots, [])).1.contains w.name = true :=
          List.contains_iff_mem.mpr hmem
        rw [hCont] at this
        exact Bool.false_ne_true this
      have hTailAgree : EnvAgreeOn (ws.foldr dceWiresStep (roots, [])).1
          (e1.setVal (t := w.ty) w.name (w.expr.eval e1)) e2 := by
        intro t nm hnm
        have hne : nm ≠ w.name := fun heq => hNotMem (heq ▸ hnm)
        rw [lookup_setVal_ne' e1 w.name nm _ hne]
        exact hAgree t nm hnm
      exact ih _ _ hTailAgree

/-- **Dead-Code Elimination Soundness Theorem (`dceWires_sound`)**:
    For ANY initial environment `env`, ANY live root list `roots`, ANY wire list `wires`,
    and ANY live signal `(t, nm)` with `nm ∈ roots`, evaluating `dceWires roots wires`
    produces the **EXACT SAME value** as evaluating the full unpruned `wires`! -/
theorem dceWires_sound (env : HEnv) (roots : List String) (wires : List WireDecl)
    (t : HType) (nm : String) (hLive : nm ∈ roots) :
    (evalWires env (dceWires roots wires)).lookup t nm =
      (evalWires env wires).lookup t nm :=
  (dceWires_foldr_sound roots wires env env (fun _ _ _ => rfl) t nm hLive).symm

/-- **Expression-Level DCE Soundness Corollary (`dceWires_eval_expr_sound`)**:
    Any hardware expression `e : HExpr t` whose free references lie in `roots`
    evaluates **bit-for-bit identically** after dead-wire elimination! -/
theorem dceWires_eval_expr_sound (env : HEnv) (roots : List String) (wires : List WireDecl)
    {t : HType} (e : HExpr t) (hSub : ∀ p ∈ e.freeRefs, p.1 ∈ roots) :
    e.eval (evalWires env (dceWires roots wires)) = e.eval (evalWires env wires) :=
  eval_eq_of_envAgreeOn e roots _ _ hSub
    (fun ty nm hnm => dceWires_sound env roots wires ty nm hnm)

end LambdaHDL.DCE
