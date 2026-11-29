import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.DAG
import LambdaHDL.Core.Check
import LambdaHDL.Proofs.StepCongr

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
    rules, memories incl. extraReads & wStrb, submodules, blackboxes, assertions,
    assumptions, and reachability covers). -/
def moduleLiveRoots (m : HModule) : List String :=
  let outRefs := m.outputs.flatMap fun o => o.expr.freeRefs.map (·.1)
  let ruleRefs := m.rules.flatMap fun r =>
    r.guard.freeRefs.map (·.1) ++ r.updates.flatMap fun u => u.freeRefs.map (·.1)
  let memRefs := m.mems.flatMap fun mem =>
    let extraRefs := mem.extraReads.flatMap fun rp => rp.rAddr.freeRefs ++ rp.rEn.freeRefs
    let strbRefs  := match mem.wStrb with | some s => s.freeRefs | none => []
    (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
     mem.wAddr.freeRefs ++ mem.wData.freeRefs ++ extraRefs ++ strbRefs).map (·.1)
  let subRefs := m.submods.flatMap fun sub =>
    sub.inWires.flatMap fun iw => iw.expr.freeRefs.map (·.1)
  let bbRefs := m.blackboxes.flatMap fun bb =>
    bb.inWires.flatMap fun iw => iw.expr.freeRefs.map (·.1)
  let assertRefs := m.asserts.flatMap fun a => a.cond.freeRefs.map (·.1)
  let assumeRefs := m.assumes.flatMap fun a => a.cond.freeRefs.map (·.1)
  let coverRefs  := m.covers.flatMap fun c => c.cond.freeRefs.map (·.1)
  (outRefs ++ ruleRefs ++ memRefs ++ subRefs ++ bbRefs ++ assertRefs ++ assumeRefs ++ coverRefs).eraseDups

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

/-- Topologically-ordered acyclic wire list: no wire reads itself or any later wire. -/
def TopSorted : List WireDecl → Prop
  | [] => True
  | w :: ws => (∀ w' ∈ w :: ws, ∀ ty, (w'.name, ty) ∉ w.expr.freeRefs) ∧ TopSorted ws

private theorem topSorted_of_sublist : ∀ {l1 l2 : List WireDecl}, l1.Sublist l2 → TopSorted l2 → TopSorted l1
  | _, _, .slnil, _ => trivial
  | _, _, .cons _ hs, h => topSorted_of_sublist hs h.2
  | _, _, .cons_cons w hs, h =>
    ⟨fun w' hw' ty => h.1 w' (by
        rcases List.mem_cons.mp hw' with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem w (hs.subset hmem)) ty,
      topSorted_of_sublist hs h.2⟩

private theorem dceWires_sublist (roots : List String) (ws : List WireDecl) :
    (dceWires roots ws).Sublist ws := by
  unfold dceWires
  induction ws with
  | nil => exact .slnil
  | cons w rest ih =>
    simp only [List.foldr_cons, dceWiresStep]
    split
    · exact .cons_cons w ih
    · exact .cons w ih

private theorem lookup_setVal_other_pair (env : HEnv) {t1 t2 : HType} (nm1 nm2 : String)
    (v : t1.denote) (hne : ¬(nm1 = nm2 ∧ t1 = t2)) :
    (env.setVal (t := t1) nm1 v).lookup t2 nm2 = env.lookup t2 nm2 := by
  by_cases hnm : nm2 = nm1
  · subst hnm
    have hty : t1 ≠ t2 := fun h => hne ⟨rfl, h⟩
    cases t1 <;> cases t2 <;>
      simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec] at hty ⊢
    · intro hw; exact absurd hw.symm hty
    · intro hn hel; exact absurd hel.symm (hty hn.symm)
  · exact lookup_setVal_ne' env nm1 nm2 v hnm

private theorem lookup_setVal_same_pair (env : HEnv) {t : HType} (nm : String) (v : t.denote) :
    (env.setVal (t := t) nm v).lookup t nm = v := by
  cases t <;> simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec]

private theorem evalWires_lookup_outside (env : HEnv) (ws : List WireDecl) (t : HType) (nm : String)
    (hOut : ∀ w ∈ ws, ¬(w.name = nm ∧ w.ty = t)) :
    (evalWires env ws).lookup t nm = env.lookup t nm := by
  induction ws generalizing env with
  | nil => rfl
  | cons w rest ih =>
    change (evalWires (env.setVal (t := w.ty) w.name (w.expr.eval env)) rest).lookup t nm = env.lookup t nm
    rw [ih _ (fun w' hw' => hOut w' (List.mem_cons_of_mem w hw'))]
    exact lookup_setVal_other_pair env w.name nm _ (hOut w List.mem_cons_self)

private theorem evalWires_lookup_idem_helper (ws : List WireDecl) (hTS : TopSorted ws) :
    ∀ (e1 e2 : HEnv),
      (∀ t nm, (∀ w ∈ ws, ¬(w.name = nm ∧ w.ty = t)) → e1.lookup t nm = e2.lookup t nm) →
      ∀ t nm, (evalWires e1 ws).lookup t nm = (evalWires e2 ws).lookup t nm := by
  induction ws with
  | nil =>
    intro e1 e2 hAgree t nm
    exact hAgree t nm (fun _ h => nomatch h)
  | cons w rest ih =>
    intro e1 e2 hAgree t nm
    change (evalWires (e1.setVal (t := w.ty) w.name (w.expr.eval e1)) rest).lookup t nm =
      (evalWires (e2.setVal (t := w.ty) w.name (w.expr.eval e2)) rest).lookup t nm
    have hWeq : w.expr.eval e1 = w.expr.eval e2 := by
      apply eval_eq_of_envAgreeOn w.expr (w.expr.freeRefs.map (·.1)) e1 e2
      · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      · intro ty rnm hrnm
        rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty'⟩, hmem, rfl⟩
        apply hAgree ty rnm'
        intro w' hw' ⟨heq, _⟩
        exact hTS.1 w' hw' ty' (heq ▸ hmem)
    rw [hWeq]
    apply ih hTS.2 (e1.setVal (t := w.ty) w.name (w.expr.eval e2))
      (e2.setVal (t := w.ty) w.name (w.expr.eval e2))
    intro t' nm' hNotRest
    by_cases hMatch : w.name = nm' ∧ w.ty = t'
    · rcases hMatch with ⟨rfl, rfl⟩
      rw [lookup_setVal_same_pair, lookup_setVal_same_pair]
    · rw [lookup_setVal_other_pair e1 w.name nm' _ hMatch,
          lookup_setVal_other_pair e2 w.name nm' _ hMatch]
      apply hAgree t' nm'
      intro w' hw'
      rcases List.mem_cons.mp hw' with rfl | hm
      · exact hMatch
      · exact hNotRest w' hm

/-- Evaluating a topologically-sorted acyclic wire list twice agrees on EVERY signal lookup with evaluating it once! -/
theorem evalWires_idempotent (env : HEnv) (ws : List WireDecl) (hTS : TopSorted ws)
    (t : HType) (nm : String) :
    (evalWires (evalWires env ws) ws).lookup t nm = (evalWires env ws).lookup t nm :=
  evalWires_lookup_idem_helper ws hTS (evalWires env ws) env
    (fun ty nm' hOut => evalWires_lookup_outside env ws ty nm' hOut) t nm

/-! ## The Boolean checker decides `TopSorted` -/

/-- `Check.topSortedB` (run first by `Check.checkModule`) decides `TopSorted`. -/
theorem topSortedB_iff : ∀ ws : List WireDecl, Check.topSortedB ws = true ↔ TopSorted ws
  | [] => by simp [Check.topSortedB, TopSorted]
  | w :: ws => by
    simp only [Check.topSortedB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      TopSorted, topSortedB_iff ws]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun w' hw' ty hmem => h1 w' hw' (w'.name, ty) hmem rfl, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun w' hw' p hp heq => h1 w' hw' p.2 ?_, h2⟩
      rw [← heq]; exact hp

/-- **Checker acceptance implies `TopSorted`**: any module accepted by `Check.checkModule`
    (for any child lookup and fuel; `Check.checkDesign` calls it on every module) has a
    topologically sorted wire list, discharging the `TopSorted` hypothesis of
    `stepModule_dce_eq` and `CSEModule.stepModule_cseModule_eq`. -/
theorem checkModule_topSorted (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat)
    (h : Check.checkModule m lookupMod fuel = .ok ()) : TopSorted m.wires := by
  cases hb : Check.topSortedB m.wires with
  | true => exact (topSortedB_iff m.wires).mp hb
  | false =>
    simp only [Check.checkModule, hb, Bool.not_false, ite_true] at h
    cases h

/-! ## Whole-module DCE (submodules and memories included) -/

open LambdaHDL.StepCongr in
/-- **Whole-Module Dead-Code Elimination Preservation (`stepModule_dce_eq`)**:
    For any module whose wire list is topologically sorted (`TopSorted m.wires`, implied by
    `Check.checkModule` acceptance via `checkModule_topSorted`), `dceModule m` produces exactly
    the same `(nextState, outEnv)` under `stepModule` — next registers, next memory contents and
    read latches, next child-submodule states, and outputs — for any fuel, child lookup, state and
    inputs. Submodules and `syncBRAM`/`combLUT` memories are allowed. -/
theorem stepModule_dce_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) (hTS : TopSorted m.wires) :
    LambdaHDL.stepModule fuel lookupMod (dceModule m) st inEnv =
      LambdaHDL.stepModule fuel lookupMod m st inEnv := by
  have hEq : dceModule m =
      { m with wires := dceWires (moduleLiveRoots m) m.wires, outputs := m.outputs } := rfl
  rw [hEq]
  let roots := moduleLiveRoots m
  -- Every signal read by memories, submodule inputs, rules and outputs is a live root.
  have hMemR : ∀ mem ∈ m.mems, ∀ p ∈ memRefs mem, p.1 ∈ roots := by
    intro mem hmem p hp
    show p.1 ∈ moduleLiveRoots m
    unfold moduleLiveRoots; rw [List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨mem, hmem, List.mem_map.mpr ⟨p, hp, rfl⟩⟩))))))
  have hSubR : ∀ sub ∈ m.submods, ∀ iw ∈ sub.inWires, ∀ p ∈ iw.expr.freeRefs, p.1 ∈ roots := by
    intro sub hsub iw hiw p hp
    show p.1 ∈ moduleLiveRoots m
    unfold moduleLiveRoots; rw [List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨sub, hsub, List.mem_flatMap.mpr ⟨iw, hiw, List.mem_map.mpr ⟨p, hp, rfl⟩⟩⟩)))))
  have hRuleR : ∀ r ∈ m.rules, ∀ p ∈ ruleRefs r, p.1 ∈ roots := by
    intro r hr p hp
    show p.1 ∈ moduleLiveRoots m
    unfold moduleLiveRoots; rw [List.mem_eraseDups]
    apply List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩)))))))
    rcases List.mem_append.mp hp with hg | hu
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hg, rfl⟩)
    · obtain ⟨u, hu, hpu⟩ := List.mem_flatMap.mp hu
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨p, hpu, rfl⟩⟩)
  have hOutR : ∀ o ∈ m.outputs, ∀ p ∈ o.expr.freeRefs, p.1 ∈ roots := by
    intro o ho p hp
    show p.1 ∈ moduleLiveRoots m
    unfold moduleLiveRoots; rw [List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨o, ho, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)))))))

  -- Q: signals not written by any wire (preserved across settling rounds);
  -- S: live roots (everything read outside the wire list).
  apply stepModule_congr (fun t nm => ∀ w ∈ m.wires, ¬(w.name = nm ∧ w.ty = t))
    (fun _ nm => nm ∈ roots) fuel lookupMod m _ _ st inEnv
    ⟨hMemR, hSubR, hRuleR⟩
  · intro e1 e2 hAg
    have hFull := evalWires_lookup_idem_helper m.wires hTS e1 e2 hAg
    refine ⟨fun t nm hq => ?_, fun t nm hs => ?_⟩
    · rw [evalWires_lookup_outside e1 _ t nm
          (fun w hw => hq w ((dceWires_sublist roots m.wires).subset hw)),
        evalWires_lookup_outside e2 m.wires t nm hq]
      exact hAg t nm hq
    · exact (dceWires_sound e1 roots m.wires t nm hs).trans (hFull t nm)
  · intro e1 e2 hAg
    have hFull := evalWires_lookup_idem_helper m.wires hTS e1 e2 hAg
    have hS : Agree (fun _ nm => nm ∈ roots) (evalWires e1 (dceWires roots m.wires))
        (evalWires e2 m.wires) :=
      fun t nm hs => (dceWires_sound e1 roots m.wires t nm hs).trans (hFull t nm)
    exact outFold_congr hS m.outputs hOutR

/-- Apply verified output-sharing DAG CSE to an `HModule`, appending all hoisted `_cse_*`
    wires after `m.wires` while keeping all user wires, registers, and rules intact. -/
def cseOutputsModule (m : HModule) : HModule :=
  let (os', st) := (LambdaHDL.DAG.cseOutList m.outputs).run {}
  { m with wires := m.wires ++ st.wires, outputs := os' }

private theorem evalWires_cse_outside (ws : List WireDecl)
    (hCse : ∀ w ∈ ws, LambdaHDL.DAG.hasCsePrefix w.name)
    (t : HType) (nm : String) (hFresh : ¬LambdaHDL.DAG.hasCsePrefix nm) :
    ∀ env : HEnv, (evalWires env ws).lookup t nm = env.lookup t nm := by
  induction ws with
  | nil => intro _; rfl
  | cons w rest ih =>
    intro env
    change (evalWires (env.setVal (t := w.ty) w.name (w.expr.eval env)) rest).lookup t nm = env.lookup t nm
    rw [ih (fun x hx => hCse x (List.mem_cons_of_mem w hx))]
    have hne : nm ≠ w.name := fun heq => hFresh (heq ▸ hCse w List.mem_cons_self)
    exact lookup_setVal_ne' env w.name nm _ hne

/-- **Whole-Module Output DAG CSE Preservation (`stepModule_cseOutputs_eq`)**:
    For any topologically-sorted flat module (`m.mems = []`, `m.submods = []`) whose signals
    avoid the internal `_cse_` prefix, hoisting shared subexpressions across ALL outputs via
    `cseOutputsModule m` produces the **EXACT SAME `(nextState, outEnv)`** under `stepModule`! -/
theorem stepModule_cseOutputs_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv)
    (hNoMems : m.mems = []) (hNoSubs : m.submods = []) (hTS : TopSorted m.wires)
    (hWiresFresh : ∀ w ∈ m.wires, ∀ p ∈ w.expr.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1)
    (hRulesFresh : ∀ r ∈ m.rules,
      (∀ p ∈ r.guard.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1) ∧
      (∀ u ∈ r.updates, ∀ p ∈ u.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1))
    (hOutsFresh : ∀ o ∈ m.outputs, ∀ p ∈ o.expr.opt.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1) :
    LambdaHDL.stepModule fuel lookupMod (cseOutputsModule m) st inEnv =
      LambdaHDL.stepModule fuel lookupMod m st inEnv := by
  unfold LambdaHDL.stepModule cseOutputsModule
  simp only [LambdaHDL.combPortCount, hNoMems, hNoSubs, List.map_nil, List.sum_nil, Nat.add_zero,
    Nat.repeat, List.foldl_nil, List.find?_nil]
  let env0 := m.inputs.foldl (fun (env : HEnv) p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  let baseE := evalWires env0 m.wires
  have hGood0 : LambdaHDL.DAG.stateGood baseE ({} : LambdaHDL.DAG.CSEState) :=
    ⟨(by intro _ h; cases h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
  have hCse := LambdaHDL.DAG.cseOutList_sound m.outputs baseE {} hGood0 hOutsFresh
  cases hRun : (LambdaHDL.DAG.cseOutList m.outputs).run {} with
  | mk os' cseSt =>
    rw [hRun] at hCse
    dsimp only at hCse ⊢
    rcases hCse with ⟨hG1, _, hOutFold⟩
    have hPass1 : evalWires env0 (m.wires ++ cseSt.wires) = evalWires baseE cseSt.wires :=
      LambdaHDL.DAG.evalWires_append env0 m.wires cseSt.wires
    have hNonCsePass1 : ∀ t nm, ¬LambdaHDL.DAG.hasCsePrefix nm →
        (evalWires baseE cseSt.wires).lookup t nm = baseE.lookup t nm :=
      fun t nm hfr => evalWires_cse_outside cseSt.wires hG1.1 t nm hfr baseE
    have hWiresAgree : ∀ (ws : List WireDecl) (e1 e2 : HEnv),
        (∀ w ∈ ws, ∀ p ∈ w.expr.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1) →
        (∀ t nm, ¬LambdaHDL.DAG.hasCsePrefix nm → e1.lookup t nm = e2.lookup t nm) →
        ∀ t nm, ¬LambdaHDL.DAG.hasCsePrefix nm →
          (evalWires e1 ws).lookup t nm = (evalWires e2 ws).lookup t nm := by
      intro ws
      induction ws with
      | nil => intro e1 e2 _ hAgr t nm hfr; exact hAgr t nm hfr
      | cons w rest ih =>
        intro e1 e2 hWf hAgr t nm hfr
        change (evalWires (e1.setVal (t := w.ty) w.name (w.expr.eval e1)) rest).lookup t nm =
          (evalWires (e2.setVal (t := w.ty) w.name (w.expr.eval e2)) rest).lookup t nm
        have hWeq : w.expr.eval e1 = w.expr.eval e2 := by
          apply eval_eq_of_envAgreeOn w.expr (w.expr.freeRefs.map (·.1)) e1 e2
          · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
          · intro ty rnm hrnm
            rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty'⟩, hmem, rfl⟩
            exact hAgr ty rnm' (hWf w List.mem_cons_self (rnm', ty') hmem)
        rw [hWeq]
        exact ih _ _ (fun x hx => hWf x (List.mem_cons_of_mem w hx))
          (fun t' nm' hfr' => lookup_setVal_eq_of_eq e1 e2 w.name nm' _ (hAgr t' nm' hfr')) t nm hfr
    have hPass2WiresEq : ∀ t nm, ¬LambdaHDL.DAG.hasCsePrefix nm →
        (evalWires (evalWires baseE cseSt.wires) m.wires).lookup t nm = baseE.lookup t nm := by
      intro t nm hfr
      rw [hWiresAgree m.wires (evalWires baseE cseSt.wires) baseE hWiresFresh hNonCsePass1 t nm hfr]
      exact evalWires_idempotent env0 m.wires hTS t nm
    let e1 := evalWires (evalWires baseE cseSt.wires) m.wires
    have hReadAgreeNonCse : ∀ t nm, ¬LambdaHDL.DAG.hasCsePrefix nm →
        (evalWires (evalWires env0 (m.wires ++ cseSt.wires)) (m.wires ++ cseSt.wires)).lookup t nm =
        (evalWires (evalWires env0 m.wires) m.wires).lookup t nm := by
      intro t nm hfr
      rw [hPass1, LambdaHDL.DAG.evalWires_append,
          evalWires_cse_outside cseSt.wires hG1.1 t nm hfr,
          hPass2WiresEq t nm hfr,
          evalWires_idempotent env0 m.wires hTS t nm]
    have hGoodE1 : LambdaHDL.DAG.stateGood e1 ({} : LambdaHDL.DAG.CSEState) :=
      ⟨(by intro _ h; cases h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
    have hCseE1 := LambdaHDL.DAG.cseOutList_sound m.outputs e1 {} hGoodE1 hOutsFresh
    rw [hRun] at hCseE1
    dsimp only at hCseE1
    have hOutFoldE1 := hCseE1.2.2 HEnv.empty
    have hOutE1ToBase : ∀ (os : List OutAssign) (acc : HEnv),
        (∀ o ∈ os, ∀ p ∈ o.expr.opt.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1) →
        os.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name (o.expr.eval e1)) acc =
        os.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name (o.expr.eval (evalWires baseE m.wires))) acc := by
      intro os
      induction os with
      | nil => intro _ _; rfl
      | cons o rest ih =>
        intro acc hos
        simp only [List.foldl_cons]
        have hEqO : o.expr.eval e1 = o.expr.eval (evalWires baseE m.wires) := by
          rw [← LambdaHDL.Proofs.eval_opt e1 o.expr, ← LambdaHDL.Proofs.eval_opt (evalWires baseE m.wires) o.expr]
          apply eval_eq_of_envAgreeOn o.expr.opt (o.expr.opt.freeRefs.map (·.1)) e1 (evalWires baseE m.wires)
          · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
          · intro ty rnm hrnm
            rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty'⟩, hmem, rfl⟩
            have hfr := hos o List.mem_cons_self (rnm', ty') hmem
            rw [hPass2WiresEq ty rnm' hfr, evalWires_idempotent env0 m.wires hTS ty rnm']
        rw [hEqO]
        exact ih _ (fun x hx => hos x (List.mem_cons_of_mem o hx))
    have hOutEq :
        os'.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name
          (o.expr.eval (evalWires (evalWires env0 (m.wires ++ cseSt.wires)) (m.wires ++ cseSt.wires)))) HEnv.empty =
        m.outputs.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name
          (o.expr.eval (evalWires (evalWires env0 m.wires) m.wires))) HEnv.empty := by
      have hRw : evalWires (evalWires env0 (m.wires ++ cseSt.wires)) (m.wires ++ cseSt.wires) =
          evalWires e1 cseSt.wires := by
        rw [hPass1, LambdaHDL.DAG.evalWires_append]
      rw [hRw, hOutFoldE1]
      exact hOutE1ToBase m.outputs HEnv.empty hOutsFresh
    let rCse := evalWires (evalWires env0 (m.wires ++ cseSt.wires)) (m.wires ++ cseSt.wires)
    let rOrig := evalWires (evalWires env0 m.wires) m.wires
    have hRuleEq : ∀ (rs : List HRule) (s : HEnv),
        (∀ r ∈ rs,
          (∀ p ∈ r.guard.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1) ∧
          (∀ u ∈ r.updates, ∀ p ∈ u.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1)) →
        rs.foldl (LambdaHDL.stepRule rCse) s = rs.foldl (LambdaHDL.stepRule rOrig) s := by
      intro rs
      induction rs with
      | nil => intro _ _; rfl
      | cons r rest ih =>
        intro s hrs
        simp only [List.foldl_cons]
        have ⟨hG, hU⟩ := hrs r List.mem_cons_self
        have hStep : LambdaHDL.stepRule rCse s r = LambdaHDL.stepRule rOrig s r := by
          unfold LambdaHDL.stepRule
          have hGuardEq : r.guard.eval rCse = r.guard.eval rOrig := by
            apply eval_eq_of_envAgreeOn r.guard (r.guard.freeRefs.map (·.1)) rCse rOrig
            · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            · intro ty rnm hrnm
              rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty'⟩, hmem, rfl⟩
              exact hReadAgreeNonCse ty rnm' (hG (rnm', ty') hmem)
          rw [hGuardEq]
          split
          · have hUpds : ∀ (us : List RegUpdate) (s0 : HEnv),
                (∀ u ∈ us, ∀ p ∈ u.freeRefs, ¬LambdaHDL.DAG.hasCsePrefix p.1) →
                us.foldl (fun s u => u.apply rCse s) s0 = us.foldl (fun s u => u.apply rOrig s) s0 := by
              intro us
              induction us with
              | nil => intro _ _; rfl
              | cons u us ihu =>
                intro s0 hus; simp only [List.foldl_cons]
                have hUpd : u.apply rCse s0 = u.apply rOrig s0 := by
                  have hu0 := hus u List.mem_cons_self
                  cases u with
                  | setReg nm ty val =>
                    simp only [RegUpdate.apply, RegUpdate.freeRefs] at hu0 ⊢
                    have hValEq : val.eval rCse = val.eval rOrig := by
                      apply eval_eq_of_envAgreeOn val (val.freeRefs.map (·.1)) rCse rOrig
                      · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
                      · intro ty' rnm hrnm
                        rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty''⟩, hmem, rfl⟩
                        exact hReadAgreeNonCse ty' rnm' (hu0 (rnm', ty'') hmem)
                    rw [hValEq]
                  | setVecElem nm n iw hn el ix val =>
                    simp only [RegUpdate.apply, RegUpdate.freeRefs] at hu0 ⊢
                    have hIxEq : ix.eval rCse = ix.eval rOrig := by
                      apply eval_eq_of_envAgreeOn ix (ix.freeRefs.map (·.1)) rCse rOrig
                      · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
                      · intro ty' rnm hrnm
                        rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty''⟩, hmem, rfl⟩
                        exact hReadAgreeNonCse ty' rnm' (hu0 (rnm', ty'') (List.mem_append_left _ hmem))
                    have hValEq : val.eval rCse = val.eval rOrig := by
                      apply eval_eq_of_envAgreeOn val (val.freeRefs.map (·.1)) rCse rOrig
                      · intro p hp; exact List.mem_map.mpr ⟨p, hp, rfl⟩
                      · intro ty' rnm hrnm
                        rcases List.mem_map.mp hrnm with ⟨⟨rnm', ty''⟩, hmem, rfl⟩
                        exact hReadAgreeNonCse ty' rnm' (hu0 (rnm', ty'') (List.mem_append_right _ hmem))
                    rw [hIxEq, hValEq]
                rw [hUpd]
                exact ihu _ (fun x hx => hus x (List.mem_cons_of_mem u hx))
            exact hUpds r.updates s hU
          · rfl
        rw [hStep]
        exact ih _ (fun x hx => hrs x (List.mem_cons_of_mem r hx))
    cases fuel <;>
      · dsimp only
        apply Prod.ext
        · dsimp only
          have hR := hRuleEq m.rules st.regs hRulesFresh
          congr 1
        · exact hOutEq

end LambdaHDL.DCE
