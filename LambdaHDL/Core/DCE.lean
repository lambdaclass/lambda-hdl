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

/-- **Whole-Module Dead-Code Elimination Preservation (`stepModule_dce_eq`)**:
    For any topologically-sorted flat module (`m.mems = []`, `m.submods = []`),
    applying `dceModule m` produces the **EXACT SAME `(nextState, outEnv)`** under `stepModule`! -/
theorem stepModule_dce_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv)
    (hNoMems : m.mems = []) (hNoSubs : m.submods = []) (hTS : TopSorted m.wires) :
    LambdaHDL.stepModule fuel lookupMod (dceModule m) st inEnv =
      LambdaHDL.stepModule fuel lookupMod m st inEnv := by
  unfold LambdaHDL.stepModule dceModule
  simp only [hNoMems, hNoSubs, List.foldl_nil, List.find?_nil]
  let env0 := m.inputs.foldl (fun env p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  have hTSdce : TopSorted (dceWires (moduleLiveRoots m) m.wires) :=
    topSorted_of_sublist (dceWires_sublist (moduleLiveRoots m) m.wires) hTS
  have hAgree : EnvAgreeOn (moduleLiveRoots m)
      (evalWires (evalWires env0 (dceWires (moduleLiveRoots m) m.wires)) (dceWires (moduleLiveRoots m) m.wires))
      (evalWires (evalWires env0 m.wires) m.wires) := by
    intro ty nm hnm
    rw [evalWires_idempotent env0 _ hTSdce ty nm, evalWires_idempotent env0 _ hTS ty nm]
    exact dceWires_sound env0 (moduleLiveRoots m) m.wires ty nm hnm
  let rDce := evalWires (evalWires env0 (dceWires (moduleLiveRoots m) m.wires)) (dceWires (moduleLiveRoots m) m.wires)
  let rOrig := evalWires (evalWires env0 m.wires) m.wires
  have hOutEq : ∀ (os : List OutAssign),
      (∀ o ∈ os, ∀ p ∈ o.expr.freeRefs, p.1 ∈ moduleLiveRoots m) →
      os.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rDce)) HEnv.empty =
      os.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rOrig)) HEnv.empty := by
    intro os hos
    suffices ∀ (acc : HEnv),
      os.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rDce)) acc =
      os.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rOrig)) acc from this HEnv.empty
    induction os with
    | nil => intro _; rfl
    | cons o rest ih =>
      intro acc; simp only [List.foldl_cons]
      rw [eval_eq_of_envAgreeOn o.expr (moduleLiveRoots m) rDce rOrig (hos o List.mem_cons_self) hAgree]
      exact ih (fun x hx => hos x (List.mem_cons_of_mem o hx)) _
  have hRuleEq : ∀ (rs : List HRule),
      (∀ r ∈ rs, (∀ p ∈ r.guard.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
                 (∀ u ∈ r.updates, ∀ p ∈ u.freeRefs, p.1 ∈ moduleLiveRoots m)) →
      rs.foldl (LambdaHDL.stepRule rDce) st.regs =
      rs.foldl (LambdaHDL.stepRule rOrig) st.regs := by
    intro rs hrs
    suffices ∀ (s : HEnv),
      rs.foldl (LambdaHDL.stepRule rDce) s =
      rs.foldl (LambdaHDL.stepRule rOrig) s from this st.regs
    induction rs with
    | nil => intro _; rfl
    | cons r rest ih =>
      intro s; simp only [List.foldl_cons]
      have ⟨hG, hU⟩ := hrs r List.mem_cons_self
      have hStep : LambdaHDL.stepRule rDce s r = LambdaHDL.stepRule rOrig s r := by
        unfold LambdaHDL.stepRule
        rw [eval_eq_of_envAgreeOn r.guard (moduleLiveRoots m) rDce rOrig hG hAgree]
        split
        · have hUpds : ∀ (us : List RegUpdate) (s0 : HEnv),
              (∀ u ∈ us, ∀ p ∈ u.freeRefs, p.1 ∈ moduleLiveRoots m) →
              us.foldl (fun s u => u.apply rDce s) s0 = us.foldl (fun s u => u.apply rOrig s) s0 := by
            intro us
            induction us with
            | nil => intro _ _; rfl
            | cons u us ihu =>
              intro s0 hus; simp only [List.foldl_cons]
              have hUpd : u.apply rDce s0 = u.apply rOrig s0 := by
                have hu0 := hus u List.mem_cons_self
                cases u with
                | setReg nm ty val =>
                  simp only [RegUpdate.apply, RegUpdate.freeRefs] at hu0 ⊢
                  rw [eval_eq_of_envAgreeOn val (moduleLiveRoots m) rDce rOrig hu0 hAgree]
                | setVecElem nm n iw hn el ix val =>
                  simp only [RegUpdate.apply, RegUpdate.freeRefs] at hu0 ⊢
                  have hix : ∀ p ∈ ix.freeRefs, p.1 ∈ moduleLiveRoots m :=
                    fun p hp => hu0 p (List.mem_append_left _ hp)
                  have hvl : ∀ p ∈ val.freeRefs, p.1 ∈ moduleLiveRoots m :=
                    fun p hp => hu0 p (List.mem_append_right _ hp)
                  rw [eval_eq_of_envAgreeOn ix (moduleLiveRoots m) rDce rOrig hix hAgree,
                      eval_eq_of_envAgreeOn val (moduleLiveRoots m) rDce rOrig hvl hAgree]
              rw [hUpd]
              exact ihu _ (fun x hx => hus x (List.mem_cons_of_mem u hx))
          exact hUpds r.updates s hU
        · rfl
      rw [hStep]
      exact ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) _
  have hOutSub : ∀ o ∈ m.outputs, ∀ p ∈ o.expr.freeRefs, p.1 ∈ moduleLiveRoots m := by
    intro o ho p hp
    unfold moduleLiveRoots; rw [List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨o, ho, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)))))))
  have hRuleSub : ∀ r ∈ m.rules,
      (∀ p ∈ r.guard.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ u ∈ r.updates, ∀ p ∈ u.freeRefs, p.1 ∈ moduleLiveRoots m) := by
    intro r hr
    constructor
    · intro p hp
      unfold moduleLiveRoots; rw [List.mem_eraseDups]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)))))))
    · intro u hu p hp
      unfold moduleLiveRoots; rw [List.mem_eraseDups]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_right _
              (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)⟩)))))))
  cases fuel <;> dsimp only
  · change (ModState.mk (m.rules.foldl (LambdaHDL.stepRule rDce) st.regs) st.mems st.children,
            m.outputs.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rDce)) HEnv.empty) =
           (ModState.mk (m.rules.foldl (LambdaHDL.stepRule rOrig) st.regs) st.mems st.children,
            m.outputs.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rOrig)) HEnv.empty)
    rw [hOutEq m.outputs hOutSub, hRuleEq m.rules hRuleSub]
  · change (ModState.mk (m.rules.foldl (LambdaHDL.stepRule rDce) st.regs) st.mems [],
            m.outputs.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rDce)) HEnv.empty) =
           (ModState.mk (m.rules.foldl (LambdaHDL.stepRule rOrig) st.regs) st.mems [],
            m.outputs.foldl (fun (env : HEnv) o => env.setVal (t := o.ty) o.name (o.expr.eval rOrig)) HEnv.empty)
    rw [hOutEq m.outputs hOutSub, hRuleEq m.rules hRuleSub]

end LambdaHDL.DCE
