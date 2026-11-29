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

private def loadCombMems (st : ModState) (targetE : HEnv) (mems : List MemDecl) : HEnv :=
  mems.foldl (fun (env : HEnv) (mem : MemDecl) =>
    match mem.kind with
    | .combLUT =>
      let cur := st.mems mem.name
      let depth := 2 ^ mem.addrWidth
      let ra := (mem.rAddr.eval env).toNat % depth
      let e1 := env.setBV (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth (cur.data ra))
      mem.extraReads.foldl (fun (e : HEnv) (rp : MemReadPort mem.addrWidth) =>
        let rpa := (rp.rAddr.eval env).toNat % depth
        e.setBV s!"{mem.name}_{rp.suffix}_rdata" (BitVec.ofNat mem.dataWidth (cur.data rpa))) e1
    | .syncBRAM => env) targetE

private def applyBVWrites (env : HEnv) (ws : List (Sigma fun (w : Nat) => String × BitVec w)) : HEnv :=
  ws.foldl (fun e ⟨_, nm, v⟩ => e.setBV nm v) env

private theorem applyBVWrites_lookup_eq (ws : List (Sigma fun (w : Nat) => String × BitVec w))
    (t : HType) (nm : String) :
    ∀ e1 e2, e1.lookup t nm = e2.lookup t nm →
      (applyBVWrites e1 ws).lookup t nm = (applyBVWrites e2 ws).lookup t nm := by
  induction ws with
  | nil => intro e1 e2 h; exact h
  | cons p rest ih =>
    intro e1 e2 h; rcases p with ⟨w, k, v⟩
    simp only [applyBVWrites, List.foldl_cons]
    exact ih _ _ (lookup_setVal_eq_of_eq e1 e2 (t1 := .bv w) k nm v h)

private theorem loadCombMems_same_writes (st : ModState) (S : List String)
    (mems : List MemDecl)
    (hMemS : ∀ mem ∈ mems, (∀ p ∈ mem.rAddr.freeRefs, p.1 ∈ S) ∧
                           (∀ rp ∈ mem.extraReads, ∀ p ∈ rp.rAddr.freeRefs, p.1 ∈ S)) :
    ∀ e1 e2, EnvAgreeOn S e1 e2 →
      ∃ ws : List (Sigma fun (w : Nat) => String × BitVec w),
        loadCombMems st e1 mems = applyBVWrites e1 ws ∧
        loadCombMems st e2 mems = applyBVWrites e2 ws := by
  induction mems with
  | nil =>
    intro e1 e2 _
    exact ⟨[], rfl, rfl⟩
  | cons mem rest ih =>
    intro e1 e2 hAgr
    simp only [loadCombMems, List.foldl_cons]
    have ⟨hRa, hEx⟩ := hMemS mem List.mem_cons_self
    cases mem.kind with
    | syncBRAM =>
      exact ih (fun x hx => hMemS x (List.mem_cons_of_mem mem hx)) e1 e2 hAgr
    | combLUT =>
      dsimp only
      rw [eval_eq_of_envAgreeOn mem.rAddr S e1 e2 hRa hAgr]
      let v0 : BitVec mem.dataWidth :=
        BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((mem.rAddr.eval e2).toNat % 2 ^ mem.addrWidth))
      let w0 : Sigma (fun (w : Nat) => String × BitVec w) := ⟨mem.dataWidth, mem.name ++ "_rdata", v0⟩
      let extraW : List (Sigma fun (w : Nat) => String × BitVec w) :=
        mem.extraReads.map fun rp =>
          ⟨mem.dataWidth, s!"{mem.name}_{rp.suffix}_rdata",
            BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e2).toNat % 2 ^ mem.addrWidth))⟩
      have hStep : ∀ (rps : List (MemReadPort mem.addrWidth)) (a1 a2 : HEnv),
          (∀ rp ∈ rps, ∀ p ∈ rp.rAddr.freeRefs, p.1 ∈ S) →
          (rps.foldl (fun (e : HEnv) (rp : MemReadPort mem.addrWidth) =>
            e.setBV s!"{mem.name}_{rp.suffix}_rdata"
              (BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e1).toNat % 2 ^ mem.addrWidth)))) a1) =
          applyBVWrites a1 (rps.map fun rp =>
            ⟨mem.dataWidth, s!"{mem.name}_{rp.suffix}_rdata",
              BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e2).toNat % 2 ^ mem.addrWidth))⟩) ∧
          (rps.foldl (fun (e : HEnv) (rp : MemReadPort mem.addrWidth) =>
            e.setBV s!"{mem.name}_{rp.suffix}_rdata"
              (BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e2).toNat % 2 ^ mem.addrWidth)))) a2) =
          applyBVWrites a2 (rps.map fun rp =>
            ⟨mem.dataWidth, s!"{mem.name}_{rp.suffix}_rdata",
              BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e2).toNat % 2 ^ mem.addrWidth))⟩) := by
        intro rps
        induction rps with
        | nil => intro a1 a2 _; exact ⟨rfl, rfl⟩
        | cons rp rps' ihrp =>
          intro a1 a2 hrps
          simp only [List.foldl_cons, List.map_cons, applyBVWrites]
          rw [eval_eq_of_envAgreeOn rp.rAddr S e1 e2 (hrps rp List.mem_cons_self) hAgr]
          exact ihrp _ _ (fun x hx => hrps x (List.mem_cons_of_mem rp hx))
      have ⟨hL, hR⟩ := hStep mem.extraReads (e1.setBV (mem.name ++ "_rdata") v0) (e2.setBV (mem.name ++ "_rdata") v0) hEx
      have hAgrNext : EnvAgreeOn S (applyBVWrites e1 (w0 :: extraW)) (applyBVWrites e2 (w0 :: extraW)) := by
        intro ty nm hnm
        exact applyBVWrites_lookup_eq (w0 :: extraW) ty nm e1 e2 (hAgr ty nm hnm)
      obtain ⟨wsRest, hw1, hw2⟩ := ih (fun x hx => hMemS x (List.mem_cons_of_mem mem hx)) _ _ hAgrNext
      refine ⟨(w0 :: extraW) ++ wsRest, ?_, ?_⟩
      · rw [hL]; change loadCombMems st (applyBVWrites e1 (w0 :: extraW)) rest = _
        rw [hw1]; unfold applyBVWrites; rw [List.foldl_append]
      · rw [hR]; change loadCombMems st (applyBVWrites e2 (w0 :: extraW)) rest = _
        rw [hw2]; unfold applyBVWrites; rw [List.foldl_append]

/-- **Whole-Module Dead-Code Elimination Preservation (`stepModule_dce_eq`)**:
    For ANY topologically-sorted module with arbitrary `syncBRAM` / `combLUT` / `2R1W` / `wStrb` / `ROM`
    memories (`m.submods = []`, `TopSorted m.wires`), applying `dceModule m` produces the
    **EXACT SAME `(nextState, outEnv)`** — including all next registers AND all next memory arrays/latches! -/
theorem stepModule_dce_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv)
    (hNoSubs : m.submods = []) (hTS : TopSorted m.wires) :
    LambdaHDL.stepModule fuel lookupMod (dceModule m) st inEnv =
      LambdaHDL.stepModule fuel lookupMod m st inEnv := by
  have hP : LambdaHDL.combPortCount (dceModule m) = LambdaHDL.combPortCount m := rfl
  unfold LambdaHDL.stepModule
  rw [hP]
  unfold dceModule
  simp only [hNoSubs, List.foldl_nil]
  let env0 := m.inputs.foldl (fun (env : HEnv) p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  let env1 := m.mems.foldl (fun (env : HEnv) (mem : MemDecl) =>
    match mem.kind with
    | .syncBRAM =>
      let cur := st.mems mem.name
      let e1 := env.setBV (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth cur.syncLatch)
      mem.extraReads.foldl (fun (e : HEnv) (rp : MemReadPort mem.addrWidth) =>
        e.setBV s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch cur rp.suffix))) e1
    | .combLUT => env) env0
  let dceW := dceWires (moduleLiveRoots m) m.wires
  have hTSdce : TopSorted dceW := topSorted_of_sublist (dceWires_sublist (moduleLiveRoots m) m.wires) hTS
  have hMemAllSub : ∀ mem ∈ m.mems,
      (∀ p ∈ mem.rAddr.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ p ∈ mem.rEn.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ p ∈ mem.wEn.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ p ∈ mem.wAddr.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ p ∈ mem.wData.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ rp ∈ mem.extraReads, (∀ p ∈ rp.rAddr.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
                              (∀ p ∈ rp.rEn.freeRefs, p.1 ∈ moduleLiveRoots m)) ∧
      (∀ s, mem.wStrb = some s → ∀ p ∈ s.freeRefs, p.1 ∈ moduleLiveRoots m) := by
    intro mem hmem
    have hInMem : ∀ p, p ∈ (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
        mem.wAddr.freeRefs ++ mem.wData.freeRefs ++
        (mem.extraReads.flatMap fun rp => rp.rAddr.freeRefs ++ rp.rEn.freeRefs) ++
        (match mem.wStrb with | some s => s.freeRefs | none => [])) →
        p.1 ∈ moduleLiveRoots m := by
      intro p hp
      unfold moduleLiveRoots; rw [List.mem_eraseDups]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨mem, hmem, List.mem_map.mpr ⟨p, hp, rfl⟩⟩))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))))))
    · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))))))
    · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hp)))))
    · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hp))))
    · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
    · intro rp hrp
      constructor
      · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rp, hrp, List.mem_append_left _ hp⟩)))
      · intro p hp; exact hInMem p (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rp, hrp, List.mem_append_right _ hp⟩)))
    · intro s hs p hp
      have hp' : p ∈ (match mem.wStrb with | some s => s.freeRefs | none => []) := by rw [hs]; exact hp
      exact hInMem p (List.mem_append_right _ hp')
  have hMemCombSub : ∀ mem ∈ m.mems,
      (∀ p ∈ mem.rAddr.freeRefs, p.1 ∈ moduleLiveRoots m) ∧
      (∀ rp ∈ mem.extraReads, ∀ p ∈ rp.rAddr.freeRefs, p.1 ∈ moduleLiveRoots m) :=
    fun mem hmem => ⟨(hMemAllSub mem hmem).1, fun rp hrp => ((hMemAllSub mem hmem).2.2.2.2.2.1 rp hrp).1⟩
  -- Settling rounds: the DCE'd and original modules agree on every signal outside the wire names
  let roundD : HEnv → HEnv := fun e => loadCombMems st (evalWires e dceW) m.mems
  let roundO : HEnv → HEnv := fun e => loadCombMems st (evalWires e m.wires) m.mems
  have hRoundOff : ∀ e1 e2 : HEnv,
      (∀ t nm, (∀ w ∈ m.wires, ¬(w.name = nm ∧ w.ty = t)) → e1.lookup t nm = e2.lookup t nm) →
      (∀ t nm, (∀ w ∈ m.wires, ¬(w.name = nm ∧ w.ty = t)) → (roundD e1).lookup t nm = (roundO e2).lookup t nm) := by
    intro e1 e2 hOff
    have hEq := evalWires_lookup_idem_helper m.wires hTS e1 e2 hOff
    have hA : EnvAgreeOn (moduleLiveRoots m) (evalWires e1 dceW) (evalWires e2 m.wires) :=
      fun ty nm hnm => (dceWires_sound e1 (moduleLiveRoots m) m.wires ty nm hnm).trans (hEq ty nm)
    obtain ⟨ws, h1, h2⟩ := loadCombMems_same_writes st (moduleLiveRoots m) m.mems hMemCombSub _ _ hA
    intro t nm hOut
    show (loadCombMems st (evalWires e1 dceW) m.mems).lookup t nm =
      (loadCombMems st (evalWires e2 m.wires) m.mems).lookup t nm
    rw [h1, h2]
    apply applyBVWrites_lookup_eq
    rw [evalWires_lookup_outside e1 dceW t nm
          (fun w hw => hOut w ((dceWires_sublist (moduleLiveRoots m) m.wires).subset hw)),
        evalWires_lookup_outside e2 m.wires t nm hOut]
    exact hOff t nm hOut
  have hIter : ∀ n : Nat,
      (∀ t nm, (∀ w ∈ m.wires, ¬(w.name = nm ∧ w.ty = t)) →
        (Nat.repeat roundD n env1).lookup t nm = (Nat.repeat roundO n env1).lookup t nm) := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => exact hRoundOff _ _ ih
  let env3Dce  := roundD (Nat.repeat roundD (LambdaHDL.combPortCount m) env1)
  let env3Orig := roundO (Nat.repeat roundO (LambdaHDL.combPortCount m) env1)
  have hOff3 := hRoundOff _ _ (hIter (LambdaHDL.combPortCount m))
  have hAgree : EnvAgreeOn (moduleLiveRoots m) (evalWires env3Dce dceW) (evalWires env3Orig m.wires) :=
    fun ty nm hnm => (dceWires_sound env3Dce (moduleLiveRoots m) m.wires ty nm hnm).trans
      (evalWires_lookup_idem_helper m.wires hTS env3Dce env3Orig hOff3 ty nm)
  let rDce := evalWires env3Dce dceW
  let rOrig := evalWires env3Orig m.wires
  have hMemEq :
      (fun (memName : String) => match m.mems.find? (fun (mem : MemDecl) => mem.name == memName) with
        | some mem =>
          let cur := st.mems memName; let depth := 2 ^ mem.addrWidth
          let rAddr := (mem.rAddr.eval rDce).toNat % depth
          let rEn := mem.rEn.eval rDce; let wEn := mem.wEn.eval rDce
          let wAddr := (mem.wAddr.eval rDce).toNat % depth
          let wData := (mem.wData.eval rDce).toNat
          let nextData := if wEn then match mem.wStrb with
            | none => (fun a => if a == wAddr then wData else cur.data a)
            | some strbExpr =>
              let merged := applyByteMask (cur.data wAddr) wData (strbExpr.eval rDce).toNat (max (mem.dataWidth / 8) 1)
              (fun a => if a == wAddr then merged else cur.data a)
            else cur.data
          let nextLatch := if rEn then cur.data rAddr else cur.syncLatch
          let nextExtra := mem.extraReads.map fun (rp : MemReadPort mem.addrWidth) =>
            (rp.suffix, if rp.rEn.eval rDce then cur.data ((rp.rAddr.eval rDce).toNat % depth) else getExtraLatch cur rp.suffix)
          ({ data := nextData, syncLatch := nextLatch, extraLatches := nextExtra } : MemRuntime)
        | none => st.mems memName) =
      (fun (memName : String) => match m.mems.find? (fun (mem : MemDecl) => mem.name == memName) with
        | some mem =>
          let cur := st.mems memName; let depth := 2 ^ mem.addrWidth
          let rAddr := (mem.rAddr.eval rOrig).toNat % depth
          let rEn := mem.rEn.eval rOrig; let wEn := mem.wEn.eval rOrig
          let wAddr := (mem.wAddr.eval rOrig).toNat % depth
          let wData := (mem.wData.eval rOrig).toNat
          let nextData := if wEn then match mem.wStrb with
            | none => (fun a => if a == wAddr then wData else cur.data a)
            | some strbExpr =>
              let merged := applyByteMask (cur.data wAddr) wData (strbExpr.eval rOrig).toNat (max (mem.dataWidth / 8) 1)
              (fun a => if a == wAddr then merged else cur.data a)
            else cur.data
          let nextLatch := if rEn then cur.data rAddr else cur.syncLatch
          let nextExtra := mem.extraReads.map fun (rp : MemReadPort mem.addrWidth) =>
            (rp.suffix, if rp.rEn.eval rOrig then cur.data ((rp.rAddr.eval rOrig).toNat % depth) else getExtraLatch cur rp.suffix)
          ({ data := nextData, syncLatch := nextLatch, extraLatches := nextExtra } : MemRuntime)
        | none => st.mems memName) := by
    funext memName
    cases hFind : m.mems.find? (fun mem => mem.name == memName) with
    | none => rfl
    | some mem =>
      have hMemIn : mem ∈ m.mems := List.mem_of_find?_eq_some hFind
      have ⟨hRa, hRe, hWe, hWa, hWd, hEx, hSt⟩ := hMemAllSub mem hMemIn
      dsimp only
      rw [eval_eq_of_envAgreeOn mem.rAddr (moduleLiveRoots m) rDce rOrig hRa hAgree,
          eval_eq_of_envAgreeOn mem.rEn   (moduleLiveRoots m) rDce rOrig hRe hAgree,
          eval_eq_of_envAgreeOn mem.wEn   (moduleLiveRoots m) rDce rOrig hWe hAgree,
          eval_eq_of_envAgreeOn mem.wAddr (moduleLiveRoots m) rDce rOrig hWa hAgree,
          eval_eq_of_envAgreeOn mem.wData (moduleLiveRoots m) rDce rOrig hWd hAgree]
      have hExEq : mem.extraReads.map (fun rp =>
          (rp.suffix, if rp.rEn.eval rDce then (st.mems memName).data ((rp.rAddr.eval rDce).toNat % 2 ^ mem.addrWidth)
                      else getExtraLatch (st.mems memName) rp.suffix)) =
        mem.extraReads.map (fun rp =>
          (rp.suffix, if rp.rEn.eval rOrig then (st.mems memName).data ((rp.rAddr.eval rOrig).toNat % 2 ^ mem.addrWidth)
                      else getExtraLatch (st.mems memName) rp.suffix)) := by
        apply List.map_congr_left
        intro rp hrp
        have ⟨hRpa, hRpe⟩ := hEx rp hrp
        rw [eval_eq_of_envAgreeOn rp.rAddr (moduleLiveRoots m) rDce rOrig hRpa hAgree,
            eval_eq_of_envAgreeOn rp.rEn   (moduleLiveRoots m) rDce rOrig hRpe hAgree]
      rw [hExEq]
      cases hStrb : mem.wStrb with
      | none => rfl
      | some s =>
        dsimp only
        rw [eval_eq_of_envAgreeOn s (moduleLiveRoots m) rDce rOrig (hSt s hStrb) hAgree]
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
  cases fuel <;>
    · dsimp only
      apply Prod.ext
      · dsimp only
        have hR := hRuleEq m.rules hRuleSub
        have hM := hMemEq
        congr 1
      · exact hOutEq m.outputs hOutSub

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
