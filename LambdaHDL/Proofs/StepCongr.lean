import LambdaHDL.Core.Module
import LambdaHDL.Core.DAG

namespace LambdaHDL.StepCongr

open LambdaHDL LambdaHDL.DAG

def env0Of (m : HModule) (st : ModState) (inEnv : HEnv) : HEnv :=
  m.inputs.foldl (fun env p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs

def syncLoad (mems : List MemDecl) (st : ModState) (env : HEnv) : HEnv :=
  mems.foldl (fun env mem =>
    match mem.kind with
    | .syncBRAM =>
      let rt := st.mems mem.name
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rt.syncLatch)
      mem.extraReads.foldl (fun e rp =>
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch rt rp.suffix))) envA
    | .combLUT => env) env

def combLoad (mems : List MemDecl) (st : ModState) (env : HEnv) : HEnv :=
  mems.foldl (fun env mem =>
      match mem.kind with
      | .combLUT =>
        let depth := 2 ^ mem.addrWidth
        let rAddr := (mem.rAddr.eval env).toNat % depth
        let rVal  := (st.mems mem.name).data rAddr
        let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rVal)
        mem.extraReads.foldl (fun e rp =>
          let ra := (rp.rAddr.eval env).toNat % depth
          let rv := (st.mems mem.name).data ra
          e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata" (BitVec.ofNat mem.dataWidth rv)) envA
      | .syncBRAM => env) env

def subStepFn (fuel' : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (acc : List (String × ModState) × HEnv) (sub : SubModInst) : List (String × ModState) × HEnv :=
  let (accC, env) := acc
  match lookupMod sub.moduleName with
  | some cm =>
    let childIn := sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
      cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval env)) HEnv.empty
    let childSt := st.getChild sub.instName
    let (nextChildSt, childOut) := stepModule fuel' lookupMod cm childSt childIn
    let env' := sub.outPorts.foldl (fun (e : HEnv) (op : PortDecl) =>
      e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (childOut.lookup op.ty op.name)) env
    (accC ++ [(sub.instName, nextChildSt)], env')
  | none => (accC, env)

def subStep (fuel' : Nat) (lookupMod : String → Option HModule) (submods : List SubModInst)
    (st : ModState) (env3 : HEnv) : List (String × ModState) × HEnv :=
  submods.foldl (subStepFn fuel' lookupMod st) ([], env3)

def combRound (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) (st : ModState)
    (envIn : HEnv) : List (String × ModState) × HEnv :=
  let env3 := combLoad m.mems st (evalWires envIn m.wires)
  match fuel with
  | 0 => (st.children, env3)
  | fuel' + 1 => subStep fuel' lookupMod m.submods st env3

def nextMems (mems : List MemDecl) (st : ModState) (readEnv : HEnv) : String → MemRuntime :=
  fun memName =>
    match mems.find? (fun (mem : MemDecl) => mem.name == memName) with
    | some mem =>
      let cur := st.mems memName
      let depth := 2 ^ mem.addrWidth
      let rAddr := (mem.rAddr.eval readEnv).toNat % depth
      let rEn   := mem.rEn.eval readEnv
      let wEn   := mem.wEn.eval readEnv
      let wAddr := (mem.wAddr.eval readEnv).toNat % depth
      let wData := (mem.wData.eval readEnv).toNat
      let nextData :=
        if wEn then
          match mem.wStrb with
          | none =>
            (fun a => if a == wAddr then wData else cur.data a)
          | some strbExpr =>
            let strbVal := (strbExpr.eval readEnv).toNat
            let nBytes := max (mem.dataWidth / 8) 1
            let merged := applyByteMask (cur.data wAddr) wData strbVal nBytes
            (fun a => if a == wAddr then merged else cur.data a)
        else cur.data
      let nextLatch := if rEn then cur.data rAddr else cur.syncLatch
      let nextExtra := mem.extraReads.map fun rp =>
        let ra := (rp.rAddr.eval readEnv).toNat % depth
        let re := rp.rEn.eval readEnv
        (rp.suffix, if re then cur.data ra else getExtraLatch cur rp.suffix)
      { data := nextData, syncLatch := nextLatch, extraLatches := nextExtra }
    | none => st.mems memName

def outFold (os : List OutAssign) (readEnv : HEnv) : HEnv :=
  os.foldl (fun (env : HEnv) (o : OutAssign) =>
    env.setVal (t := o.ty) o.name (o.expr.eval readEnv)) HEnv.empty

theorem stepModule_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) :
    stepModule fuel lookupMod m st inEnv =
      (let env1 := syncLoad m.mems st (env0Of m st inEnv)
       let envS := Nat.repeat (fun e => (combRound fuel lookupMod m st e).2) (combPortCount m) env1
       let r := combRound fuel lookupMod m st envS
       let readEnv := evalWires r.2 m.wires
       (.mk (m.rules.foldl (stepRule readEnv) st.regs) (nextMems m.mems st readEnv) r.1,
        outFold m.outputs readEnv)) := by
  cases fuel <;> rfl

/-! ## Environment agreement -/

/-- `e1` and `e2` agree on every `(type, name)` pair satisfying `P`. -/
def Agree (P : HType → String → Prop) (e1 e2 : HEnv) : Prop :=
  ∀ t nm, P t nm → e1.lookup t nm = e2.lookup t nm

theorem lookup_setVal_ne (env : HEnv) {t1 t2 : HType} (nm1 nm2 : String)
    (v : t1.denote) (hne : nm2 ≠ nm1) :
    (env.setVal (t := t1) nm1 v).lookup t2 nm2 = env.lookup t2 nm2 := by
  cases t1 <;> cases t2 <;>
    simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec, hne]

theorem lookup_setVal_self (env : HEnv) {t : HType} (nm : String) (v : t.denote) :
    (env.setVal (t := t) nm v).lookup t nm = v := by
  cases t <;> simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec]

theorem lookup_setVal_congr (e1 e2 : HEnv) {t1 t2 : HType} (nm1 nm2 : String)
    (v : t1.denote) (hEq : e1.lookup t2 nm2 = e2.lookup t2 nm2) :
    (e1.setVal (t := t1) nm1 v).lookup t2 nm2 = (e2.setVal (t := t1) nm1 v).lookup t2 nm2 := by
  by_cases hnm : nm2 = nm1
  · subst hnm
    cases t1 <;> cases t2 <;>
      simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec] at hEq ⊢ <;>
      repeat (first | rfl | exact hEq | split)
  · rw [lookup_setVal_ne e1 nm1 nm2 v hnm, lookup_setVal_ne e2 nm1 nm2 v hnm]
    exact hEq

theorem Agree.setVal {P : HType → String → Prop} {e1 e2 : HEnv} (h : Agree P e1 e2)
    {t : HType} (nm : String) (v : t.denote) :
    Agree P (e1.setVal (t := t) nm v) (e2.setVal (t := t) nm v) :=
  fun _ _ hp => lookup_setVal_congr e1 e2 nm _ v (h _ _ hp)

theorem Agree.setBV {P : HType → String → Prop} {e1 e2 : HEnv} (h : Agree P e1 e2)
    {w : Nat} (nm : String) (v : BitVec w) :
    Agree P (e1.setBV nm v) (e2.setBV nm v) :=
  Agree.setVal (t := .bv w) h nm v

theorem Agree.mono {P Q : HType → String → Prop} {e1 e2 : HEnv} (h : Agree P e1 e2)
    (hPQ : ∀ t nm, Q t nm → P t nm) : Agree Q e1 e2 :=
  fun t nm hq => h t nm (hPQ t nm hq)

/-- Expressions evaluate equally in environments agreeing on their free references. -/
theorem eval_congr {P : HType → String → Prop} {t : HType} (e : HExpr t) {e1 e2 : HEnv}
    (hRefs : ∀ p ∈ e.freeRefs, P p.2 p.1) (hAg : Agree P e1 e2) :
    e.eval e1 = e.eval e2 := by
  induction e with
  | litBit _ => rfl
  | litBV _ => rfl
  | ref ty nm => exact hAg ty nm (hRefs (nm, ty) (by simp [HExpr.freeRefs]))
  | bNot a ih => simp only [HExpr.eval]; rw [ih hRefs]
  | bvNot a ih | bvSlice a _ _ ih | bvZext a _ ih | bvSext a _ ih | vecGet a _ ih =>
    simp only [HExpr.eval]; rw [ih hRefs]
  | bAnd a b iha ihb | bOr a b iha ihb | bXor a b iha ihb
  | bvAdd a b iha ihb | bvSub a b iha ihb | bvMul a b iha ihb
  | bvAnd a b iha ihb | bvOr a b iha ihb | bvXor a b iha ihb
  | bvShl a b iha ihb | bvShr a b iha ihb | bvAshr a b iha ihb
  | bvEq a b iha ihb | bvUlt a b iha ihb | bvSlt a b iha ihb
  | bvCat a b iha ihb =>
    simp only [HExpr.eval]
    rw [iha (fun p hp => hRefs p (List.mem_append_left _ hp)),
        ihb (fun p hp => hRefs p (List.mem_append_right _ hp))]
  | mux c a b ihc iha ihb =>
    simp only [HExpr.eval]
    rw [ihc (fun p hp => hRefs p (List.mem_append_left _ (List.mem_append_left _ hp))),
        iha (fun p hp => hRefs p (List.mem_append_left _ (List.mem_append_right _ hp))),
        ihb (fun p hp => hRefs p (List.mem_append_right _ hp))]
  | vecLit elems ih =>
    simp only [HExpr.eval]; funext i
    exact ih i (fun p hp => hRefs p (by
      simp only [HExpr.freeRefs, List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, hp⟩))
  | vecIdx hn v ix ihv ihix =>
    have hv := ihv (fun p hp => hRefs p (List.mem_append_left _ hp))
    have hix := ihix (fun p hp => hRefs p (List.mem_append_right _ hp))
    simp only [HExpr.eval, hv, hix]

/-! ## Reference sets of the non-wire parts of a module -/

/-- Every signal read by a memory declaration (all ports, enables, strobes). -/
def memRefs (mem : MemDecl) : List (String × HType) :=
  mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++ mem.wAddr.freeRefs ++
    mem.wData.freeRefs ++ (mem.extraReads.flatMap fun rp => rp.rAddr.freeRefs ++ rp.rEn.freeRefs) ++
    (match mem.wStrb with | some s => s.freeRefs | none => [])

/-- Every signal read by a rule (guard and all update right-hand sides / indices). -/
def ruleRefs (r : HRule) : List (String × HType) :=
  r.guard.freeRefs ++ r.updates.flatMap RegUpdate.freeRefs

/-- All signals read by the memories, submodule input wires and rules of `m` satisfy `S`. -/
def NonWireRefsIn (S : HType → String → Prop) (m : HModule) : Prop :=
  (∀ mem ∈ m.mems, ∀ p ∈ memRefs mem, S p.2 p.1) ∧
  (∀ sub ∈ m.submods, ∀ iw ∈ sub.inWires, ∀ p ∈ iw.expr.freeRefs, S p.2 p.1) ∧
  (∀ r ∈ m.rules, ∀ p ∈ ruleRefs r, S p.2 p.1)

/-! ## Congruence of the pieces of `stepModule` -/

theorem combLoad_congr (R : HType → String → Prop) (st : ModState) (mems : List MemDecl)
    (hMem : ∀ mem ∈ mems, (∀ p ∈ mem.rAddr.freeRefs, R p.2 p.1) ∧
      (∀ rp ∈ mem.extraReads, ∀ p ∈ rp.rAddr.freeRefs, R p.2 p.1)) :
    ∀ e1 e2, Agree R e1 e2 → Agree R (combLoad mems st e1) (combLoad mems st e2) := by
  induction mems with
  | nil => intro e1 e2 h; exact h
  | cons mem rest ih =>
    intro e1 e2 h
    simp only [combLoad, List.foldl_cons]
    have ⟨hRa, hEx⟩ := hMem mem List.mem_cons_self
    apply ih (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
    cases mem.kind with
    | syncBRAM => exact h
    | combLUT =>
      dsimp only
      rw [eval_congr mem.rAddr hRa h]
      have hInner : ∀ (rps : List (MemReadPort mem.addrWidth)) (a1 a2 : HEnv),
          (∀ rp ∈ rps, ∀ p ∈ rp.rAddr.freeRefs, R p.2 p.1) → Agree R a1 a2 →
          Agree R
            (rps.foldl (fun e rp => e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
              (BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e1).toNat % 2 ^ mem.addrWidth)))) a1)
            (rps.foldl (fun e rp => e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
              (BitVec.ofNat mem.dataWidth ((st.mems mem.name).data ((rp.rAddr.eval e2).toNat % 2 ^ mem.addrWidth)))) a2) := by
        intro rps
        induction rps with
        | nil => intro a1 a2 _ ha; exact ha
        | cons rp rps' ihr =>
          intro a1 a2 hrps ha
          simp only [List.foldl_cons]
          rw [eval_congr rp.rAddr (hrps rp List.mem_cons_self) h]
          exact ihr _ _ (fun x hx => hrps x (List.mem_cons_of_mem _ hx)) (ha.setBV _ _)
      exact hInner mem.extraReads _ _ hEx (h.setBV _ _)

theorem subStep_congr (R : HType → String → Prop) (fuel' : Nat) (lookupMod : String → Option HModule)
    (st : ModState) (subs : List SubModInst)
    (hSub : ∀ sub ∈ subs, ∀ iw ∈ sub.inWires, ∀ p ∈ iw.expr.freeRefs, R p.2 p.1) :
    ∀ (c : List (String × ModState)) (e1 e2 : HEnv), Agree R e1 e2 →
    (subs.foldl (subStepFn fuel' lookupMod st) (c, e1)).1 =
      (subs.foldl (subStepFn fuel' lookupMod st) (c, e2)).1 ∧
    Agree R (subs.foldl (subStepFn fuel' lookupMod st) (c, e1)).2
      (subs.foldl (subStepFn fuel' lookupMod st) (c, e2)).2 := by
  induction subs with
  | nil => intro c a1 a2 ha; exact ⟨rfl, ha⟩
  | cons sub rest ih =>
    intro c a1 a2 ha
    simp only [List.foldl_cons]
    have hIw := hSub sub List.mem_cons_self
    have hRest := fun x hx => hSub x (List.mem_cons_of_mem sub hx)
    unfold subStepFn
    cases hl : lookupMod sub.moduleName with
    | none => exact ih hRest c a1 a2 ha
    | some cm =>
      dsimp only
      have hChildIn : ∀ (iws : List SubInputWire) (c0 : HEnv),
          (∀ iw ∈ iws, ∀ p ∈ iw.expr.freeRefs, R p.2 p.1) →
          iws.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
            cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval a1)) c0 =
          iws.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
            cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval a2)) c0 := by
        intro iws
        induction iws with
        | nil => intro _ _; rfl
        | cons iw iws' ihw =>
          intro c0 hiws
          simp only [List.foldl_cons]
          rw [eval_congr iw.expr (hiws iw List.mem_cons_self) ha]
          exact ihw _ (fun x hx => hiws x (List.mem_cons_of_mem _ hx))
      rw [hChildIn _ _ hIw]
      apply ih hRest
      have hOut : ∀ (ops : List PortDecl) (b1 b2 : HEnv) (co : HEnv), Agree R b1 b2 →
          Agree R (ops.foldl (fun (e : HEnv) (op : PortDecl) =>
              e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (co.lookup op.ty op.name)) b1)
            (ops.foldl (fun (e : HEnv) (op : PortDecl) =>
              e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (co.lookup op.ty op.name)) b2) := by
        intro ops
        induction ops with
        | nil => intro _ _ _ hb; exact hb
        | cons op ops' iho =>
          intro b1 b2 co hb
          simp only [List.foldl_cons]
          exact iho _ _ co (hb.setVal _ _)
      exact hOut _ _ _ _ ha

theorem combRound_congr (Q S : HType → String → Prop) (fuel : Nat)
    (lookupMod : String → Option HModule) (m m' : HModule) (st : ModState)
    (hMems : m'.mems = m.mems) (hSubs : m'.submods = m.submods)
    (hNW : NonWireRefsIn S m)
    (hWires : ∀ e1 e2, Agree Q e1 e2 →
      Agree Q (evalWires e1 m'.wires) (evalWires e2 m.wires) ∧
      Agree S (evalWires e1 m'.wires) (evalWires e2 m.wires))
    (e1 e2 : HEnv) (h : Agree Q e1 e2) :
    (combRound fuel lookupMod m' st e1).1 = (combRound fuel lookupMod m st e2).1 ∧
    Agree Q (combRound fuel lookupMod m' st e1).2 (combRound fuel lookupMod m st e2).2 := by
  let R : HType → String → Prop := fun t nm => Q t nm ∨ S t nm
  have ⟨hQ, hS⟩ := hWires e1 e2 h
  have hR : Agree R (evalWires e1 m'.wires) (evalWires e2 m.wires) := by
    intro t nm hr; rcases hr with hq | hs
    · exact hQ t nm hq
    · exact hS t nm hs
  have hMemR : ∀ mem ∈ m.mems, (∀ p ∈ mem.rAddr.freeRefs, R p.2 p.1) ∧
      (∀ rp ∈ mem.extraReads, ∀ p ∈ rp.rAddr.freeRefs, R p.2 p.1) := by
    intro mem hmem
    have hm := hNW.1 mem hmem
    refine ⟨fun p hp => Or.inr (hm p ?_), fun rp hrp p hp => Or.inr (hm p ?_)⟩
    · simp only [memRefs, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp)))))
    · simp only [memRefs, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨rp, hrp, Or.inl hp⟩)
  have hL := combLoad_congr R st m.mems hMemR _ _ hR
  unfold combRound
  rw [hMems, hSubs]
  cases fuel with
  | zero => exact ⟨rfl, hL.mono (fun t nm hq => Or.inl hq)⟩
  | succ f =>
    have hSubR : ∀ sub ∈ m.submods, ∀ iw ∈ sub.inWires, ∀ p ∈ iw.expr.freeRefs, R p.2 p.1 :=
      fun sub hs iw hiw p hp => Or.inr (hNW.2.1 sub hs iw hiw p hp)
    have ⟨h1, h2⟩ := subStep_congr R f lookupMod st m.submods hSubR [] _ _ hL
    exact ⟨h1, h2.mono (fun t nm hq => Or.inl hq)⟩

theorem stepRule_congr {S : HType → String → Prop} {r1 r2 : HEnv} (hAg : Agree S r1 r2)
    (r : HRule) (hr : ∀ p ∈ ruleRefs r, S p.2 p.1) (s : HEnv) :
    stepRule r1 s r = stepRule r2 s r := by
  unfold stepRule
  rw [eval_congr r.guard (fun p hp => hr p (List.mem_append_left _ hp)) hAg]
  split
  · have hU : ∀ u ∈ r.updates, ∀ p ∈ u.freeRefs, S p.2 p.1 := fun u hu p hp =>
      hr p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, hp⟩))
    clear hr
    generalize r.updates = us at hU ⊢
    induction us generalizing s with
    | nil => rfl
    | cons u us ih =>
      simp only [List.foldl_cons]
      have hu := hU u List.mem_cons_self
      have hApply : u.apply r1 s = u.apply r2 s := by
        cases u with
        | setReg nm ty val =>
          simp only [RegUpdate.apply]
          rw [eval_congr val hu hAg]
        | setVecElem nm n iw hn el ix val =>
          simp only [RegUpdate.apply, RegUpdate.freeRefs] at hu ⊢
          rw [eval_congr ix (fun p hp => hu p (List.mem_append_left _ hp)) hAg,
              eval_congr val (fun p hp => hu p (List.mem_append_right _ hp)) hAg]
      rw [hApply]
      exact ih _ (fun x hx => hU x (List.mem_cons_of_mem _ hx))
  · rfl

theorem rules_congr {S : HType → String → Prop} {r1 r2 : HEnv} (hAg : Agree S r1 r2)
    (rs : List HRule) (hrs : ∀ r ∈ rs, ∀ p ∈ ruleRefs r, S p.2 p.1) (s : HEnv) :
    rs.foldl (stepRule r1) s = rs.foldl (stepRule r2) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    rw [stepRule_congr hAg r (hrs r List.mem_cons_self)]
    exact ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)) _

theorem nextMems_congr {S : HType → String → Prop} {r1 r2 : HEnv} (hAg : Agree S r1 r2)
    (mems : List MemDecl) (hm : ∀ mem ∈ mems, ∀ p ∈ memRefs mem, S p.2 p.1) (st : ModState) :
    nextMems mems st r1 = nextMems mems st r2 := by
  funext memName
  unfold nextMems
  cases hFind : mems.find? (fun mem => mem.name == memName) with
  | none => rfl
  | some mem =>
    have hr := hm mem (List.mem_of_find?_eq_some hFind)
    simp only [memRefs, List.mem_append, List.mem_flatMap] at hr
    dsimp only
    rw [eval_congr mem.rAddr (fun p hp => hr p (by simp [hp])) hAg,
        eval_congr mem.rEn (fun p hp => hr p (by simp [hp])) hAg,
        eval_congr mem.wEn (fun p hp => hr p (by simp [hp])) hAg,
        eval_congr mem.wAddr (fun p hp => hr p (by simp [hp])) hAg,
        eval_congr mem.wData (fun p hp => hr p (by simp [hp])) hAg]
    have hEx : mem.extraReads.map (fun rp =>
        (rp.suffix, if rp.rEn.eval r1 then (st.mems memName).data ((rp.rAddr.eval r1).toNat % 2 ^ mem.addrWidth)
                    else getExtraLatch (st.mems memName) rp.suffix)) =
      mem.extraReads.map (fun rp =>
        (rp.suffix, if rp.rEn.eval r2 then (st.mems memName).data ((rp.rAddr.eval r2).toNat % 2 ^ mem.addrWidth)
                    else getExtraLatch (st.mems memName) rp.suffix)) := by
      apply List.map_congr_left
      intro rp hrp
      rw [eval_congr rp.rAddr (fun p hp => hr p (Or.inl (Or.inr ⟨rp, hrp, Or.inl hp⟩))) hAg,
          eval_congr rp.rEn (fun p hp => hr p (Or.inl (Or.inr ⟨rp, hrp, Or.inr hp⟩))) hAg]
    rw [hEx]
    cases hStrb : mem.wStrb with
    | none => rfl
    | some s =>
      have hs : ∀ p ∈ s.freeRefs, S p.2 p.1 := fun p hp => hr p (Or.inr (by rw [hStrb]; exact hp))
      dsimp only
      rw [eval_congr s hs hAg]

theorem outFold_congr {S : HType → String → Prop} {r1 r2 : HEnv} (hAg : Agree S r1 r2)
    (os : List OutAssign) (hos : ∀ o ∈ os, ∀ p ∈ o.expr.freeRefs, S p.2 p.1) :
    outFold os r1 = outFold os r2 := by
  unfold outFold
  generalize HEnv.empty = acc
  induction os generalizing acc with
  | nil => rfl
  | cons o rest ih =>
    simp only [List.foldl_cons]
    rw [eval_congr o.expr (hos o List.mem_cons_self) hAg]
    exact ih (fun x hx => hos x (List.mem_cons_of_mem _ hx)) _

theorem Agree.trans {P : HType → String → Prop} {e1 e2 e3 : HEnv} (h12 : Agree P e1 e2)
    (h23 : Agree P e2 e3) : Agree P e1 e3 :=
  fun t nm hp => (h12 t nm hp).trans (h23 t nm hp)

theorem Agree.symm {P : HType → String → Prop} {e1 e2 : HEnv} (h : Agree P e1 e2) :
    Agree P e2 e1 :=
  fun t nm hp => (h t nm hp).symm

/-- **Generic wire/output-rewriting congruence for `stepModule`.**
    Let `m'` differ from `m` only in its wires and outputs. Suppose there are predicates `Q`
    (preserved across settling rounds) and `S` (covering every signal read by memories,
    submodule inputs and rules of `m`) such that one wire sweep of `m'` vs `m` maps `Q`-agreeing
    environments to `Q`- and `S`-agreeing environments, and the output folds agree after a final
    sweep. Then `m'` and `m` have identical `stepModule` behaviour (next state and outputs). -/
theorem stepModule_congr (Q S : HType → String → Prop) (fuel : Nat)
    (lookupMod : String → Option HModule) (m : HModule) (ws' : List WireDecl) (os' : List OutAssign)
    (st : ModState) (inEnv : HEnv)
    (hNW : NonWireRefsIn S m)
    (hWires : ∀ e1 e2, Agree Q e1 e2 →
      Agree Q (evalWires e1 ws') (evalWires e2 m.wires) ∧
      Agree S (evalWires e1 ws') (evalWires e2 m.wires))
    (hOuts : ∀ e1 e2, Agree Q e1 e2 →
      outFold os' (evalWires e1 ws') = outFold m.outputs (evalWires e2 m.wires)) :
    stepModule fuel lookupMod { m with wires := ws', outputs := os' } st inEnv =
      stepModule fuel lookupMod m st inEnv := by
  rw [stepModule_eq, stepModule_eq]
  have hP : combPortCount { m with wires := ws', outputs := os' } = combPortCount m := rfl
  have h0 : env0Of { m with wires := ws', outputs := os' } st inEnv = env0Of m st inEnv := rfl
  rw [hP, h0]
  dsimp only
  have hRound := combRound_congr Q S fuel lookupMod m { m with wires := ws', outputs := os' } st
    rfl rfl hNW hWires
  have hIter : ∀ n, Agree Q
      (Nat.repeat (fun e => (combRound fuel lookupMod { m with wires := ws', outputs := os' } st e).2) n
        (syncLoad m.mems st (env0Of m st inEnv)))
      (Nat.repeat (fun e => (combRound fuel lookupMod m st e).2) n
        (syncLoad m.mems st (env0Of m st inEnv))) := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih => exact (hRound _ _ ih).2
  have ⟨hCh, hFin⟩ := hRound _ _ (hIter (combPortCount m))
  have hRead := (hWires _ _ hFin).2
  have hOut := hOuts _ _ hFin
  rw [hCh, hOut, rules_congr hRead m.rules hNW.2.2, nextMems_congr hRead m.mems hNW.1]

end LambdaHDL.StepCongr
