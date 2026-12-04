import LambdaHDL.Core.DCE

/-!
# Verified cone-of-influence analysis (`LambdaHDL.Support`)

For a flat module (no memories, no submodules) this file computes, for every output port and
every register, the set of input ports and registers its value in the next cycle depends on, and
proves that set sound against `stepModule`: two runs whose inputs and registers agree on the
computed support produce the same output (resp. the same next register value).

Signals are identified by *slots* `(name, type)`, the unit `HEnv` stores values in: a wire
`x : bv 8` overwrites the `(x, bv 8)` slot only.

* `exprSupport e`: the slots `e` reads; `eval_eq_of_exprSupport`.
* `cone ws S`: the slots the wires `ws` need so that every slot in `S` is the same after the wire
  sweep. For a topologically sorted wire list the result contains no wire slot (`coneB` walks
  the wires backwards, adding a wire's references when its slot is needed); otherwise it falls
  back to every slot the wires mention, which is still sound.
* `outputSupport m o`, `regSupport m r`: the support of output `o` and of register `r`.
  `stepModule_output_support`, `stepModule_reg_support` are the soundness theorems.
* `isolatedB m outs R I`: a Boolean check that the outputs `outs` and the registers `R` depend
  only on the registers `R` and the input slots `I`. `noninterference` turns it into a
  statement about every cycle of two runs: if the runs start with the same `R` registers and
  see the same `I` inputs on every cycle, the `R` registers and the `outs` outputs are the same
  on every cycle, whatever the other registers and inputs do.

`Check.combOutputSupport` (used by the checker for combinational-cycle detection, through
submodules too) is not proved; `Examples/SupportExample.lean` cross-checks it against
`outputSupport` on a flat design.
-/

namespace LambdaHDL.Support

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.DAG LambdaHDL.DCE

/-- A storage slot of an `HEnv`: a signal name and the type it is read at. -/
abbrev Slot := String × HType

/-- Membership predicate for `StepCongr.Agree`. -/
def InS (S : List Slot) : HType → String → Prop := fun t nm => (nm, t) ∈ S

/-! ## Environment lemmas -/

theorem lookup_setVal_other (env : HEnv) {t1 : HType} (nm1 : String) (v : t1.denote)
    {t2 : HType} {nm2 : String} (hne : (nm2, t2) ≠ (nm1, t1)) :
    (env.setVal (t := t1) nm1 v).lookup t2 nm2 = env.lookup t2 nm2 := by
  by_cases hn : nm2 = nm1
  · subst hn
    have ht : t2 ≠ t1 := fun h => hne (by rw [h])
    cases t1 <;> cases t2 <;>
      simp_all [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec] <;>
      (intro h1 h2; subst h1; exact absurd h2 ht)
  · exact lookup_setVal_ne env nm1 nm2 v hn

/-! ## Expressions -/

/-- The slots an expression reads (without duplicates). -/
def exprSupport {t : HType} (e : HExpr t) : List Slot := e.freeRefs.eraseDups

theorem mem_eraseDups' {l : List Slot} {a : Slot} : a ∈ l.eraseDups ↔ a ∈ l :=
  List.mem_eraseDups

/-- An expression evaluates equally in environments that agree on its support. -/
theorem eval_eq_of_exprSupport {t : HType} (e : HExpr t) {e1 e2 : HEnv}
    (h : Agree (InS (exprSupport e)) e1 e2) : e.eval e1 = e.eval e2 :=
  eval_congr e (fun p hp => by
    show (p.1, p.2) ∈ exprSupport e
    exact mem_eraseDups'.mpr hp) h

/-! ## Wires -/

/-- The slot a wire writes. -/
def wireSlot (w : WireDecl) : Slot := (w.name, w.ty)

/-- Backward step: if `w`'s slot is needed, so is everything `w` reads. -/
def coneStep (w : WireDecl) (acc : List Slot) : List Slot :=
  if acc.contains (wireSlot w) then acc ++ w.expr.freeRefs else acc

/-- One backward pass over the wires (last wire first). -/
def coneB (ws : List WireDecl) (S : List Slot) : List Slot := ws.foldr coneStep S

/-- `C` is closed under the wires: a needed wire slot brings all its references. -/
def closedB (ws : List WireDecl) (C : List Slot) : Bool :=
  ws.all fun w => !C.contains (wireSlot w) || w.expr.freeRefs.all C.contains

/-- `(closure, support)`: `closure ⊇ S` is closed under `ws`; `support` is what the environment
    before the wire sweep must agree on. -/
def cone (ws : List WireDecl) (S : List Slot) : List Slot × List Slot :=
  let C := coneB ws S
  if Check.topSortedB ws && closedB ws C then
    (C, (C.filter fun p => !(ws.map wireSlot).contains p).eraseDups)
  else
    let C' := S ++ ws.flatMap (fun w => wireSlot w :: w.expr.freeRefs)
    (C', C'.eraseDups)

/-- Closedness as a proposition. -/
def Closed (ws : List WireDecl) (C : List Slot) : Prop :=
  ∀ w ∈ ws, wireSlot w ∈ C → ∀ p ∈ w.expr.freeRefs, p ∈ C

theorem closed_of_closedB {ws : List WireDecl} {C : List Slot} (h : closedB ws C = true) :
    Closed ws C := by
  intro w hw hc p hp
  have := List.all_eq_true.mp h w hw
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h1 | h1
  · simp [hc] at h1
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp h1 p hp)

theorem subset_coneB (ws : List WireDecl) (S : List Slot) : ∀ p ∈ S, p ∈ coneB ws S := by
  induction ws with
  | nil => intro p hp; exact hp
  | cons w ws ih =>
    intro p hp
    simp only [coneB, List.foldr_cons] at ih ⊢
    unfold coneStep
    split
    · exact List.mem_append_left _ (ih p hp)
    · exact ih p hp

/-- Wire sweeps keep agreement on a closed set. -/
theorem evalWires_agree_closed : ∀ (ws : List WireDecl) {C : List Slot} {e1 e2 : HEnv},
    Closed ws C → Agree (InS C) e1 e2 → Agree (InS C) (evalWires e1 ws) (evalWires e2 ws)
  | [], _, _, _, _, h => h
  | w :: ws, C, e1, e2, hC, h => by
    simp only [evalWires, List.foldl_cons] at ⊢
    have hC' : Closed ws C := fun w' hw' => hC w' (List.mem_cons_of_mem _ hw')
    apply evalWires_agree_closed ws hC'
    intro t nm hp
    by_cases hs : (nm, t) = wireSlot w
    · have hn : nm = w.name := congrArg Prod.fst hs
      have ht : t = w.ty := congrArg Prod.snd hs
      subst hn ht
      have hw := hC w List.mem_cons_self hp
      have hv : w.expr.eval e1 = w.expr.eval e2 := eval_congr w.expr (fun p hp' => hw p hp') h
      rw [lookup_setVal_self, lookup_setVal_self, hv]
    · rw [lookup_setVal_other _ _ _ hs, lookup_setVal_other _ _ _ hs]
      exact h t nm hp

/-- For a topologically sorted wire list, the sweep needs agreement only off the wire slots. -/
theorem evalWires_agree_sorted : ∀ (ws : List WireDecl) {C : List Slot} {e1 e2 : HEnv},
    TopSorted ws → Closed ws C →
    Agree (fun t nm => (nm, t) ∈ C ∧ (nm, t) ∉ ws.map wireSlot) e1 e2 →
    Agree (InS C) (evalWires e1 ws) (evalWires e2 ws)
  | [], _, _, _, _, _, h => fun t nm hp => h t nm ⟨hp, by simp⟩
  | w :: ws, C, e1, e2, hT, hC, h => by
    simp only [evalWires, List.foldl_cons] at ⊢
    have hC' : Closed ws C := fun w' hw' => hC w' (List.mem_cons_of_mem _ hw')
    apply evalWires_agree_sorted ws hT.2 hC'
    intro t nm ⟨hp, hnot⟩
    by_cases hs : (nm, t) = wireSlot w
    · have hn : nm = w.name := congrArg Prod.fst hs
      have ht : t = w.ty := congrArg Prod.snd hs
      subst hn ht
      have hw := hC w List.mem_cons_self hp
      have hv : w.expr.eval e1 = w.expr.eval e2 := by
        apply eval_congr w.expr _ h
        intro p hp'
        refine ⟨hw p hp', ?_⟩
        intro hmem
        obtain ⟨w', hw', heq⟩ := List.mem_map.mp hmem
        apply hT.1 w' hw' p.2
        have h1 : w'.name = p.1 := congrArg Prod.fst heq
        have : (w'.name, p.2) = p := Prod.ext h1 rfl
        rw [this]; exact hp'
      rw [lookup_setVal_self, lookup_setVal_self, hv]
    · rw [lookup_setVal_other _ _ _ hs, lookup_setVal_other _ _ _ hs]
      refine h t nm ⟨hp, ?_⟩
      intro hmem
      rcases List.mem_cons.mp (by simpa only [List.map_cons] using hmem) with h1 | h1
      · exact hs h1
      · exact hnot h1

/-- Main property of `cone`: `S` is in the closure, the closure is closed, and agreement on the
    support before the sweep gives agreement on the closure after it. -/
theorem cone_spec (ws : List WireDecl) (S : List Slot) :
    (∀ p ∈ S, p ∈ (cone ws S).1) ∧ Closed ws (cone ws S).1 ∧
    ∀ e1 e2 : HEnv, Agree (InS (cone ws S).2) e1 e2 →
      Agree (InS (cone ws S).1) (evalWires e1 ws) (evalWires e2 ws) := by
  unfold cone
  dsimp only
  split
  · rename_i hb
    simp only [Bool.and_eq_true] at hb
    have hT : TopSorted ws := (topSortedB_iff ws).mp hb.1
    have hC := closed_of_closedB hb.2
    refine ⟨subset_coneB ws S, hC, fun e1 e2 h => evalWires_agree_sorted ws hT hC ?_⟩
    intro t nm ⟨hp, hn⟩
    apply h
    show (nm, t) ∈ _
    rw [mem_eraseDups', List.mem_filter]
    refine ⟨hp, ?_⟩
    simp only [Bool.not_eq_true'] at hn ⊢
    simpa using hn
  · have hC : Closed ws (S ++ ws.flatMap (fun w => wireSlot w :: w.expr.freeRefs)) := by
      intro w hw _ p hp
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, List.mem_cons_of_mem _ hp⟩)
    refine ⟨fun p hp => List.mem_append_left _ hp, hC, fun e1 e2 h => ?_⟩
    apply evalWires_agree_closed ws hC
    intro t nm hp
    exact h t nm (mem_eraseDups'.mpr hp)

/-! ## Modules -/

/-- Slots driven by the module's input ports. -/
def inputSlots (m : HModule) : List Slot := m.inputs.map fun p => (p.name, p.ty)

/-- Two (input, register) environment pairs agree on `S`: input slots through the inputs,
    every other slot through the registers (that is where `stepModule` reads them from). -/
def AgreeAt (m : HModule) (S : List Slot) (in1 in2 r1 r2 : HEnv) : Prop :=
  ∀ p ∈ S, (p ∈ inputSlots m → in1.lookup p.2 p.1 = in2.lookup p.2 p.1) ∧
    (p ∉ inputSlots m → r1.lookup p.2 p.1 = r2.lookup p.2 p.1)

theorem lookup_inputs_fold (ps : List PortDecl) (inEnv : HEnv) (t : HType) (nm : String) :
    ∀ base : HEnv,
      (ps.foldl (fun env p => env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) base).lookup
          t nm =
        if (nm, t) ∈ ps.map (fun p => (p.name, p.ty)) then inEnv.lookup t nm
        else base.lookup t nm := by
  induction ps with
  | nil => intro base; simp
  | cons p ps ih =>
    intro base
    rw [List.foldl_cons, ih]
    by_cases hs : (nm, t) = (p.name, p.ty)
    · have hn : nm = p.name := congrArg Prod.fst hs
      have ht : t = p.ty := congrArg Prod.snd hs
      subst hn ht
      simp [lookup_setVal_self]
    · rw [lookup_setVal_other _ _ _ hs]
      by_cases hm : (nm, t) ∈ ps.map (fun p => (p.name, p.ty))
      · simp [hm]
      · have : (nm, t) ∉ (p :: ps).map (fun p => (p.name, p.ty)) := by
          simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hs, hm⟩
        rw [if_neg hm, if_neg this]

theorem env0_agree (m : HModule) (S : List Slot) (st1 st2 : ModState) (in1 in2 : HEnv)
    (h : AgreeAt m S in1 in2 st1.regs st2.regs) :
    Agree (InS S) (env0Of m st1 in1) (env0Of m st2 in2) := by
  intro t nm hp
  unfold env0Of
  rw [lookup_inputs_fold, lookup_inputs_fold]
  have := h (nm, t) hp
  split
  · exact this.1 (by assumption)
  · exact this.2 (by assumption)

/-- The environment rules, memories and outputs read in a flat module: the wire sweep twice. -/
def readEnvOf (m : HModule) (st : ModState) (inEnv : HEnv) : HEnv :=
  evalWires (evalWires (env0Of m st inEnv) m.wires) m.wires

/-- `HModule` has no memories and no submodules. -/
def Flat (m : HModule) : Prop := m.mems = [] ∧ m.submods = []

theorem stepModule_flat (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule)
    (hf : Flat m) (st : ModState) (inEnv : HEnv) :
    (stepModule fuel lookupMod m st inEnv).2 = outFold m.outputs (readEnvOf m st inEnv) ∧
    (stepModule fuel lookupMod m st inEnv).1.regs =
      m.rules.foldl (stepRule (readEnvOf m st inEnv)) st.regs := by
  obtain ⟨hm, hs⟩ := hf
  have hc : combPortCount m = 0 := by simp [combPortCount, hm, hs]
  have hr : (combRound fuel lookupMod m st (env0Of m st inEnv)).2 =
      evalWires (env0Of m st inEnv) m.wires := by
    cases fuel <;> simp [combRound, combLoad, subStep, hm, hs]
  rw [stepModule_eq]
  simp only [syncLoad, hm, List.foldl_nil, hc, Nat.repeat, hr]
  exact ⟨rfl, rfl⟩

/-! ### Outputs -/

/-- Slots read directly by the outputs named `o`. -/
def outputSeeds (m : HModule) (o : String) : List Slot :=
  (m.outputs.filter (·.name == o)).flatMap (·.expr.freeRefs)

/-- Support of output `o`: the input and register slots it depends on in the same cycle. -/
def outputSupport (m : HModule) (o : String) : List Slot := (cone m.wires (outputSeeds m o)).2

theorem outFold_agree (o : String) (t : HType) (C : List Slot) (r1 r2 : HEnv)
    (hR : Agree (InS C) r1 r2) :
    ∀ (os : List OutAssign) (b1 b2 : HEnv),
      (∀ out ∈ os, out.name = o → ∀ p ∈ out.expr.freeRefs, p ∈ C) →
      b1.lookup t o = b2.lookup t o →
      (os.foldl (fun env out => env.setVal (t := out.ty) out.name (out.expr.eval r1)) b1).lookup t o =
      (os.foldl (fun env out => env.setVal (t := out.ty) out.name (out.expr.eval r2)) b2).lookup t o
  | [], _, _, _, hb => hb
  | out :: os, b1, b2, hos, hb => by
    simp only [List.foldl_cons]
    apply outFold_agree o t C r1 r2 hR os _ _ (fun o' h' => hos o' (List.mem_cons_of_mem _ h'))
    by_cases hn : out.name = o
    · have hv : out.expr.eval r1 = out.expr.eval r2 :=
        eval_congr out.expr (fun p hp => hos out List.mem_cons_self hn p hp) hR
      rw [hv]
      exact lookup_setVal_congr b1 b2 out.name o _ hb
    · have hne : o ≠ out.name := fun h => hn h.symm
      rw [lookup_setVal_ne _ _ _ _ hne, lookup_setVal_ne _ _ _ _ hne]
      exact hb

/-- **Output support is sound.** If two runs of a flat module agree on `outputSupport m o`
    (input slots on the inputs, other slots on the registers), output `o` is the same. -/
theorem stepModule_output_support (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (hf : Flat m) (o : String) (st1 st2 : ModState) (in1 in2 : HEnv)
    (h : AgreeAt m (outputSupport m o) in1 in2 st1.regs st2.regs) (t : HType) :
    (stepModule fuel lookupMod m st1 in1).2.lookup t o =
      (stepModule fuel lookupMod m st2 in2).2.lookup t o := by
  rw [(stepModule_flat fuel lookupMod m hf st1 in1).1, (stepModule_flat fuel lookupMod m hf st2 in2).1]
  obtain ⟨hS, hC, hsweep⟩ := cone_spec m.wires (outputSeeds m o)
  have h0 := env0_agree m _ st1 st2 in1 in2 h
  have hR := evalWires_agree_closed m.wires hC (hsweep _ _ h0)
  apply outFold_agree o t _ _ _ hR m.outputs HEnv.empty HEnv.empty _ rfl
  intro out hout hn p hp
  apply hS
  simp only [outputSeeds, List.mem_flatMap, List.mem_filter]
  exact ⟨out, ⟨hout, by simp [hn]⟩, hp⟩

/-! ### Registers -/

/-- Slots read by the rules that write register `r`: their guards and the updates of `r`. -/
def regSeeds (m : HModule) (r : String) : List Slot :=
  m.rules.flatMap fun rule =>
    if rule.updates.any (·.targetName == r) then
      rule.guard.freeRefs ++ (rule.updates.filter (·.targetName == r)).flatMap RegUpdate.freeRefs
    else []

/-- Support of register `r`'s next value, besides `r`'s own current value. -/
def regSupport (m : HModule) (r : String) : List Slot := (cone m.wires (regSeeds m r)).2

theorem apply_other (rd s : HEnv) (u : RegUpdate) (r : String) (ty : HType)
    (hu : u.targetName ≠ r) : (u.apply rd s).lookup ty r = s.lookup ty r := by
  cases u with
  | setReg name ty' val =>
    exact lookup_setVal_ne _ _ _ _ (fun h => hu (by simp [RegUpdate.targetName, h]))
  | setVecElem name n idxW hn el idx val =>
    exact lookup_setVal_ne (t1 := .vec n el) _ _ _ _
      (fun h => hu (by simp [RegUpdate.targetName, h]))

theorem updates_other (rd : HEnv) (r : String) (ty : HType) :
    ∀ (us : List RegUpdate) (s : HEnv), (∀ u ∈ us, u.targetName ≠ r) →
      (us.foldl (RegUpdate.apply rd) s).lookup ty r = s.lookup ty r
  | [], _, _ => rfl
  | u :: us, s, h => by
    rw [List.foldl_cons, updates_other rd r ty us _ (fun u' h' => h u' (List.mem_cons_of_mem _ h')),
      apply_other rd s u r ty (h u List.mem_cons_self)]

theorem apply_agree (C : List Slot) (rd1 rd2 s1 s2 : HEnv) (hR : Agree (InS C) rd1 rd2)
    (u : RegUpdate) (r : String) (ty : HType)
    (hu : u.targetName = r → ∀ p ∈ u.freeRefs, p ∈ C)
    (hs : s1.lookup ty r = s2.lookup ty r) :
    (u.apply rd1 s1).lookup ty r = (u.apply rd2 s2).lookup ty r := by
  by_cases ht : u.targetName = r
  · have hrefs := hu ht
    cases u with
    | setReg name ty' val =>
      simp only [RegUpdate.targetName] at ht
      subst ht
      have hv : val.eval rd1 = val.eval rd2 :=
        eval_congr val (fun p hp => hrefs p (by simpa [RegUpdate.freeRefs] using hp)) hR
      simp only [RegUpdate.apply]
      rw [hv]
      exact lookup_setVal_congr s1 s2 _ _ _ hs
    | setVecElem name n idxW hn el idx val =>
      simp only [RegUpdate.targetName] at ht
      subst ht
      have hi : idx.eval rd1 = idx.eval rd2 :=
        eval_congr idx (fun p hp => hrefs p (List.mem_append_left _ hp)) hR
      have hv : val.eval rd1 = val.eval rd2 :=
        eval_congr val (fun p hp => hrefs p (List.mem_append_right _ hp)) hR
      simp only [RegUpdate.apply]
      by_cases hty : ty = .vec n el
      · subst hty
        have hcur : s1.lookup (.vec n el) name = s2.lookup (.vec n el) name := hs
        rw [hi, hv, hcur]
        exact lookup_setVal_congr (t1 := .vec n el) s1 s2 _ _ _ hs
      · have hne : (name, ty) ≠ (name, HType.vec n el) := fun h => hty (congrArg Prod.snd h)
        rw [show s1.setVec name _ = s1.setVal (t := .vec n el) name _ from rfl,
          show s2.setVec name _ = s2.setVal (t := .vec n el) name _ from rfl,
          lookup_setVal_other _ _ _ hne, lookup_setVal_other _ _ _ hne]
        exact hs
  · rw [apply_other rd1 s1 u r ty ht, apply_other rd2 s2 u r ty ht]
    exact hs

theorem updates_agree (C : List Slot) (rd1 rd2 : HEnv) (hR : Agree (InS C) rd1 rd2)
    (r : String) (ty : HType) :
    ∀ (us : List RegUpdate) (s1 s2 : HEnv),
      (∀ u ∈ us, u.targetName = r → ∀ p ∈ u.freeRefs, p ∈ C) →
      s1.lookup ty r = s2.lookup ty r →
      (us.foldl (RegUpdate.apply rd1) s1).lookup ty r = (us.foldl (RegUpdate.apply rd2) s2).lookup ty r
  | [], _, _, _, hs => hs
  | u :: us, s1, s2, hus, hs => by
    simp only [List.foldl_cons]
    exact updates_agree C rd1 rd2 hR r ty us _ _ (fun u' h' => hus u' (List.mem_cons_of_mem _ h'))
      (apply_agree C rd1 rd2 s1 s2 hR u r ty (hus u List.mem_cons_self) hs)

theorem rules_agree (C : List Slot) (rd1 rd2 : HEnv) (hR : Agree (InS C) rd1 rd2)
    (r : String) (ty : HType) :
    ∀ (rules : List HRule) (s1 s2 : HEnv),
      (∀ p ∈ rules.flatMap (fun rule =>
          if rule.updates.any (·.targetName == r) then
            rule.guard.freeRefs ++
              (rule.updates.filter (·.targetName == r)).flatMap RegUpdate.freeRefs
          else []), p ∈ C) →
      s1.lookup ty r = s2.lookup ty r →
      (rules.foldl (stepRule rd1) s1).lookup ty r = (rules.foldl (stepRule rd2) s2).lookup ty r
  | [], _, _, _, hs => hs
  | rule :: rules, s1, s2, hseeds, hs => by
    simp only [List.foldl_cons]
    apply rules_agree C rd1 rd2 hR r ty rules _ _
      (fun p hp => hseeds p (List.mem_flatMap.mpr (by
        obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
        exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩)))
    have hmine : ∀ p ∈ (if rule.updates.any (·.targetName == r) then
        rule.guard.freeRefs ++
          (rule.updates.filter (·.targetName == r)).flatMap RegUpdate.freeRefs else []), p ∈ C :=
      fun p hp => hseeds p (List.mem_flatMap.mpr ⟨rule, List.mem_cons_self, hp⟩)
    by_cases hany : rule.updates.any (·.targetName == r) = true
    · rw [if_pos hany] at hmine
      have hg : rule.guard.eval rd1 = rule.guard.eval rd2 :=
        eval_congr rule.guard (fun p hp => hmine p (List.mem_append_left _ hp)) hR
      unfold stepRule
      rw [hg]
      split
      · apply updates_agree C rd1 rd2 hR r ty _ _ _ _ hs
        intro u hu hut p hp
        apply hmine p (List.mem_append_right _ _)
        exact List.mem_flatMap.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [hut]⟩, hp⟩
      · exact hs
    · have hnone : ∀ u ∈ rule.updates, u.targetName ≠ r := by
        intro u hu hut
        apply hany
        exact List.any_eq_true.mpr ⟨u, hu, by simp [hut]⟩
      unfold stepRule
      have k1 : (if rule.guard.eval rd1 = true then rule.updates.foldl (RegUpdate.apply rd1) s1
          else s1).lookup ty r = s1.lookup ty r := by
        split
        · exact updates_other rd1 r ty _ _ hnone
        · rfl
      have k2 : (if rule.guard.eval rd2 = true then rule.updates.foldl (RegUpdate.apply rd2) s2
          else s2).lookup ty r = s2.lookup ty r := by
        split
        · exact updates_other rd2 r ty _ _ hnone
        · rfl
      rw [k1, k2]; exact hs

/-- **Register support is sound.** If two runs of a flat module agree on `regSupport m r`
    and on the current value of register slot `(r, ty)`, the next value of `(r, ty)` is the
    same. -/
theorem stepModule_reg_support (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (hf : Flat m) (r : String) (ty : HType) (st1 st2 : ModState) (in1 in2 : HEnv)
    (h : AgreeAt m (regSupport m r) in1 in2 st1.regs st2.regs)
    (hr : st1.regs.lookup ty r = st2.regs.lookup ty r) :
    (stepModule fuel lookupMod m st1 in1).1.regs.lookup ty r =
      (stepModule fuel lookupMod m st2 in2).1.regs.lookup ty r := by
  rw [(stepModule_flat fuel lookupMod m hf st1 in1).2, (stepModule_flat fuel lookupMod m hf st2 in2).2]
  obtain ⟨hS, hC, hsweep⟩ := cone_spec m.wires (regSeeds m r)
  have h0 := env0_agree m _ st1 st2 in1 in2 h
  have hR := evalWires_agree_closed m.wires hC (hsweep _ _ h0)
  exact rules_agree _ _ _ hR r ty m.rules _ _ (fun p hp => hS p hp) hr

/-! ## Non-interference over many cycles -/

/-- The state after `n` cycles on the input stream `ins`. -/
def stepN (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) (ins : Nat → HEnv)
    (st : ModState) : Nat → ModState
  | 0 => st
  | n + 1 => (stepModule fuel lookupMod m (stepN fuel lookupMod m ins st n) (ins n)).1

/-- `p` may be read: an input slot must be in `I`, any other slot in `R`. -/
def allowedB (m : HModule) (R I : List Slot) (p : Slot) : Bool :=
  if (inputSlots m).contains p then I.contains p else R.contains p

/-- The outputs `outs` and the register slots `R` depend only on the registers `R` and the
    input slots `I`. Decidable; check it with `decide` or `rfl`. -/
def isolatedB (m : HModule) (outs : List String) (R I : List Slot) : Bool :=
  outs.all (fun o => (outputSupport m o).all (allowedB m R I)) &&
    R.all (fun p => (regSupport m p.1).all (allowedB m R I))

theorem agreeAt_of_allowed (m : HModule) (R I S : List Slot) (in1 in2 r1 r2 : HEnv)
    (hS : S.all (allowedB m R I) = true)
    (hI : Agree (InS I) in1 in2) (hR : Agree (InS R) r1 r2) : AgreeAt m S in1 in2 r1 r2 := by
  intro p hp
  have ha := List.all_eq_true.mp hS p hp
  unfold allowedB at ha
  constructor
  · intro hin
    rw [if_pos (List.contains_iff_mem.mpr hin)] at ha
    exact hI p.2 p.1 (List.contains_iff_mem.mp ha)
  · intro hin
    rw [if_neg (fun h => hin (List.contains_iff_mem.mp h))] at ha
    exact hR p.2 p.1 (List.contains_iff_mem.mp ha)

/-- **Non-interference.** Let a flat module pass `isolatedB m outs R I`. Two runs that start
    with the same values in the register slots `R` and receive the same values in the input
    slots `I` on every cycle have, on every cycle, the same `R` registers and the same values
    on the outputs `outs`. Every other register and input may differ arbitrarily. -/
theorem noninterference (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule)
    (hf : Flat m) (outs : List String) (R I : List Slot)
    (hiso : isolatedB m outs R I = true) (st1 st2 : ModState) (ins1 ins2 : Nat → HEnv)
    (hR : Agree (InS R) st1.regs st2.regs) (hI : ∀ n, Agree (InS I) (ins1 n) (ins2 n)) :
    ∀ n, Agree (InS R) (stepN fuel lookupMod m ins1 st1 n).regs
        (stepN fuel lookupMod m ins2 st2 n).regs ∧
      ∀ o ∈ outs, ∀ t,
        (stepModule fuel lookupMod m (stepN fuel lookupMod m ins1 st1 n) (ins1 n)).2.lookup t o =
        (stepModule fuel lookupMod m (stepN fuel lookupMod m ins2 st2 n) (ins2 n)).2.lookup t o := by
  simp only [isolatedB, Bool.and_eq_true, List.all_eq_true] at hiso
  obtain ⟨hout, hreg⟩ := hiso
  have hregs : ∀ n, Agree (InS R) (stepN fuel lookupMod m ins1 st1 n).regs
      (stepN fuel lookupMod m ins2 st2 n).regs := by
    intro n
    induction n with
    | zero => exact hR
    | succ n ih =>
      intro t nm hp
      simp only [stepN]
      apply stepModule_reg_support fuel lookupMod m hf nm t _ _ _ _ _ (ih t nm hp)
      exact agreeAt_of_allowed m R I _ _ _ _ _
        (List.all_eq_true.mpr (hreg (nm, t) hp)) (hI n) ih
  intro n
  refine ⟨hregs n, fun o ho t => ?_⟩
  apply stepModule_output_support fuel lookupMod m hf o
  exact agreeAt_of_allowed m R I _ _ _ _ _ (List.all_eq_true.mpr (hout o ho)) (hI n) (hregs n)

end LambdaHDL.Support
