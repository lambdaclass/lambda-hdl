import LambdaHDL.Core.DAG
import LambdaHDL.Core.DCE
import LambdaHDL.Proofs.StepCongr

/-!
# Whole-module DAG CSE preservation (`stepModule_cseModule_eq`)

`DAG.cseModule` rewrites every wire and output of a module against ONE shared hoisting table,
so a hoisted `_cse_k` wire created while rewriting wire `w_i` may be reused by a later wire or by
an output. The single-wire lemma `cseWireDecl_sound` starts from an empty table and does not cover
this. Here we generalize the invariant:

* every hoisted wire only reads hoisted wires or user signals that are *frozen*, i.e. not written by
  any wire still to be processed (this is where `TopSorted` is used); and
* in the actual `stepModule` wire sweep, every hoisted wire's value equals its expression
  evaluated in the current environment.

With these, one wire sweep of `cseModule m` agrees with one sweep of `m` on every signal outside
the reserved `_cse_` namespace, and the generic `StepCongr.stepModule_congr` lifts this to the
whole `stepModule` (settling rounds, `combLUT`/`syncBRAM` memories, submodules, rules, outputs).
-/

namespace LambdaHDL.CSEModule

open LambdaHDL LambdaHDL.DAG LambdaHDL.StepCongr LambdaHDL.DCE

/-! ## `opt` never introduces new references -/

private theorem fr_optBNot (a : HExpr .bit) : ∀ p ∈ (HExpr.optBNot a).freeRefs, p ∈ a.freeRefs := by
  intro p hp; unfold HExpr.optBNot at hp; split at hp <;> simp_all [HExpr.freeRefs]

private theorem fr_optBAnd (a b : HExpr .bit) :
    ∀ p ∈ (HExpr.optBAnd a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBAnd at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBOr (a b : HExpr .bit) :
    ∀ p ∈ (HExpr.optBOr a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBOr at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBXor (a b : HExpr .bit) :
    ∀ p ∈ (HExpr.optBXor a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBXor at hp
  split at hp
  · simp_all [HExpr.freeRefs]
  · have := fr_optBNot b p hp; simp_all
  · split at hp
    · simp_all [HExpr.freeRefs]
    · have := fr_optBNot a p hp; simp_all
    · simp_all [HExpr.freeRefs]

private theorem fr_optBvAdd {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvAdd a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvAdd at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvSub {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvSub a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvSub at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvMul {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvMul a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvMul at hp
  split at hp <;> (try split at hp) <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvAnd {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvAnd a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvAnd at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvOr {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvOr a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvOr at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvXor {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvXor a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvXor at hp
  split at hp <;> (try split at hp) <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvEq {w : Nat} (a b : HExpr (.bv w)) :
    ∀ p ∈ (HExpr.optBvEq a b).freeRefs, p ∈ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optBvEq at hp
  split at hp <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvSlice {w : Nat} (a : HExpr (.bv w)) (lo len : Nat) :
    ∀ p ∈ (HExpr.optBvSlice a lo len).freeRefs, p ∈ a.freeRefs := by
  intro p hp; unfold HExpr.optBvSlice at hp
  split at hp <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvZext {w : Nat} (a : HExpr (.bv w)) (ow : Nat) :
    ∀ p ∈ (HExpr.optBvZext a ow).freeRefs, p ∈ a.freeRefs := by
  intro p hp; unfold HExpr.optBvZext at hp
  split at hp <;> simp_all [HExpr.freeRefs]

private theorem fr_optBvSext {w : Nat} (a : HExpr (.bv w)) (ow : Nat) :
    ∀ p ∈ (HExpr.optBvSext a ow).freeRefs, p ∈ a.freeRefs := by
  intro p hp; unfold HExpr.optBvSext at hp
  split at hp <;> simp_all [HExpr.freeRefs]

private theorem fr_optMux {t : HType} (c : HExpr .bit) (a b : HExpr t) :
    ∀ p ∈ (HExpr.optMux c a b).freeRefs, p ∈ c.freeRefs ++ a.freeRefs ++ b.freeRefs := by
  intro p hp; unfold HExpr.optMux at hp
  split at hp <;> simp_all [HExpr.freeRefs]

private theorem fr_optVecGet {n : Nat} {el : HType} (v : HExpr (.vec n el)) (i : Fin n) :
    ∀ p ∈ (HExpr.optVecGet v i).freeRefs, p ∈ v.freeRefs := by
  intro p hp; unfold HExpr.optVecGet at hp
  split at hp
  · simp only [HExpr.freeRefs, List.mem_flatMap]; exact ⟨i, List.mem_finRange i, hp⟩
  · simpa [HExpr.freeRefs] using hp

/-- The verified optimizer `HExpr.opt` never introduces a reference that was not already free. -/
theorem freeRefs_opt_sub : ∀ {t : HType} (e : HExpr t), ∀ p ∈ e.opt.freeRefs, p ∈ e.freeRefs
  | _, .litBit _, _, hp => hp
  | _, .litBV _, _, hp => hp
  | _, .ref _ _, _, hp => hp
  | _, .bNot a, p, hp => freeRefs_opt_sub a p (fr_optBNot _ p hp)
  | _, .bAnd a b, p, hp => by
    have := fr_optBAnd _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bOr a b, p, hp => by
    have := fr_optBOr _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bXor a b, p, hp => by
    have := fr_optBXor _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvAdd a b, p, hp => by
    have := fr_optBvAdd _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvSub a b, p, hp => by
    have := fr_optBvSub _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvMul a b, p, hp => by
    have := fr_optBvMul _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvAnd a b, p, hp => by
    have := fr_optBvAnd _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvOr a b, p, hp => by
    have := fr_optBvOr _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvXor a b, p, hp => by
    have := fr_optBvXor _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvNot a, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs] at hp ⊢; exact freeRefs_opt_sub a p hp
  | _, .bvShl a b, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvShr a b, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvAshr a b, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvEq a b, p, hp => by
    have := fr_optBvEq _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    exact this.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvUlt a b, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvSlt a b, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvSlice a _ _, p, hp => freeRefs_opt_sub a p (fr_optBvSlice _ _ _ p hp)
  | _, .bvCat a b, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub a p) (freeRefs_opt_sub b p)
  | _, .bvZext a _, p, hp => freeRefs_opt_sub a p (fr_optBvZext _ _ p hp)
  | _, .bvSext a _, p, hp => freeRefs_opt_sub a p (fr_optBvSext _ _ p hp)
  | _, .mux c a b, p, hp => by
    have := fr_optMux _ _ _ p hp; simp only [HExpr.freeRefs, List.mem_append] at this ⊢
    rcases this with (h | h) | h
    · exact Or.inl (Or.inl (freeRefs_opt_sub c p h))
    · exact Or.inl (Or.inr (freeRefs_opt_sub a p h))
    · exact Or.inr (freeRefs_opt_sub b p h)
  | _, .vecLit elems, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_flatMap] at hp ⊢
    rcases hp with ⟨i, hi, h⟩; exact ⟨i, hi, freeRefs_opt_sub (elems i) p h⟩
  | _, .vecGet v i, p, hp => freeRefs_opt_sub v p (fr_optVecGet _ i p hp)
  | _, .vecIdx _ v ix, p, hp => by
    simp only [HExpr.opt, HExpr.freeRefs, List.mem_append] at hp ⊢
    exact hp.imp (freeRefs_opt_sub v p) (freeRefs_opt_sub ix p)

/-! ## Environment facts -/

/-- Every `(type, name)` pair. -/
abbrev All : HType → String → Prop := fun _ _ => True

/-- Every signal outside the reserved `_cse_` namespace. -/
abbrev NC : HType → String → Prop := fun _ nm => ¬hasCsePrefix nm

theorem lookup_setVal_lookup (F : HEnv) (t : HType) (nm : String) (t2 : HType) (nm2 : String) :
    (F.setVal (t := t) nm (F.lookup t nm)).lookup t2 nm2 = F.lookup t2 nm2 := by
  by_cases h : nm2 = nm
  · subst h
    cases t <;> cases t2 <;>
      simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec] <;>
      (repeat (first | rfl | split)) <;> (try simp_all) <;> (intros; subst_vars; rfl)
  · exact lookup_setVal_ne F nm nm2 _ h

theorem evalWires_agree_all : ∀ (ws : List WireDecl) (F G : HEnv), Agree All F G →
    Agree All (evalWires F ws) (evalWires G ws)
  | [], _, _, h => h
  | w :: ws, F, G, h => by
    change Agree All (evalWires (F.setVal (t := w.ty) w.name (w.expr.eval F)) ws)
      (evalWires (G.setVal (t := w.ty) w.name (w.expr.eval G)) ws)
    rw [eval_congr w.expr (P := All) (fun _ _ => trivial) h]
    exact evalWires_agree_all ws _ _ (h.setVal _ _)

/-- Re-evaluating a hoisted table whose values are already consistent in `F` changes nothing. -/
theorem evalWires_self (F : HEnv) : ∀ (T : List WireDecl),
    (∀ c ∈ T, F.lookup c.ty c.name = c.expr.eval F) → Agree All (evalWires F T) F
  | [], _ => fun _ _ _ => rfl
  | c :: T, h => by
    change Agree All (evalWires (F.setVal (t := c.ty) c.name (c.expr.eval F)) T) F
    have h1 : Agree All (F.setVal (t := c.ty) c.name (c.expr.eval F)) F := by
      intro t nm _
      rw [← h c List.mem_cons_self]
      exact lookup_setVal_lookup F c.ty c.name t nm
    exact (evalWires_agree_all T _ _ h1).trans
      (evalWires_self F T (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Evaluating only `_cse_`-named wires leaves every non-`_cse_` signal unchanged. -/
theorem evalWires_cse_names : ∀ (ws : List WireDecl), (∀ c ∈ ws, hasCsePrefix c.name) →
    ∀ F : HEnv, Agree NC (evalWires F ws) F
  | [], _, _ => fun _ _ _ => rfl
  | c :: ws, h, F => by
    change Agree NC (evalWires (F.setVal (t := c.ty) c.name (c.expr.eval F)) ws) F
    refine (evalWires_cse_names ws (fun x hx => h x (List.mem_cons_of_mem _ hx)) _).trans ?_
    intro t nm hnc
    exact lookup_setVal_ne F c.name nm _ (fun heq => hnc (heq ▸ h c List.mem_cons_self))

/-! ## The shared-table invariant -/

/-- A user signal is *frozen* w.r.t. the wires still to be processed if none of them writes it. -/
def Frozen (rest : List WireDecl) (nm : String) : Prop := ∀ w ∈ rest, w.name ≠ nm

/-- Invariant of the shared hoisting table `st` at a point of the wire sweep where `rest` remains:
    hoisted wires are `_cse_`-named, read only hoisted wires or frozen user signals, and their
    values in the actual sweep environment `F` equal their expressions evaluated in `F`. -/
def Inv (rest : List WireDecl) (F : HEnv) (st : CSEState) : Prop :=
  (∀ c ∈ st.wires, hasCsePrefix c.name) ∧
  (∀ c ∈ st.wires, exprSafeP (Frozen rest) st.wires c.expr) ∧
  (∀ c ∈ st.wires, F.lookup c.ty c.name = c.expr.eval F)

theorem exprSafeP_mono_pred {P Q : String → Prop} (hPQ : ∀ nm, P nm → Q nm)
    {ws : List WireDecl} {t : HType} {e : HExpr t} (h : exprSafeP P ws e) : exprSafeP Q ws e := by
  intro p hp
  rcases h p hp with ⟨h1, h2⟩ | h3
  · exact Or.inl ⟨h1, hPQ _ h2⟩
  · exact Or.inr h3

theorem stateGoodP_mono_pred {P Q : String → Prop} (hPQ : ∀ nm, P nm → Q nm)
    {F : HEnv} {st : CSEState} (h : stateGoodP P F st) : stateGoodP Q F st :=
  ⟨h.1, fun c hc => exprSafeP_mono_pred hPQ (h.2.1 c hc), h.2.2⟩

theorem Inv.stateGood {rest : List WireDecl} {F : HEnv} {st : CSEState} (h : Inv rest F st) :
    stateGoodP (Frozen rest) F st := by
  have hA := evalWires_self F st.wires h.2.2
  refine ⟨h.1, h.2.1, fun c hc => ?_⟩
  rw [hA c.ty c.name trivial, h.2.2 c hc]
  exact eval_congr c.expr (P := All) (fun _ _ => trivial) hA.symm

theorem cseWireDecl_step (w : WireDecl) (rest : List WireDecl) (F E : HEnv) (st : CSEState)
    (hInv : Inv (w :: rest) F st) (hAg : Agree NC F E)
    (hTSw : ∀ w' ∈ w :: rest, ∀ ty, (w'.name, ty) ∉ w.expr.freeRefs)
    (hName : ¬hasCsePrefix w.name) (hRefs : ∀ p ∈ w.expr.freeRefs, ¬hasCsePrefix p.1) :
    Inv rest (evalWires F ((cseWireDecl w).run st).1) ((cseWireDecl w).run st).2 ∧
    Agree NC (evalWires F ((cseWireDecl w).run st).1) (evalWires E [w]) ∧
    stateExt st ((cseWireDecl w).run st).2 := by
  have hSafe : exprSafeP (Frozen (w :: rest)) st.wires w.expr.opt := fun p hp =>
    Or.inl ⟨hRefs p (freeRefs_opt_sub _ p hp),
      fun w' hw' heq => hTSw w' hw' p.2 (by rw [heq]; exact freeRefs_opt_sub _ p hp)⟩
  have h := cseRewrite_sound F w.expr.opt st hInv.stateGood hSafe
  unfold cseWireDecl
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure] at h ⊢
  cases hr : (cseRewrite w.expr.opt) st with
  | mk e' st' =>
    rw [hr] at h
    dsimp only at h ⊢
    rcases h with ⟨hG', hExt, _, hEv⟩
    obtain ⟨extra, hw', hextra⟩ := hExt
    have hDrop : st'.wires.drop st.wires.length = extra := by rw [hw', List.drop_left]
    rw [hDrop, evalWires_append]
    let G := evalWires F extra
    change Inv rest (G.setVal (t := w.ty) w.name (e'.eval G)) st' ∧
      Agree NC (G.setVal (t := w.ty) w.name (e'.eval G)) (E.setVal (t := w.ty) w.name (w.expr.eval E)) ∧
      stateExt st st'
    have hSelf := evalWires_self F st.wires hInv.2.2
    have hGT : Agree All G (evalWires F st'.wires) := by
      rw [hw', evalWires_append]
      exact evalWires_agree_all extra _ _ hSelf.symm
    have hVal : e'.eval G = w.expr.eval E := by
      rw [eval_congr e' (P := All) (fun _ _ => trivial) hGT, hEv,
        eval_congr w.expr.opt (P := All) (fun _ _ => trivial) hSelf,
        LambdaHDL.Proofs.eval_opt F w.expr]
      exact eval_congr w.expr (P := NC) (fun p hp => hRefs p hp) hAg
    have hGF : Agree NC G F := evalWires_cse_names extra (fun c hc => (hextra c hc).1) F
    refine ⟨⟨hG'.1, fun c hc => exprSafeP_mono_pred ?_ (hG'.2.1 c hc), fun c hc => ?_⟩,
      ?_, ⟨extra, hw', hextra⟩⟩
    · intro nm hfr w0 hw0; exact hfr w0 (List.mem_cons_of_mem _ hw0)
    · have hcse := hG'.1 c hc
      have hne : c.name ≠ w.name := fun heq => hName (heq ▸ hcse)
      have hNotMem : ∀ ty, (w.name, ty) ∉ c.expr.freeRefs := by
        intro ty hmem
        rcases hG'.2.1 c hc (w.name, ty) hmem with ⟨_, hfr⟩ | ⟨c', hc', heq⟩
        · exact hfr w List.mem_cons_self rfl
        · have heq' : c'.name = w.name := heq; exact hName (heq' ▸ hG'.1 c' hc')
      rw [lookup_setVal_ne G w.name c.name _ hne,
        eval_setVal_of_not_mem G w.name _ c.expr hNotMem,
        hGT c.ty c.name trivial, hG'.2.2 c hc]
      exact eval_congr c.expr (P := All) (fun _ _ => trivial) hGT.symm
    · rw [hVal]; exact (hGF.trans hAg).setVal _ _

theorem cseWireList_sound : ∀ (ws : List WireDecl) (F E : HEnv) (st : CSEState),
    Inv ws F st → Agree NC F E → TopSorted ws → (∀ w ∈ ws, ¬hasCsePrefix w.name) →
    (∀ w ∈ ws, ∀ p ∈ w.expr.freeRefs, ¬hasCsePrefix p.1) →
    Inv [] (evalWires F ((cseWireList ws).run st).1) ((cseWireList ws).run st).2 ∧
    Agree NC (evalWires F ((cseWireList ws).run st).1) (evalWires E ws) ∧
    stateExt st ((cseWireList ws).run st).2
  | [], F, E, st, hInv, hAg, _, _, _ => by
    exact ⟨hInv, hAg, ⟨[], (List.append_nil st.wires).symm, by intro _ h; cases h⟩⟩
  | w :: rest, F, E, st, hInv, hAg, hTS, hWN, hWR => by
    have hStep := cseWireDecl_step w rest F E st hInv hAg hTS.1 (hWN w List.mem_cons_self)
      (hWR w List.mem_cons_self)
    simp only [cseWireList, StateT.run, bind, StateT.bind, pure, StateT.pure] at hStep ⊢
    cases hr : (cseWireDecl w) st with
    | mk out st1 =>
      rw [hr] at hStep
      dsimp only at hStep ⊢
      rcases hStep with ⟨hInv1, hAg1, hExt1⟩
      have hIH := cseWireList_sound rest (evalWires F out) (evalWires E [w]) st1 hInv1 hAg1 hTS.2
        (fun x hx => hWN x (List.mem_cons_of_mem _ hx)) (fun x hx => hWR x (List.mem_cons_of_mem _ hx))
      simp only [StateT.run] at hIH
      cases hr2 : (cseWireList rest) st1 with
      | mk out2 st2 =>
        rw [hr2] at hIH
        dsimp only at hIH ⊢
        rcases hIH with ⟨hInv2, hAg2, hExt2⟩
        rw [evalWires_append]
        exact ⟨hInv2, hAg2, stateExt_trans hExt1 hExt2⟩

/-! ## Whole-module theorem -/

/-- **Whole-module DAG CSE preservation (`stepModule_cseModule_eq`).**
    `DAG.cseModule m` has exactly the same `stepModule` behaviour as `m` (next registers, next
    memories and latches, next child states, and outputs), for any fuel, child lookup, state and
    inputs, provided:
    * `hTS`: the wire list is topologically sorted (`TopSorted`, implied by `Check.checkModule`
      acceptance via `DCE.checkModule_topSorted`);
    * `hWN`, `hWR`, `hOR`, `hNW`: no wire name, and no signal read by a wire, output, memory port,
      submodule input or rule, starts with the reserved `_cse_` prefix.
    Submodules and `syncBRAM`/`combLUT` memories are allowed. Assertions/covers are not part of
    `stepModule` and are untouched by `cseModule`. -/
theorem stepModule_cseModule_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv)
    (hTS : TopSorted m.wires)
    (hWN : ∀ w ∈ m.wires, ¬hasCsePrefix w.name)
    (hWR : ∀ w ∈ m.wires, ∀ p ∈ w.expr.freeRefs, ¬hasCsePrefix p.1)
    (hOR : ∀ o ∈ m.outputs, ∀ p ∈ o.expr.freeRefs, ¬hasCsePrefix p.1)
    (hNW : NonWireRefsIn NC m) :
    stepModule fuel lookupMod (cseModule m) st inEnv = stepModule fuel lookupMod m st inEnv := by
  unfold cseModule
  generalize cseInitNextId m = k
  dsimp only
  have hOR' : ∀ o ∈ m.outputs, ∀ p ∈ o.expr.opt.freeRefs, ¬hasCsePrefix p.1 :=
    fun o ho p hp => hOR o ho p (freeRefs_opt_sub _ p hp)
  have hInv0 : ∀ F : HEnv, Inv m.wires F ({ nextId := k } : CSEState) :=
    fun _ => by
      simp only [Inv]
      refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩ <;> simp at hc
  -- Unfold the stateful action into its two phases
  have hRun : (cseAction m).run { nextId := k } =
      (let r1 := (cseWireList m.wires).run { nextId := k }
       let r2 := (cseOutList m.outputs).run r1.2
       ((r1.1 ++ r2.2.wires.drop r1.2.wires.length, r2.1), r2.2)) := by
    simp only [cseAction, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure]
    rfl
  rw [hRun]
  dsimp only
  cases hr1 : (cseWireList m.wires).run { nextId := k } with
  | mk ew st1 =>
    cases hr2 : (cseOutList m.outputs).run st1 with
    | mk os' st2 =>
      dsimp only
      -- Facts about the output phase that do not depend on the environment
      have hW : ∀ F E, Agree NC F E →
          Inv [] (evalWires F ew) st1 ∧ Agree NC (evalWires F ew) (evalWires E m.wires) := by
        intro F E hAg
        have h := cseWireList_sound m.wires F E { nextId := k } (hInv0 F) hAg hTS hWN hWR
        rw [hr1] at h
        exact ⟨h.1, h.2.1⟩
      have hO : ∀ F : HEnv, Inv [] F st1 →
          stateGood F st2 ∧ stateExt st1 st2 ∧
          os'.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name (o.expr.eval (evalWires F st2.wires))) HEnv.empty =
          m.outputs.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name (o.expr.eval F)) HEnv.empty := by
        intro F hInv
        have hG : stateGood F st1 := stateGoodP_mono_pred (fun _ _ => trivial) hInv.stateGood
        have h := cseOutList_sound m.outputs F st1 hG hOR'
        rw [hr2] at h
        exact ⟨h.1, h.2.1, h.2.2 HEnv.empty⟩
      apply stepModule_congr NC NC fuel lookupMod m _ _ st inEnv hNW
      · intro e1 e2 hAg
        have ⟨hInv1, hAg1⟩ := hW e1 e2 hAg
        have ⟨hG2, ⟨extra, hw2, hextra⟩, _⟩ := hO _ hInv1
        have hDrop : st2.wires.drop st1.wires.length = extra := by rw [hw2, List.drop_left]
        rw [hDrop, evalWires_append]
        have hA := (evalWires_cse_names extra (fun c hc => (hextra c hc).1) _).trans hAg1
        exact ⟨hA, hA⟩
      · intro e1 e2 hAg
        have ⟨hInv1, hAg1⟩ := hW e1 e2 hAg
        have ⟨_, ⟨extra, hw2, _⟩, hFold⟩ := hO _ hInv1
        have hDrop : st2.wires.drop st1.wires.length = extra := by rw [hw2, List.drop_left]
        rw [hDrop, evalWires_append]
        -- the final read environment agrees (on everything) with re-evaluating the full table
        have hSelf := evalWires_self _ st1.wires hInv1.2.2
        have hFull : Agree All (evalWires (evalWires e1 ew) extra)
            (evalWires (evalWires e1 ew) st2.wires) := by
          rw [hw2, evalWires_append]
          exact evalWires_agree_all extra _ _ hSelf.symm
        rw [outFold_congr hFull os' (fun _ _ _ _ => trivial)]
        change os'.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name
          (o.expr.eval (evalWires (evalWires e1 ew) st2.wires))) HEnv.empty = _
        rw [hFold]
        exact outFold_congr hAg1 m.outputs hOR

/-! ## Executable form of the hypotheses -/

/-- No reference in `refs` uses the reserved `_cse_` prefix. -/
def cseFreeB (refs : List (String × HType)) : Bool := refs.all (fun p => !csePrefixB p.1)

/-- Executable check of every hypothesis of `stepModule_cseModule_eq`. -/
def cseModuleSafeB (m : HModule) : Bool :=
  Check.topSortedB m.wires &&
  m.wires.all (fun w => !csePrefixB w.name && cseFreeB w.expr.freeRefs) &&
  m.outputs.all (fun o => cseFreeB o.expr.freeRefs) &&
  m.mems.all (fun mem => cseFreeB (memRefs mem)) &&
  m.submods.all (fun sub => sub.inWires.all fun iw => cseFreeB iw.expr.freeRefs) &&
  m.rules.all (fun r => cseFreeB (ruleRefs r))

private theorem cseFreeB_sound {refs : List (String × HType)} (h : cseFreeB refs = true) :
    ∀ p ∈ refs, ¬hasCsePrefix p.1 := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact not_hasCsePrefix_of_csePrefixB this

/-- `stepModule_cseModule_eq` with its hypotheses discharged by the Boolean check
    `cseModuleSafeB m = true`. -/
theorem stepModule_cseModule_eq_of_safeB (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) (h : cseModuleSafeB m = true) :
    stepModule fuel lookupMod (cseModule m) st inEnv = stepModule fuel lookupMod m st inEnv := by
  simp only [cseModuleSafeB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hTS, hW⟩, hO⟩, hM⟩, hS⟩, hR⟩ := h
  apply stepModule_cseModule_eq fuel lookupMod m st inEnv ((topSortedB_iff _).mp hTS)
  · intro w hw
    have := (hW w hw).1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact not_hasCsePrefix_of_csePrefixB this
  · exact fun w hw => cseFreeB_sound (hW w hw).2
  · exact fun o ho => cseFreeB_sound (hO o ho)
  · exact ⟨fun mem hm => cseFreeB_sound (hM mem hm),
      fun sub hs iw hiw => cseFreeB_sound (hS sub hs iw hiw),
      fun r hr => cseFreeB_sound (hR r hr)⟩

end LambdaHDL.CSEModule
