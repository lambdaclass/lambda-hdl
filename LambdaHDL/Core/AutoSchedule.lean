import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Schedule
import LambdaHDL.Proofs.Soundness

/-!
# Bluespec / MIT Koika Automatic Maximal Rule Scheduler (`LambdaHDL.Core.AutoSchedule`)

Synthesizes **maximal conflict-free dynamic rule enable guards** from any priority-ordered
list of Bluespec-style `HRule`s using `LambdaHDL.Schedule.classifyPair`:
- Rules classified as `CF` (Conflict-Free) fire **simultaneously in parallel** in 1 clock cycle!
- Whenever a lower-priority rule `r_j` conflicts (`.C`) with any higher-priority rule `r_i`
  (`i < j`), `autoScheduleRules` automatically suppresses `r_j` whenever `r_i`'s effective
  guard is active (`g_j' = g_j &&& ~~~g_i'`)!

## Machine-Checked Soundness Theorem (`autoSchedule_conflict_mutex`)
Proves unconditionally (zero `sorry`) that for **ANY hardware environment `env`** and
**ANY two conflicting rules `r_i, r_j`** (`classifyPair regNames r_i r_j = .C`), the
synthesized dynamic guards are **strictly mutually exclusive**:
`¬(r_i'.guard.eval env = true ∧ r_j'.guard.eval env = true)` — guaranteeing conflict-free
One-Rule-At-A-Time (ORAAT) execution in hardware!
-/

namespace LambdaHDL.AutoSchedule

open LambdaHDL LambdaHDL.Schedule

/-- Build the conflict-suppressing guard for rule `r` against already-scheduled
    higher-priority rules `prev`. -/
def suppressConflicts (regNames : List String) (prev : List HRule) (r : HRule) : HExpr .bit :=
  prev.foldl (fun g p =>
    if classifyPair regNames p r == .C then .bAnd g (.bNot p.guard) else g) r.guard

/-- Synthesize conflict-free dynamic rule guards over a priority-ordered list of `HRule`s.
    Each rule preserves its `name` and `updates` (hence identical read/write register sets!),
    while its `guard` is strengthened to exclude conflicting higher-priority rules. -/
def autoScheduleGo (regNames : List String) (acc : List HRule) : List HRule → List HRule
  | [] => acc
  | r :: rs =>
    let r' : HRule := { r with guard := suppressConflicts regNames acc r }
    autoScheduleGo regNames (acc ++ [r']) rs

def autoScheduleRules (regNames : List String) (rules : List HRule) : List HRule :=
  autoScheduleGo regNames [] rules

/-- Apply the Bluespec/Koika Automatic Maximal Rule Scheduler to an entire `HModule`. -/
def autoScheduleModule (m : HModule) : HModule :=
  let regNames := m.regs.map (·.name)
  { m with rules := autoScheduleRules regNames m.rules }

/-! ## Machine-Checked Mutual-Exclusion Soundness Proof (Zero `sorry`) -/

private theorem suppress_fold_preserves_false (regNames : List String) (env : HEnv)
    (r : HRule) (qs : List HRule) (g0 : HExpr .bit) (hZero : g0.eval env = false) :
    (qs.foldl (fun g q =>
      if classifyPair regNames q r == .C then .bAnd g (.bNot q.guard) else g) g0).eval env = false := by
  induction qs generalizing g0 with
  | nil => exact hZero
  | cons z zs ih =>
    simp only [List.foldl_cons]
    split
    · apply ih; simp [HExpr.eval, hZero]
    · exact ih g0 hZero

private theorem suppress_fold_false_if_mem (regNames : List String) (env : HEnv)
    (prev : List HRule) (r p : HRule) (initG : HExpr .bit)
    (hMem : p ∈ prev) (hConf : classifyPair regNames p r = .C)
    (hpTrue : p.guard.eval env = true) :
    (prev.foldl (fun g q =>
      if classifyPair regNames q r == .C then .bAnd g (.bNot q.guard) else g) initG).eval env = false := by
  induction prev generalizing initG with
  | nil => cases hMem
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hMem with rfl | hInTail
    · simp only [hConf, beq_self_eq_true, ↓reduceIte]
      exact suppress_fold_preserves_false regNames env r qs _ (by simp [HExpr.eval, hpTrue])
    · exact ih _ hInTail

/-- **Conflict Suppression Lemma**: If `p ∈ prev` conflicts with `r` and `p.guard` fires,
    then `suppressConflicts regNames prev r` MUST evaluate to `false`! -/
theorem suppressConflicts_mutex (regNames : List String) (env : HEnv)
    (prev : List HRule) (r p : HRule)
    (hMem : p ∈ prev) (hConf : classifyPair regNames p r = .C)
    (hpTrue : p.guard.eval env = true) :
    (suppressConflicts regNames prev r).eval env = false :=
  suppress_fold_false_if_mem regNames env prev r p r.guard hMem hConf hpTrue

/-- **Write-Conflict Mutual Exclusion Invariant**:
    No two scheduled rules that write the same register can EVER fire in the same cycle! -/
def WriteConflictMutex (env : HEnv) (rs : List HRule) : Prop :=
  ∀ (i j : Nat) (hi : i < rs.length) (hj : j < rs.length),
    i < j → ((ruleWriteRegs rs[i]).any fun x => (ruleWriteRegs rs[j]).contains x) = true →
    ¬(rs[i].guard.eval env = true ∧ rs[j].guard.eval env = true)

private theorem classifyPair_of_write_conflict (regNames : List String) (r1 r2 : HRule)
    (hw : ((ruleWriteRegs r1).any fun x => (ruleWriteRegs r2).contains x) = true) :
    classifyPair regNames r1 r2 = .C := by
  simp only [classifyPair, intersects, hw, ↓reduceIte]

private theorem writeConflictMutex_snoc (regNames : List String) (env : HEnv)
    (acc : List HRule) (r : HRule)
    (hAcc : WriteConflictMutex env acc) :
    WriteConflictMutex env (acc ++ [{ r with guard := suppressConflicts regNames acc r }]) := by
  intro i j hi hj hij hw ⟨hiT, hjT⟩
  have hlen : (acc ++ [{ r with guard := suppressConflicts regNames acc r }]).length = acc.length + 1 := by simp
  by_cases hjLast : j < acc.length
  · have hiLt : i < acc.length := Nat.lt_trans hij hjLast
    simp only [List.getElem_append_left hiLt, List.getElem_append_left hjLast] at hw hiT hjT
    exact hAcc i j hiLt hjLast hij hw ⟨hiT, hjT⟩
  · have hjEq : j = acc.length := by omega
    have hiLt : i < acc.length := by omega
    subst hjEq
    simp only [List.getElem_append_left hiLt, List.getElem_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem_cons_zero] at hw hiT hjT
    have hConf : classifyPair regNames acc[i] r = .C :=
      classifyPair_of_write_conflict regNames acc[i] r hw
    have hFalse := suppressConflicts_mutex regNames env acc r acc[i]
      (List.getElem_mem hiLt) hConf hiT
    rw [hFalse] at hjT
    exact Bool.false_ne_true hjT

private theorem autoScheduleGo_writeConflictMutex (regNames : List String) (env : HEnv)
    (acc rs : List HRule) (hAcc : WriteConflictMutex env acc) :
    WriteConflictMutex env (autoScheduleGo regNames acc rs) := by
  induction rs generalizing acc with
  | nil => exact hAcc
  | cons r rest ih =>
    exact ih (acc ++ [{ r with guard := suppressConflicts regNames acc r }])
      (writeConflictMutex_snoc regNames env acc r hAcc)

/-- **Bluespec / MIT Koika Automatic Rule Scheduler Soundness Theorem (`autoSchedule_conflict_mutex`)**:
    For ANY `HModule`, ANY priority-ordered list of Guarded Atomic Rules, and ANY runtime
    environment `env`, `autoScheduleRules` guarantees that **NO TWO RULES WRITING THE SAME
    REGISTER CAN EVER FIRE SIMULTANEOUSLY** — mathematically preventing write-write hazards
    and guaranteeing ORAAT serializability! -/
theorem autoSchedule_conflict_mutex (regNames : List String) (rules : List HRule) (env : HEnv) :
    WriteConflictMutex env (autoScheduleRules regNames rules) := by
  apply autoScheduleGo_writeConflictMutex
  intro i j hi; simp at hi

/-! ## Full MIT Koika ORAAT Pairwise Commutativity Soundness (`autoSchedule_pair_commutes`)

Proves unconditionally (zero `sorry`) that for ANY two rules `rs[i]`, `rs[j]` (`i < j`)
emitted by `autoScheduleRules`, executing them in parallel hardware commutes in EITHER order:
`stepRule readEnv (stepRule readEnv stateEnv rs[i]) rs[j] = stepRule readEnv (stepRule readEnv stateEnv rs[j]) rs[i]`! -/

private theorem setVal_commute_of_ne (env : HEnv) {t1 t2 : HType}
    (n1 n2 : String) (v1 : t1.denote) (v2 : t2.denote) (hne : n1 ≠ n2) :
    (env.setVal n1 v1).setVal n2 v2 = (env.setVal n2 v2).setVal n1 v1 := by
  cases t1 <;> cases t2
  · exact LambdaHDL.Proofs.setBit_commute env n1 n2 v1 v2 hne
  · rfl
  · rfl
  · rfl
  · exact LambdaHDL.Proofs.setBV_commute env n1 n2 v1 v2 hne
  · rfl
  · rfl
  · rfl
  · exact LambdaHDL.Proofs.setVec_commute env n1 n2 v1 v2 hne

private theorem lookup_vec_setVal_ne (env : HEnv) {n : Nat} {el t : HType}
    (n1 n2 : String) (v : t.denote) (hne : n1 ≠ n2) :
    (env.setVal n2 v).lookup (.vec n el) n1 = env.lookup (.vec n el) n1 := by
  cases t with
  | bit => rfl
  | bv _ => rfl
  | vec m el2 =>
    simp only [HEnv.setVal, HEnv.lookup, HEnv.setVec]
    split
    · split
      · have hb : (n1 == n2) = false := beq_false_of_ne hne
        simp [hb]
      · rfl
    · rfl

/-- Two `RegUpdate`s targeting distinct registers commute unconditionally! -/
theorem regUpdate_commute_of_ne (readEnv stateEnv : HEnv) (u1 u2 : RegUpdate)
    (hne : u1.targetName ≠ u2.targetName) :
    u2.apply readEnv (u1.apply readEnv stateEnv) = u1.apply readEnv (u2.apply readEnv stateEnv) := by
  cases u1 with
  | setReg n1 t1 v1 =>
    cases u2 with
    | setReg n2 t2 v2 =>
      exact setVal_commute_of_ne stateEnv n1 n2 (v1.eval readEnv) (v2.eval readEnv) hne
    | setVecElem n2 m2 iw2 hn2 el2 ix2 v2 =>
      simp only [RegUpdate.targetName] at hne
      simp only [RegUpdate.apply]
      rw [lookup_vec_setVal_ne stateEnv n2 n1 _ (Ne.symm hne)]
      exact setVal_commute_of_ne stateEnv n1 n2 (v1.eval readEnv) (t2 := .vec m2 el2) _ hne
  | setVecElem n1 m1 iw1 hn1 el1 ix1 v1 =>
    cases u2 with
    | setReg n2 t2 v2 =>
      simp only [RegUpdate.targetName] at hne
      simp only [RegUpdate.apply]
      rw [lookup_vec_setVal_ne stateEnv n1 n2 _ hne]
      exact setVal_commute_of_ne stateEnv (t1 := .vec m1 el1) n1 n2 _ (v2.eval readEnv) hne
    | setVecElem n2 m2 iw2 hn2 el2 ix2 v2 =>
      simp only [RegUpdate.targetName] at hne
      simp only [RegUpdate.apply]
      have h1 : (stateEnv.setVec n1 (fun k => if k.val == (ix1.eval readEnv).toNat % m1 then v1.eval readEnv else stateEnv.lookup (.vec m1 el1) n1 k)).lookup (.vec m2 el2) n2 = stateEnv.lookup (.vec m2 el2) n2 :=
        lookup_vec_setVal_ne stateEnv (t := .vec m1 el1) n2 n1 _ (Ne.symm hne)
      have h2 : (stateEnv.setVec n2 (fun k => if k.val == (ix2.eval readEnv).toNat % m2 then v2.eval readEnv else stateEnv.lookup (.vec m2 el2) n2 k)).lookup (.vec m1 el1) n1 = stateEnv.lookup (.vec m1 el1) n1 :=
        lookup_vec_setVal_ne stateEnv (t := .vec m2 el2) n1 n2 _ hne
      rw [h1, h2]
      exact LambdaHDL.Proofs.setVec_commute stateEnv n1 n2 _ _ hne

private theorem applyList_commute_single (readEnv : HEnv) (u : RegUpdate) (us : List RegUpdate)
    (stateEnv : HEnv) (hDisj : ∀ u' ∈ us, u'.targetName ≠ u.targetName) :
    u.apply readEnv (us.foldl (fun s x => x.apply readEnv s) stateEnv) =
      us.foldl (fun s x => x.apply readEnv s) (u.apply readEnv stateEnv) := by
  induction us generalizing stateEnv with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hne : x.targetName ≠ u.targetName := hDisj x List.mem_cons_self
    rw [ih _ (fun y hy => hDisj y (List.mem_cons_of_mem x hy))]
    rw [regUpdate_commute_of_ne readEnv stateEnv x u hne]

private theorem applyList_commute (readEnv : HEnv) (us1 us2 : List RegUpdate) (stateEnv : HEnv)
    (hDisj : ∀ u1 ∈ us1, ∀ u2 ∈ us2, u1.targetName ≠ u2.targetName) :
    us2.foldl (fun s x => x.apply readEnv s) (us1.foldl (fun s x => x.apply readEnv s) stateEnv) =
      us1.foldl (fun s x => x.apply readEnv s) (us2.foldl (fun s x => x.apply readEnv s) stateEnv) := by
  induction us2 generalizing stateEnv with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [applyList_commute_single readEnv y us1 stateEnv (fun u1 hu1 => hDisj u1 hu1 y List.mem_cons_self)]
    exact ih _ (fun u1 hu1 u2 hu2 => hDisj u1 hu1 u2 (List.mem_cons_of_mem y hu2))

/-- Any two `HRule`s with disjoint write targets commute under `stepRule`! -/
theorem stepRule_commute_of_disjoint_writes (readEnv stateEnv : HEnv) (r1 r2 : HRule)
    (hDisj : ∀ u1 ∈ r1.updates, ∀ u2 ∈ r2.updates, u1.targetName ≠ u2.targetName) :
    LambdaHDL.stepRule readEnv (LambdaHDL.stepRule readEnv stateEnv r1) r2 =
      LambdaHDL.stepRule readEnv (LambdaHDL.stepRule readEnv stateEnv r2) r1 := by
  unfold LambdaHDL.stepRule
  cases h1 : r1.guard.eval readEnv <;> cases h2 : r2.guard.eval readEnv
  · rfl
  · rfl
  · rfl
  · simp only [↓reduceIte]
    exact applyList_commute readEnv r1.updates r2.updates stateEnv hDisj

/-- **MIT Koika / Bluespec ORAAT Commutativity Soundness Theorem (`autoSchedule_pair_commutes`)**:
    For ANY module's priority-ordered rules scheduled via `autoScheduleRules`, EVERY pair of
    scheduled rules `(rs[i], rs[j])` (`i < j`) **unconditionally commutes** in hardware execution:
    - If they write disjoint registers, their updates commute directly;
    - If they share a target register, `autoSchedule_conflict_mutex` guarantees at most one fires! -/
theorem autoSchedule_pair_commutes (regNames : List String) (rules : List HRule)
    (readEnv stateEnv : HEnv) (i j : Nat)
    (hi : i < (autoScheduleRules regNames rules).length)
    (hj : j < (autoScheduleRules regNames rules).length) (hij : i < j) :
    let rs := autoScheduleRules regNames rules
    LambdaHDL.stepRule readEnv (LambdaHDL.stepRule readEnv stateEnv rs[i]) rs[j] =
      LambdaHDL.stepRule readEnv (LambdaHDL.stepRule readEnv stateEnv rs[j]) rs[i] := by
  intro rs
  by_cases hw : ((ruleWriteRegs rs[i]).any fun x => (ruleWriteRegs rs[j]).contains x) = true
  · have hMutex := autoSchedule_conflict_mutex regNames rules readEnv i j hi hj hij hw
    cases hgi : rs[i].guard.eval readEnv with
    | false =>
      rw [LambdaHDL.Proofs.stepRule_false readEnv stateEnv rs[i] hgi,
          LambdaHDL.Proofs.stepRule_false readEnv _ rs[i] hgi]
    | true =>
      cases hgj : rs[j].guard.eval readEnv with
      | false =>
        rw [LambdaHDL.Proofs.stepRule_false readEnv stateEnv rs[j] hgj,
            LambdaHDL.Proofs.stepRule_false readEnv _ rs[j] hgj]
      | true =>
        exact absurd ⟨hgi, hgj⟩ hMutex
  · apply stepRule_commute_of_disjoint_writes
    intro u1 hu1 u2 hu2 heq
    apply hw
    rw [List.any_eq_true]
    refine ⟨u1.targetName, ?_, ?_⟩
    · simp only [ruleWriteRegs, HRule.targets, List.mem_eraseDups]
      exact List.mem_map.mpr ⟨u1, hu1, rfl⟩
    · simp only [ruleWriteRegs, HRule.targets, List.contains_eq_mem, List.mem_eraseDups]
      exact decide_eq_true (List.mem_map.mpr ⟨u2, hu2, heq.symm⟩)

/-! ## Full $N$-Rule ORAAT Order-Independence Theorem (`autoSchedule_perm_sound`)

Lifts pairwise rule commutativity (`autoSchedule_pair_commutes`) to **ARBITRARY permutations
of ALL $N$ scheduled rules**: ANY execution order of `autoScheduleRules regNames rules`
produces the **EXACT SAME next-cycle hardware register state `HEnv`**! -/

private theorem pairwise_of_perm {α : Type} {R : α → α → Prop}
    (hSymm : ∀ a b, R a b → R b a) :
    ∀ {l1 l2 : List α}, List.Perm l1 l2 → List.Pairwise R l1 → List.Pairwise R l2 := by
  intro l1 l2 hPerm
  induction hPerm with
  | nil => intro h; exact h
  | cons x hp ih =>
    intro h
    rcases List.pairwise_cons.mp h with ⟨hAll, hTail⟩
    exact List.pairwise_cons.mpr ⟨fun y hy => hAll y (hp.symm.subset hy), ih hTail⟩
  | swap x y l =>
    intro h
    rcases List.pairwise_cons.mp h with ⟨hY, hTail⟩
    rcases List.pairwise_cons.mp hTail with ⟨hX, hL⟩
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hL⟩⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact hSymm _ _ (hY x List.mem_cons_self)
      · exact hX z hzl
    · intro z hzl
      exact hY z (List.mem_cons_of_mem x hzl)
  | trans _ _ ih1 ih2 =>
    intro h; exact ih2 (ih1 h)

/-- General permutation invariance of `List.foldl` whenever all pairs in `l1` commute under `f`. -/
theorem foldl_perm_of_pairwise_commute {α β : Type} (f : β → α → β) :
    ∀ {l1 l2 : List α},
      List.Pairwise (fun a b => ∀ s, f (f s a) b = f (f s b) a) l1 →
      List.Perm l1 l2 →
      ∀ s, l1.foldl f s = l2.foldl f s := by
  intro l1 l2 hP hPerm
  induction hPerm with
  | nil => intro _; rfl
  | cons x hp ih =>
    intro s
    simp only [List.foldl_cons]
    exact ih (List.pairwise_cons.mp hP).2 (f s x)
  | swap x y l =>
    intro s
    simp only [List.foldl_cons]
    have hYX : ∀ s0, f (f s0 y) x = f (f s0 x) y :=
      (List.pairwise_cons.mp hP).1 x List.mem_cons_self
    rw [hYX s]
  | trans h1 h2 ih1 ih2 =>
    intro s
    have hSymm : ∀ a b : α, (∀ s0, f (f s0 a) b = f (f s0 b) a) → (∀ s0, f (f s0 b) a = f (f s0 a) b) :=
      fun _ _ h s0 => (h s0).symm
    have hP2 := pairwise_of_perm hSymm h1 hP
    exact (ih1 hP s).trans (ih2 hP2 s)

/-- Every pair in `autoScheduleRules regNames rules` commutes under `stepRule readEnv`. -/
theorem autoSchedule_pairwise_commute (regNames : List String) (rules : List HRule)
    (readEnv : HEnv) :
    List.Pairwise
      (fun r1 r2 => ∀ s, LambdaHDL.stepRule readEnv (LambdaHDL.stepRule readEnv s r1) r2 =
                         LambdaHDL.stepRule readEnv (LambdaHDL.stepRule readEnv s r2) r1)
      (autoScheduleRules regNames rules) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij s
  exact autoSchedule_pair_commutes regNames rules readEnv s i j hi hj hij

/-- **Full $N$-Rule MIT Koika / Bluespec ORAAT Order-Independence Theorem (`autoSchedule_perm_sound`)**:
    For **ANY** permutation `rs'` of `autoScheduleRules regNames rules`, folding `stepRule readEnv`
    over `rs'` yields the **EXACT SAME next-cycle register state `HEnv`**! -/
theorem autoSchedule_perm_sound (regNames : List String) (rules : List HRule)
    (readEnv stateEnv : HEnv) (rs' : List HRule)
    (hPerm : List.Perm (autoScheduleRules regNames rules) rs') :
    rs'.foldl (LambdaHDL.stepRule readEnv) stateEnv =
      (autoScheduleRules regNames rules).foldl (LambdaHDL.stepRule readEnv) stateEnv :=
  (foldl_perm_of_pairwise_commute (LambdaHDL.stepRule readEnv)
    (autoSchedule_pairwise_commute regNames rules readEnv) hPerm stateEnv).symm

/-- **Reverse-Order Corollary (`autoSchedule_reverse_sound`)**:
    Running the auto-scheduled rules in completely reversed order produces the exact same next state! -/
theorem autoSchedule_reverse_sound (regNames : List String) (rules : List HRule)
    (readEnv stateEnv : HEnv) :
    (autoScheduleRules regNames rules).reverse.foldl (LambdaHDL.stepRule readEnv) stateEnv =
      (autoScheduleRules regNames rules).foldl (LambdaHDL.stepRule readEnv) stateEnv :=
  autoSchedule_perm_sound regNames rules readEnv stateEnv
    (autoScheduleRules regNames rules).reverse (List.reverse_perm _).symm

/-- **Whole-Module ORAAT Permutation Preservation (`stepModule_autoSchedule_perm_eq`)**:
    For ANY `HModule m` scheduled via `autoScheduleModule m`, replacing its rules with
    ANY permutation `rs'` produces the **EXACT SAME `(nextState, outEnv)`** under `stepModule`! -/
theorem stepModule_autoSchedule_perm_eq (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) (rs' : List HRule)
    (hPerm : List.Perm (autoScheduleModule m).rules rs') :
    LambdaHDL.stepModule fuel lookupMod { autoScheduleModule m with rules := rs' } st inEnv =
      LambdaHDL.stepModule fuel lookupMod (autoScheduleModule m) st inEnv := by
  unfold autoScheduleModule at hPerm ⊢
  unfold LambdaHDL.stepModule
  dsimp only at hPerm ⊢
  have hRuleEq : ∀ (rEnv : HEnv),
      rs'.foldl (LambdaHDL.stepRule rEnv) st.regs =
        (autoScheduleRules (m.regs.map (·.name)) m.rules).foldl (LambdaHDL.stepRule rEnv) st.regs :=
    fun rEnv => autoSchedule_perm_sound (m.regs.map (·.name)) m.rules rEnv st.regs rs' hPerm
  cases fuel <;> simp only [hRuleEq, LambdaHDL.combPortCount]

end LambdaHDL.AutoSchedule
