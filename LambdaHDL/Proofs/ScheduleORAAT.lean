import LambdaHDL.Core.AutoSchedule
import LambdaHDL.Proofs.StepCongr

/-!
# Relating `autoScheduleModule m` to `m` (`autoSchedule_fires_iff`, `autoSchedule_oraat`)

Two facts about the rule scheduler, beyond conflict-freedom and order independence:

1. **Exact firing condition (maximality w.r.t. the suppression rule).** The `j`-th scheduled rule
   keeps the name and updates of `m`'s `j`-th rule, and in any environment it fires iff the
   original rule's guard holds and no earlier *scheduled* rule `i < j` that `classifyPair`
   marks as conflicting (`.C`) with it fires. So a rule is only ever disabled because a
   higher-priority conflicting rule actually fires.

2. **One-rule-at-a-time (ORAAT) reading of a cycle.** Let `R` be the cycle's combinational read
   environment. If the rules that fire this cycle can be listed in an `order` in which no rule
   reads a register (directly, by name) that an earlier rule in `order` writes, then the
   scheduled parallel update equals executing exactly those rules one at a time in `order`,
   where each rule reads register values from the state left by its predecessors (every other
   signal from `R`), and each rule's guard is still true at its turn.

What is *not* claimed: that such an `order` always exists (it need not, e.g. for a cycle of
read-after-write dependencies between non-conflicting rules), or that the schedule is maximal in
any stronger sense than (1). Wires are treated as part of `R`: a rule reading a wire computed
from a register sees the start-of-cycle value in both readings.
-/

namespace LambdaHDL.ScheduleORAAT

open LambdaHDL LambdaHDL.Schedule LambdaHDL.AutoSchedule LambdaHDL.StepCongr

/-! ## Structure of the scheduled rule list -/

private theorem suppress_fold_eval (regNames : List String) (env : HEnv) (r : HRule) :
    ∀ (prev : List HRule) (g0 : HExpr .bit),
    (prev.foldl (fun g p =>
      if classifyPair regNames p r == .C then .bAnd g (.bNot p.guard) else g) g0).eval env =
    (g0.eval env && prev.all (fun p => !(classifyPair regNames p r == .C) || !p.guard.eval env))
  | [], g0 => by simp
  | p :: ps, g0 => by
    simp only [List.foldl_cons, List.all_cons]
    rw [suppress_fold_eval regNames env r ps]
    split
    · rename_i h; simp [HExpr.eval, h, Bool.and_assoc]
    · rename_i h; simp [h]

theorem suppressConflicts_eval (regNames : List String) (env : HEnv) (prev : List HRule) (r : HRule) :
    (suppressConflicts regNames prev r).eval env =
      (r.guard.eval env && prev.all (fun p => !(classifyPair regNames p r == .C) || !p.guard.eval env)) :=
  suppress_fold_eval regNames env r prev r.guard

private theorem autoScheduleGo_spec (regNames : List String) :
    ∀ (rs acc : List HRule), ∃ tail : List HRule,
      autoScheduleGo regNames acc rs = acc ++ tail ∧ tail.length = rs.length ∧
      ∀ (j : Nat) (hj : j < tail.length) (hj' : j < rs.length),
        tail[j] = { rs[j] with guard := suppressConflicts regNames (acc ++ tail.take j) rs[j] }
  | [], acc => ⟨[], by simp [autoScheduleGo], rfl, fun _ hj => by simp at hj⟩
  | r :: rs, acc => by
    obtain ⟨tail', hEq, hLen, hIdx⟩ :=
      autoScheduleGo_spec regNames rs (acc ++ [{ r with guard := suppressConflicts regNames acc r }])
    refine ⟨{ r with guard := suppressConflicts regNames acc r } :: tail', ?_, ?_, ?_⟩
    · simp only [autoScheduleGo]; rw [hEq]; simp
    · simp [hLen]
    · intro j hj hj'
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.take_succ_cons]
        rw [hIdx j (by simpa using hj) (by simpa using hj')]
        simp

theorem autoScheduleRules_length (regNames : List String) (rules : List HRule) :
    (autoScheduleRules regNames rules).length = rules.length := by
  obtain ⟨tail, hEq, hLen, _⟩ := autoScheduleGo_spec regNames rules []
  unfold autoScheduleRules; rw [hEq]; simpa using hLen

/-- The `j`-th scheduled rule is `m`'s `j`-th rule with its guard strengthened by
    `suppressConflicts` against the already-scheduled rules before it. -/
theorem autoScheduleRules_getElem (regNames : List String) (rules : List HRule) (j : Nat)
    (hj : j < (autoScheduleRules regNames rules).length) :
    (autoScheduleRules regNames rules)[j] =
      { rules[j]'(autoScheduleRules_length regNames rules ▸ hj) with
        guard := suppressConflicts regNames ((autoScheduleRules regNames rules).take j)
          (rules[j]'(autoScheduleRules_length regNames rules ▸ hj)) } := by
  obtain ⟨tail, hEq, hLen, hIdx⟩ := autoScheduleGo_spec regNames rules []
  have hRs : autoScheduleRules regNames rules = tail := by
    unfold autoScheduleRules; rw [hEq]; simp
  simp only [hRs] at hj ⊢
  have := hIdx j hj (hLen ▸ hj)
  simpa using this

/-- **Exact firing condition of the scheduler (`autoSchedule_fires_iff`).**
    In every environment, the `j`-th scheduled rule fires iff `m`'s `j`-th rule's own guard
    holds and no earlier scheduled rule that conflicts with it (`classifyPair = .C`) fires.
    Its name and updates are unchanged. -/
theorem autoSchedule_fires_iff (regNames : List String) (rules : List HRule) (env : HEnv)
    (j : Nat) (hj : j < rules.length) :
    let rs := autoScheduleRules regNames rules
    have hj' : j < rs.length := (autoScheduleRules_length regNames rules).symm ▸ hj
    rs[j].name = rules[j].name ∧ rs[j].updates = rules[j].updates ∧
    (rs[j].guard.eval env = true ↔
      (rules[j].guard.eval env = true ∧
        ∀ (i : Nat) (hi : i < j), classifyPair regNames (rs[i]'(Nat.lt_trans hi hj')) rules[j] = .C →
          (rs[i]'(Nat.lt_trans hi hj')).guard.eval env = false)) := by
  intro rs hj'
  have hG := autoScheduleRules_getElem regNames rules j hj'
  refine ⟨by rw [hG], by rw [hG], ?_⟩
  rw [hG]
  simp only
  rw [suppressConflicts_eval, Bool.and_eq_true, List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi hc
    have hmem : rs[i]'(Nat.lt_trans hi hj') ∈ rs.take j := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    have := h _ hmem
    simp only [hc, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_eq_eq_not,
      Bool.not_true] at this
    exact this
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_take] at hi
    have hij : i < j := by omega
    simp only [List.getElem_take]
    by_cases hc : classifyPair regNames (rs[i]'(Nat.lt_trans hij hj')) rules[j] = .C
    · rw [h i hij hc]; simp
    · rw [Bool.or_eq_true]; left; simpa [rs] using hc

/-! ## One-rule-at-a-time execution -/

/-- Environment that reads registers (names in `regNames`) from the sequential state `s` and
    every other signal from the cycle's combinational environment `R`. -/
def overlayRegs (regNames : List String) (R s : HEnv) : HEnv :=
  { bits := fun k => if regNames.contains k then s.bits k else R.bits k
    bvs  := fun w k => if regNames.contains k then s.bvs w k else R.bvs w k
    vecs := fun n el k => if regNames.contains k then s.vecs n el k else R.vecs n el k }

theorem overlayRegs_lookup (regNames : List String) (R s : HEnv) (t : HType) (nm : String) :
    (overlayRegs regNames R s).lookup t nm =
      if regNames.contains nm then s.lookup t nm else R.lookup t nm := by
  cases t <;> simp only [overlayRegs, HEnv.lookup] <;> split <;> rfl

/-- One-rule-at-a-time execution of `rs`: each rule's guard and updates read registers from the
    state left by the previous rules, and all other signals from `R`. -/
def oraat (regNames : List String) (R : HEnv) (rs : List HRule) (s0 : HEnv) : HEnv :=
  rs.foldl (fun s r => stepRule (overlayRegs regNames R s) s r) s0

/-- Every rule of `rs` is enabled at its turn of the one-rule-at-a-time execution. -/
def OraatAllFire (regNames : List String) (R : HEnv) : List HRule → HEnv → Prop
  | [], _ => True
  | r :: rs, s => r.guard.eval (overlayRegs regNames R s) = true ∧
      OraatAllFire regNames R rs (stepRule (overlayRegs regNames R s) s r)

/-- No rule reads (by name) a register written by a rule before it. -/
def NoRegRAW (regNames : List String) (rs : List HRule) : Prop :=
  rs.Pairwise (fun r1 r2 => ∀ p ∈ ruleRefs r2, p.1 ∈ regNames → p.1 ∉ r1.targets)

private theorem regUpdate_apply_lookup_ne (R s : HEnv) (u : RegUpdate) (t : HType) (nm : String)
    (h : nm ≠ u.targetName) : (u.apply R s).lookup t nm = s.lookup t nm := by
  cases u with
  | setReg n ty v => exact lookup_setVal_ne s n nm _ h
  | setVecElem n len iw hn el ix v => exact lookup_setVal_ne (t1 := .vec len el) s n nm _ h

private theorem stepRule_lookup_ne (R s : HEnv) (r : HRule) (t : HType) (nm : String)
    (h : nm ∉ r.targets) : (stepRule R s r).lookup t nm = s.lookup t nm := by
  unfold stepRule
  split
  · have hU : ∀ u ∈ r.updates, nm ≠ u.targetName := fun u hu heq =>
      h (List.mem_map.mpr ⟨u, hu, heq.symm⟩)
    clear h
    generalize r.updates = us at hU ⊢
    induction us generalizing s with
    | nil => rfl
    | cons u us ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun x hx => hU x (List.mem_cons_of_mem _ hx))]
      exact regUpdate_apply_lookup_ne R s u t nm (hU u List.mem_cons_self)
  · rfl

private theorem oraat_eq_parallel_aux (regNames : List String) (R : HEnv) :
    ∀ (rs : List HRule) (s : HEnv), NoRegRAW regNames rs →
      (∀ r ∈ rs, ∀ p ∈ ruleRefs r, p.1 ∈ regNames → R.lookup p.2 p.1 = s.lookup p.2 p.1) →
      oraat regNames R rs s = rs.foldl (stepRule R) s ∧
      (rs.all (fun r => r.guard.eval R) = true → OraatAllFire regNames R rs s)
  | [], _, _, _ => ⟨rfl, fun _ => trivial⟩
  | r :: rs, s, hRAW, hRd => by
    have hAg : Agree (fun t nm => (nm, t) ∈ ruleRefs r) (overlayRegs regNames R s) R := by
      intro t nm hp
      rw [overlayRegs_lookup]
      split
      · rename_i hc
        exact (hRd r List.mem_cons_self (nm, t) hp (List.contains_iff_mem.mp hc)).symm
      · rfl
    have hStep : stepRule (overlayRegs regNames R s) s r = stepRule R s r :=
      stepRule_congr hAg r (fun p hp => hp) s
    have hGuard : r.guard.eval (overlayRegs regNames R s) = r.guard.eval R :=
      eval_congr r.guard (fun p hp => List.mem_append_left _ hp) hAg
    have hRAW' := List.pairwise_cons.mp hRAW
    have hRd' : ∀ r2 ∈ rs, ∀ p ∈ ruleRefs r2, p.1 ∈ regNames →
        R.lookup p.2 p.1 = (stepRule R s r).lookup p.2 p.1 := by
      intro r2 hr2 p hp hreg
      rw [stepRule_lookup_ne R s r p.2 p.1 (hRAW'.1 r2 hr2 p hp hreg)]
      exact hRd r2 (List.mem_cons_of_mem _ hr2) p hp hreg
    have ih := oraat_eq_parallel_aux regNames R rs (stepRule R s r) hRAW'.2 hRd'
    refine ⟨?_, ?_⟩
    · show oraat regNames R rs (stepRule (overlayRegs regNames R s) s r) = _
      rw [hStep]; exact ih.1
    · intro hAll
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      refine ⟨hGuard ▸ hAll.1, ?_⟩
      rw [hStep]; exact ih.2 hAll.2

/-- ORAAT and parallel execution coincide on rule lists with no register read-after-write. -/
theorem oraat_eq_parallel (regNames : List String) (R s0 : HEnv) (rs : List HRule)
    (hRegs : ∀ (t : HType), ∀ nm ∈ regNames, R.lookup t nm = s0.lookup t nm)
    (hRAW : NoRegRAW regNames rs) :
    oraat regNames R rs s0 = rs.foldl (stepRule R) s0 :=
  (oraat_eq_parallel_aux regNames R rs s0 hRAW (fun _ _ p _ hreg => hRegs p.2 p.1 hreg)).1

private theorem foldl_stepRule_filter (R : HEnv) :
    ∀ (rs : List HRule) (s : HEnv),
      rs.foldl (stepRule R) s = (rs.filter (fun r => r.guard.eval R)).foldl (stepRule R) s
  | [], _ => rfl
  | r :: rs, s => by
    simp only [List.foldl_cons, List.filter_cons]
    cases hg : r.guard.eval R with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [LambdaHDL.Proofs.stepRule_false R s r hg]
      exact foldl_stepRule_filter R rs s
    | true =>
      simp only [↓reduceIte, List.foldl_cons]
      exact foldl_stepRule_filter R rs _

/-- **ORAAT reading of a scheduled cycle (`autoSchedule_oraat`).**
    Let `R` agree with the start-of-cycle register state `s0` on every register name. Let `order`
    be any ordering of the scheduled rules that fire in `R`, such that no rule in `order` reads a
    register written by an earlier rule in `order`. Then the parallel update performed by
    `stepModule` for the scheduled rules equals the one-rule-at-a-time execution of `order`, and
    every rule in `order` is enabled at its turn of that execution. -/
theorem autoSchedule_oraat (regNames : List String) (rules : List HRule) (R s0 : HEnv)
    (order : List HRule)
    (hPerm : ((autoScheduleRules regNames rules).filter (fun r => r.guard.eval R)).Perm order)
    (hRegs : ∀ (t : HType), ∀ nm ∈ regNames, R.lookup t nm = s0.lookup t nm)
    (hRAW : NoRegRAW regNames order) :
    (autoScheduleRules regNames rules).foldl (stepRule R) s0 = oraat regNames R order s0 ∧
    OraatAllFire regNames R order s0 := by
  have hPw := (autoSchedule_pairwise_commute regNames rules R).sublist
    (List.filter_sublist (p := fun r => r.guard.eval R))
  have hPar : (autoScheduleRules regNames rules).foldl (stepRule R) s0 = order.foldl (stepRule R) s0 := by
    rw [foldl_stepRule_filter]
    exact foldl_perm_of_pairwise_commute (stepRule R) hPw hPerm s0
  have hAux := oraat_eq_parallel_aux regNames R order s0 hRAW (fun _ _ p _ hreg => hRegs p.2 p.1 hreg)
  refine ⟨hPar.trans hAux.1.symm, hAux.2 ?_⟩
  rw [List.all_eq_true]
  intro r hr
  have := hPerm.symm.subset hr
  exact (List.mem_filter.mp this).2

/-- The combinational read environment of one `stepModule` cycle (what rules read). -/
def cycleReadEnv (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) (st : ModState)
    (inEnv : HEnv) : HEnv :=
  let env1 := syncLoad m.mems st (env0Of m st inEnv)
  let envS := Nat.repeat (fun e => (combRound fuel lookupMod m st e).2) (combPortCount m) env1
  DAG.evalWires (combRound fuel lookupMod m st envS).2 m.wires

/-- **Module-level ORAAT reading of `autoScheduleModule m` (`stepModule_autoSchedule_oraat`).**
    With `R := cycleReadEnv … m …` (the read environment of `m` itself — scheduling changes only
    rule guards), assume `R` agrees with the current registers on every register name (true when
    no input, wire, memory read port or submodule output shares a register's name; not proved
    here). Then for any ordering `order` of the scheduled rules firing in `R` with no register
    read-after-write, the next register state of the scheduled module is the one-rule-at-a-time
    execution of `order`, each rule enabled at its turn. Memories, child states and outputs are
    those of `m` (`autoScheduleModule` does not touch them). -/
theorem stepModule_autoSchedule_oraat (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) (order : List HRule)
    (hPerm : ((autoScheduleModule m).rules.filter
      (fun r => r.guard.eval (cycleReadEnv fuel lookupMod m st inEnv))).Perm order)
    (hRegs : ∀ (t : HType), ∀ nm ∈ m.regs.map (·.name),
      (cycleReadEnv fuel lookupMod m st inEnv).lookup t nm = st.regs.lookup t nm)
    (hRAW : NoRegRAW (m.regs.map (·.name)) order) :
    (stepModule fuel lookupMod (autoScheduleModule m) st inEnv).1.regs =
      oraat (m.regs.map (·.name)) (cycleReadEnv fuel lookupMod m st inEnv) order st.regs ∧
    OraatAllFire (m.regs.map (·.name)) (cycleReadEnv fuel lookupMod m st inEnv) order st.regs ∧
    (stepModule fuel lookupMod (autoScheduleModule m) st inEnv).1.mems =
      (stepModule fuel lookupMod m st inEnv).1.mems ∧
    (stepModule fuel lookupMod (autoScheduleModule m) st inEnv).1.children =
      (stepModule fuel lookupMod m st inEnv).1.children ∧
    (stepModule fuel lookupMod (autoScheduleModule m) st inEnv).2 =
      (stepModule fuel lookupMod m st inEnv).2 := by
  have h := autoSchedule_oraat (m.regs.map RegDecl.name) m.rules
    (cycleReadEnv fuel lookupMod m st inEnv) st.regs order hPerm hRegs hRAW
  rw [stepModule_eq, stepModule_eq]
  exact ⟨h.1, h.2, rfl, rfl, rfl⟩

end LambdaHDL.ScheduleORAAT
