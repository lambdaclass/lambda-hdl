import LambdaHDL.Proofs.Support

/-!
# Verified streaming components (`LambdaHDL.Protocols.Streaming`)

Two small modules, each proved against `stepModule` cycle by cycle, for any width:

* `manchesterTx w`: a `w`-bit shift-register serializer with a Manchester encoder (IEEE 802.3
  convention: a bit `b` is sent as the half-bit symbols `!b` then `b`, least significant bit
  first). `manchesterTx_emits`: after `load` with `word = x`, and `load` low for the next `2 * w`
  cycles, the output `tx` on the `k`-th of those cycles is `(manchester (bitsLSB x))[k]`.
* `foldChecker w aw a0 stepE`: an accumulator register that applies a step function `f` to each
  word presented with `valid`, restarting at `a0` on `clear`, and an output `ok` that compares
  the accumulator with an `expected` input. `foldChecker_acc`: after a `clear`, the accumulator
  equals `List.foldl f a0` over the words fed since, and `ok` is the comparison of that value.

`f` is given twice: as a circuit `stepE` (an `HExpr` builder) and as a Lean function, with the
hypothesis `StepImpl stepE f` that the circuit computes the function. Instances for an additive
checksum and an XOR-rotate hash are in `Examples/StreamingExamples.lean`.
-/

namespace LambdaHDL.Streaming

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Support

/-! ## Specifications -/

/-- The bits of `x`, least significant first. -/
def bitsLSB {w : Nat} (x : BitVec w) : List Bool := List.ofFn fun i : Fin w => x.getLsbD i

/-- Manchester code (IEEE 802.3): `0 ↦ [1, 0]`, `1 ↦ [0, 1]`, i.e. `b ↦ [!b, b]`. -/
def manchester (bs : List Bool) : List Bool := bs.flatMap fun b => [!b, b]

theorem manchester_getElem? (bs : List Bool) (k : Nat) :
    (manchester bs)[k]? = bs[k / 2]?.map (fun b => if k % 2 = 0 then !b else b) := by
  induction bs generalizing k with
  | nil => simp [manchester]
  | cons b bs ih =>
    have hm : manchester (b :: bs) = (!b) :: b :: manchester bs := by simp [manchester]
    rw [hm]
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h1 : (k + 2) / 2 = k / 2 + 1 := by omega
      have h2 : (k + 2) % 2 = k % 2 := by omega
      simp only [List.getElem?_cons_succ, h1, h2]
      exact ih k

theorem length_manchester (bs : List Bool) : (manchester bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [manchester] at ih ⊢; omega

theorem bitsLSB_getElem? {w : Nat} (x : BitVec w) (i : Nat) :
    (bitsLSB x)[i]? = if i < w then some (x.getLsbD i) else none := by
  unfold bitsLSB
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- The `k`-th Manchester symbol of a word, `k < 2 * w`. -/
theorem manchester_bits_getElem {w : Nat} (x : BitVec w) (k : Nat) (hk : k < 2 * w) :
    (manchester (bitsLSB x))[k]? =
      some (if k % 2 = 0 then !x.getLsbD (k / 2) else x.getLsbD (k / 2)) := by
  rw [manchester_getElem?, bitsLSB_getElem?, if_pos (by omega)]
  rfl

/-! ## Running a flat module -/

/-- Output environment on cycle `n`. -/
def outN (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) (ins : Nat → HEnv)
    (st : ModState) (n : Nat) : HEnv :=
  (stepModule fuel lookupMod m (stepN fuel lookupMod m ins st n) (ins n)).2

theorem stepN_add (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule)
    (ins : Nat → HEnv) (st : ModState) (a b : Nat) :
    stepN fuel lookupMod m ins st (a + b) =
      stepN fuel lookupMod m (fun k => ins (a + k)) (stepN fuel lookupMod m ins st a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [stepN]
    rw [ih]

/-- A module without wires, memories or submodules reads its inputs and registers directly
    (`Support.stepModule_flat` with an empty wire sweep). -/
theorem stepModule_plain (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule)
    (hw : m.wires = []) (hm : m.mems = []) (hs : m.submods = []) (st : ModState) (inEnv : HEnv) :
    (stepModule fuel lookupMod m st inEnv).2 = outFold m.outputs (env0Of m st inEnv) ∧
    (stepModule fuel lookupMod m st inEnv).1.regs =
      m.rules.foldl (stepRule (env0Of m st inEnv)) st.regs := by
  have h := Support.stepModule_flat fuel lookupMod m ⟨hm, hs⟩ st inEnv
  simp only [Support.readEnvOf, hw, DAG.evalWires, List.foldl_nil] at h
  exact h

/-! ## Manchester serializer -/

/-- Shift-register serializer with Manchester encoding.
    Inputs `load : bit`, `word : bv w`; output `tx : bit`; registers `sh : bv w` (bits still to
    send, current bit in position 0) and `ph : bit` (`false`: first half-bit, `true`: second).
    `load` copies `word` into `sh`; otherwise `ph` toggles every cycle and `sh` shifts right
    after the second half-bit. `tx = sh[0] xor !ph`. -/
def manchesterTx (w : Nat) : HModule where
  name := s!"ManchesterTx{w}"
  inputs := [{ name := "load", ty := .bit }, { name := "word", ty := .bv w }]
  regs := [{ name := "sh", ty := .bv w, init := (0 : BitVec w) },
           { name := "ph", ty := .bit, init := false }]
  outputs := [{ name := "tx", ty := .bit,
                expr := .bXor (HExpr.bvBit (.ref (.bv w) "sh") 0) (.bNot (.ref .bit "ph")) }]
  rules := [
    { name := "load", guard := .ref .bit "load",
      updates := [.setReg "sh" (.bv w) (.ref (.bv w) "word"), .setReg "ph" .bit (.litBit false)] },
    { name := "half", guard := .bNot (.ref .bit "load"),
      updates := [.setReg "ph" .bit (.bNot (.ref .bit "ph"))] },
    { name := "shift", guard := .bAnd (.bNot (.ref .bit "load")) (.ref .bit "ph"),
      updates := [.setReg "sh" (.bv w) (.bvShr (.ref (.bv w) "sh") (.litBV (1#1)))] } ]

theorem extractLsb'_zero_one_eq {w : Nat} (x : BitVec w) :
    (BitVec.extractLsb' 0 1 x == 1#1) = x.getLsbD 0 := by
  cases h : x.getLsbD 0
  · have : BitVec.extractLsb' 0 1 x = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simp [h]
    rw [this]; decide
  · have : BitVec.extractLsb' 0 1 x = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simp [h]
    rw [this]; decide

/-- One cycle of `manchesterTx`, in closed form. -/
theorem manchesterTx_step (w fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    let r := stepModule fuel lookupMod (manchesterTx w) st inEnv
    r.2.bits "tx" = Bool.xor ((st.regs.bvs w "sh").getLsbD 0) (!st.regs.bits "ph") ∧
    r.1.regs.bvs w "sh" =
      (if inEnv.bits "load" then inEnv.bvs w "word"
       else if st.regs.bits "ph" then st.regs.bvs w "sh" >>> 1 else st.regs.bvs w "sh") ∧
    r.1.regs.bits "ph" = (if inEnv.bits "load" then false else !st.regs.bits "ph") := by
  obtain ⟨hout, hregs⟩ := stepModule_plain fuel lookupMod (manchesterTx w) rfl rfl rfl st inEnv
  intro r
  refine ⟨?_, ?_, ?_⟩
  · show (stepModule fuel lookupMod (manchesterTx w) st inEnv).2.bits "tx" = _
    rw [hout]
    simp [outFold, manchesterTx, env0Of, HExpr.eval, HExpr.bvBit, HEnv.setVal, HEnv.setBit,
      HEnv.setBV, HEnv.lookup, extractLsb'_zero_one_eq]
  · show (stepModule fuel lookupMod (manchesterTx w) st inEnv).1.regs.bvs w "sh" = _
    rw [hregs]
    cases hl : inEnv.bits "load" <;> cases hp : st.regs.bits "ph" <;>
      simp [manchesterTx, env0Of, stepRule, RegUpdate.apply, HExpr.eval, HEnv.setVal,
        HEnv.setBit, HEnv.setBV, HEnv.lookup, hl, hp]
  · show (stepModule fuel lookupMod (manchesterTx w) st inEnv).1.regs.bits "ph" = _
    rw [hregs]
    cases hl : inEnv.bits "load" <;> cases hp : st.regs.bits "ph" <;>
      simp [manchesterTx, env0Of, stepRule, RegUpdate.apply, HExpr.eval, HEnv.setVal,
        HEnv.setBit, HEnv.setBV, HEnv.lookup, hl, hp]

theorem ushiftRight_ushiftRight' {w : Nat} (x : BitVec w) (a b : Nat) :
    x >>> a >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp [Nat.add_assoc]

/-- State `k` half-bits after loading `x`. -/
def TxState {w : Nat} (x : BitVec w) (k : Nat) (st : ModState) : Prop :=
  st.regs.bvs w "sh" = x >>> (k / 2) ∧ st.regs.bits "ph" = (k % 2 == 1)

theorem txState_load (w fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) (hl : inEnv.bits "load" = true) :
    TxState (inEnv.bvs w "word") 0 (stepModule fuel lookupMod (manchesterTx w) st inEnv).1 := by
  obtain ⟨_, hsh, hph⟩ := manchesterTx_step w fuel lookupMod st inEnv
  refine ⟨?_, ?_⟩
  · rw [hsh, if_pos hl]; simp
  · rw [hph, if_pos hl]; rfl

theorem txState_next (w fuel : Nat) (lookupMod : String → Option HModule) (x : BitVec w)
    (k : Nat) (st : ModState) (inEnv : HEnv) (hs : TxState x k st)
    (hl : inEnv.bits "load" = false) :
    TxState x (k + 1) (stepModule fuel lookupMod (manchesterTx w) st inEnv).1 ∧
    (stepModule fuel lookupMod (manchesterTx w) st inEnv).2.bits "tx" =
      (if k % 2 = 0 then !x.getLsbD (k / 2) else x.getLsbD (k / 2)) := by
  obtain ⟨htx, hsh, hph⟩ := manchesterTx_step w fuel lookupMod st inEnv
  obtain ⟨hs1, hs2⟩ := hs
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hsh, hl, hs1, hs2]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) / 2 = k / 2 := by omega
      simp [h, this]
    · have : (k + 1) / 2 = k / 2 + 1 := by omega
      simp [h, this, ushiftRight_ushiftRight']
  · rw [hph, hl, hs2]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have : (k + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [h, this]
  · rw [htx, hs1, hs2]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-- **The serializer emits the Manchester code of the loaded word, cycle by cycle.**
    If `load` is high on cycle `t` with `word = x`, and low on the next `2 * w` cycles, then
    on cycle `t + 1 + k` (`k < 2 * w`) the output `tx` is `(manchester (bitsLSB x))[k]`. The
    state before cycle `t` is arbitrary. -/
theorem manchesterTx_emits (w fuel : Nat) (lookupMod : String → Option HModule)
    (st : ModState) (ins : Nat → HEnv) (t : Nat)
    (hload : (ins t).bits "load" = true)
    (hidle : ∀ k, k < 2 * w → (ins (t + 1 + k)).bits "load" = false) :
    ∀ k, k < 2 * w →
      some ((outN fuel lookupMod (manchesterTx w) ins st (t + 1 + k)).bits "tx") =
        (manchester (bitsLSB ((ins t).bvs w "word")))[k]? := by
  have hstate : ∀ k, k ≤ 2 * w →
      TxState ((ins t).bvs w "word") k (stepN fuel lookupMod (manchesterTx w) ins st (t + 1 + k)) := by
    intro k hk
    induction k with
    | zero => exact txState_load w fuel lookupMod _ _ hload
    | succ k ih =>
      have := txState_next w fuel lookupMod _ k _ (ins (t + 1 + k)) (ih (by omega))
        (hidle k (by omega))
      have e : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
      rw [e]; exact this.1
  intro k hk
  rw [manchester_bits_getElem _ k hk]
  have := txState_next w fuel lookupMod _ k _ (ins (t + 1 + k)) (hstate k (by omega))
    (hidle k hk)
  unfold outN
  rw [this.2]

/-! ## Streaming fold checker -/

/-- `stepE` computes `f`: for every environment and argument circuits. -/
def StepImpl {w aw : Nat} (stepE : HExpr (.bv aw) → HExpr (.bv w) → HExpr (.bv aw))
    (f : BitVec aw → BitVec w → BitVec aw) : Prop :=
  ∀ (env : HEnv) (a : HExpr (.bv aw)) (d : HExpr (.bv w)),
    (stepE a d).eval env = f (a.eval env) (d.eval env)

/-- Accumulator that folds `stepE` over the words presented with `valid`.
    Inputs `clear`, `valid : bit`, `word : bv w`, `expected : bv aw`; register `acc : bv aw`
    (reset value `a0`); outputs `acc_out = acc` and `ok = (acc == expected)`.
    `clear` sets `acc := a0` and takes priority over `valid`. -/
def foldChecker (w aw : Nat) (a0 : BitVec aw)
    (stepE : HExpr (.bv aw) → HExpr (.bv w) → HExpr (.bv aw)) : HModule where
  name := s!"FoldChecker{w}x{aw}"
  inputs := [{ name := "clear", ty := .bit }, { name := "valid", ty := .bit },
             { name := "word", ty := .bv w }, { name := "expected", ty := .bv aw }]
  regs := [{ name := "acc", ty := .bv aw, init := a0 }]
  outputs := [{ name := "acc_out", ty := .bv aw, expr := .ref (.bv aw) "acc" },
              { name := "ok", ty := .bit, expr := .bvEq (.ref (.bv aw) "acc") (.ref (.bv aw) "expected") }]
  rules := [
    { name := "clear", guard := .ref .bit "clear",
      updates := [.setReg "acc" (.bv aw) (.litBV a0)] },
    { name := "feed", guard := .bAnd (.ref .bit "valid") (.bNot (.ref .bit "clear")),
      updates := [.setReg "acc" (.bv aw) (stepE (.ref (.bv aw) "acc") (.ref (.bv w) "word"))] } ]

/-- Words fed on cycles `0 … n-1` of `ins` (those with `valid` high). -/
def fedWords (w : Nat) (ins : Nat → HEnv) : Nat → List (BitVec w)
  | 0 => []
  | n + 1 => fedWords w ins n ++ (if (ins n).bits "valid" then [(ins n).bvs w "word"] else [])

/-- One cycle of `foldChecker`, in closed form. -/
theorem foldChecker_step (w aw : Nat) (a0 : BitVec aw)
    (stepE : HExpr (.bv aw) → HExpr (.bv w) → HExpr (.bv aw)) (f : BitVec aw → BitVec w → BitVec aw)
    (hf : StepImpl stepE f) (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (inEnv : HEnv) :
    let r := stepModule fuel lookupMod (foldChecker w aw a0 stepE) st inEnv
    r.2.bvs aw "acc_out" = st.regs.bvs aw "acc" ∧
    r.2.bits "ok" = (st.regs.bvs aw "acc" == inEnv.bvs aw "expected") ∧
    r.1.regs.bvs aw "acc" =
      (if inEnv.bits "clear" then a0
       else if inEnv.bits "valid" then f (st.regs.bvs aw "acc") (inEnv.bvs w "word")
       else st.regs.bvs aw "acc") := by
  obtain ⟨hout, hregs⟩ :=
    stepModule_plain fuel lookupMod (foldChecker w aw a0 stepE) rfl rfl rfl st inEnv
  intro r
  have hacc : (env0Of (foldChecker w aw a0 stepE) st inEnv).bvs aw "acc" = st.regs.bvs aw "acc" := by
    simp [env0Of, foldChecker, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]
  have hword : (env0Of (foldChecker w aw a0 stepE) st inEnv).bvs w "word" = inEnv.bvs w "word" := by
    simp [env0Of, foldChecker, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]
  have hO : (foldChecker w aw a0 stepE).outputs =
      [{ name := "acc_out", ty := .bv aw, expr := .ref (.bv aw) "acc" },
       { name := "ok", ty := .bit, expr := .bvEq (.ref (.bv aw) "acc") (.ref (.bv aw) "expected") }] :=
    rfl
  have hR : (foldChecker w aw a0 stepE).rules =
      [{ name := "clear", guard := .ref .bit "clear",
         updates := [.setReg "acc" (.bv aw) (.litBV a0)] },
       { name := "feed", guard := .bAnd (.ref .bit "valid") (.bNot (.ref .bit "clear")),
         updates := [.setReg "acc" (.bv aw) (stepE (.ref (.bv aw) "acc") (.ref (.bv w) "word"))] }] :=
    rfl
  have hexp : (env0Of (foldChecker w aw a0 stepE) st inEnv).bvs aw "expected" = inEnv.bvs aw "expected" := by
    simp [env0Of, foldChecker, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]
  have hcl : (env0Of (foldChecker w aw a0 stepE) st inEnv).bits "clear" = inEnv.bits "clear" := by
    simp [env0Of, foldChecker, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]
  have hva : (env0Of (foldChecker w aw a0 stepE) st inEnv).bits "valid" = inEnv.bits "valid" := by
    simp [env0Of, foldChecker, HEnv.setVal, HEnv.setBit, HEnv.setBV, HEnv.lookup]
  have hstep : (stepE (.ref (.bv aw) "acc") (.ref (.bv w) "word")).eval
      (env0Of (foldChecker w aw a0 stepE) st inEnv) = f (st.regs.bvs aw "acc") (inEnv.bvs w "word") := by
    rw [hf]; simp only [HExpr.eval, HEnv.lookup]; rw [hacc, hword]
  refine ⟨?_, ?_, ?_⟩
  · show (stepModule fuel lookupMod (foldChecker w aw a0 stepE) st inEnv).2.bvs aw "acc_out" = _
    rw [hout, hO]
    simp only [outFold, List.foldl_cons, List.foldl_nil, HExpr.eval, HEnv.lookup]
    simp [HEnv.setVal, HEnv.setBit, HEnv.setBV, hacc]
  · show (stepModule fuel lookupMod (foldChecker w aw a0 stepE) st inEnv).2.bits "ok" = _
    rw [hout, hO]
    simp only [outFold, List.foldl_cons, List.foldl_nil, HExpr.eval, HEnv.lookup, hacc, hexp]
    simp [HEnv.setVal, HEnv.setBit, HEnv.setBV]
  · show (stepModule fuel lookupMod (foldChecker w aw a0 stepE) st inEnv).1.regs.bvs aw "acc" = _
    rw [hregs, hR]
    simp only [List.foldl_cons, List.foldl_nil, stepRule, RegUpdate.apply,
      HExpr.eval, HEnv.lookup, hcl, hva, hstep]
    cases hc : inEnv.bits "clear" <;> cases hv : inEnv.bits "valid" <;>
      simp [HEnv.setVal, HEnv.setBV]

/-- From any state, with `clear` low on cycles `0 … n-1`, the accumulator after `n` cycles is
    `List.foldl f` over the words fed, starting from the accumulator's current value. -/
theorem foldChecker_run (w aw : Nat) (a0 : BitVec aw)
    (stepE : HExpr (.bv aw) → HExpr (.bv w) → HExpr (.bv aw)) (f : BitVec aw → BitVec w → BitVec aw)
    (hf : StepImpl stepE f) (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (ins : Nat → HEnv) (n : Nat) (hclr : ∀ k, k < n → (ins k).bits "clear" = false) :
    (stepN fuel lookupMod (foldChecker w aw a0 stepE) ins st n).regs.bvs aw "acc" =
      (fedWords w ins n).foldl f (st.regs.bvs aw "acc") := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stepN, fedWords]
    rw [(foldChecker_step w aw a0 stepE f hf fuel lookupMod _ (ins n)).2.2,
      ih (fun k hk => hclr k (by omega)), hclr n (by omega)]
    cases (ins n).bits "valid" <;> simp

/-- **The fold checker computes `List.foldl`.** If `clear` is high on cycle `t` and low on the
    next `n` cycles, then on cycle `t + 1 + n` the accumulator output is `List.foldl f a0` over
    the words fed on cycles `t + 1 … t + n`, and `ok` says whether that equals `expected`. -/
theorem foldChecker_acc (w aw : Nat) (a0 : BitVec aw)
    (stepE : HExpr (.bv aw) → HExpr (.bv w) → HExpr (.bv aw)) (f : BitVec aw → BitVec w → BitVec aw)
    (hf : StepImpl stepE f) (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (ins : Nat → HEnv) (t n : Nat) (hclear : (ins t).bits "clear" = true)
    (hrun : ∀ k, k < n → (ins (t + 1 + k)).bits "clear" = false) :
    let out := outN fuel lookupMod (foldChecker w aw a0 stepE) ins st (t + 1 + n)
    let fed := fedWords w (fun k => ins (t + 1 + k)) n
    out.bvs aw "acc_out" = fed.foldl f a0 ∧
    out.bits "ok" = (fed.foldl f a0 == (ins (t + 1 + n)).bvs aw "expected") := by
  intro out fed
  have hst := foldChecker_step w aw a0 stepE f hf fuel lookupMod
  have h1 : (stepN fuel lookupMod (foldChecker w aw a0 stepE) ins st (t + 1)).regs.bvs aw "acc" = a0 := by
    simp only [stepN]; rw [(hst _ (ins t)).2.2, if_pos hclear]
  have hacc : (stepN fuel lookupMod (foldChecker w aw a0 stepE) ins st (t + 1 + n)).regs.bvs aw "acc" =
      fed.foldl f a0 := by
    rw [stepN_add, foldChecker_run w aw a0 stepE f hf fuel lookupMod _ _ n hrun, h1]
  refine ⟨?_, ?_⟩
  · show (outN fuel lookupMod (foldChecker w aw a0 stepE) ins st (t + 1 + n)).bvs aw "acc_out" = _
    unfold outN; rw [(hst _ _).1, hacc]
  · show (outN fuel lookupMod (foldChecker w aw a0 stepE) ins st (t + 1 + n)).bits "ok" = _
    unfold outN; rw [(hst _ _).2.1, hacc]

/-- From reset (the declared initial value `a0`), with `clear` never asserted: on cycle `n` the
    accumulator is `List.foldl f a0` over the words fed on cycles `0 … n-1`. -/
theorem foldChecker_from_reset (w aw : Nat) (a0 : BitVec aw)
    (stepE : HExpr (.bv aw) → HExpr (.bv w) → HExpr (.bv aw)) (f : BitVec aw → BitVec w → BitVec aw)
    (hf : StepImpl stepE f) (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (hst : st.regs.bvs aw "acc" = a0) (ins : Nat → HEnv) (n : Nat)
    (hclr : ∀ k, k < n → (ins k).bits "clear" = false) :
    (outN fuel lookupMod (foldChecker w aw a0 stepE) ins st n).bvs aw "acc_out" =
      (fedWords w ins n).foldl f a0 := by
  unfold outN
  rw [(foldChecker_step w aw a0 stepE f hf fuel lookupMod _ _).1,
    foldChecker_run w aw a0 stepE f hf fuel lookupMod st ins n hclr, hst]

end LambdaHDL.Streaming
