import LambdaHDL.Proofs.Soundness
import LambdaHDL.Proofs.StepCongr

/-!
# Design-level optimizer preservation (`runDesign_opt_eq`)

`stepModule_opt_eq` optimizes only the module it is applied to: the submodules it steps are looked
up through the *unchanged* `lookupMod`. `HDesign.opt` optimizes every module of a design, so its
children are themselves optimized. This file proves that optimizing a module *and* every module
reachable through the child lookup preserves `stepModule` (by induction on the fuel), and lifts it
to `stepDesign`, `runDesign` and `traceDesign` of `HDesign.opt`.
-/

namespace LambdaHDL.DesignOpt

open LambdaHDL LambdaHDL.StepCongr LambdaHDL.Proofs

/-- The child lookup of an optimized design: optimize whatever the original lookup returns. -/
def optLookup (lookupMod : String → Option HModule) : String → Option HModule :=
  fun n => (lookupMod n).map HModule.opt

private theorem evalWires_opt (e : HEnv) (ws : List WireDecl) :
    DAG.evalWires e (ws.map fun w => { w with expr := w.expr.opt }) = DAG.evalWires e ws := by
  induction ws generalizing e with
  | nil => rfl
  | cons w ws ih =>
    change DAG.evalWires (e.setVal (t := w.ty) w.name (w.expr.opt.eval e)) _ =
      DAG.evalWires (e.setVal (t := w.ty) w.name (w.expr.eval e)) ws
    rw [eval_opt, ih]

private theorem syncLoad_opt (m : HModule) (st : ModState) (e : HEnv) :
    syncLoad m.opt.mems st e = syncLoad m.mems st e := by
  simp only [syncLoad, HModule.opt, List.foldl_map, List.foldl_map]

private theorem combLoad_opt (m : HModule) (st : ModState) (e : HEnv) :
    combLoad m.opt.mems st e = combLoad m.mems st e := by
  simp only [combLoad, HModule.opt, List.foldl_map, eval_opt]

private theorem nextMems_opt (m : HModule) (st : ModState) (r : HEnv) :
    nextMems m.opt.mems st r = nextMems m.mems st r := by
  funext memName
  have hm : m.opt.mems = m.mems.map optMemDecl := rfl
  unfold nextMems
  rw [hm, find_map_name_eq]
  cases m.mems.find? (fun mem => mem.name == memName) with
  | none => rfl
  | some mem =>
    dsimp only [Option.map, optMemDecl]
    simp only [eval_opt, List.map_map]
    cases mem.wStrb <;> simp only [Function.comp_def, eval_opt]

private theorem outFold_opt (m : HModule) (r : HEnv) :
    outFold m.opt.outputs r = outFold m.outputs r := by
  simp only [outFold, HModule.opt, List.foldl_map, eval_opt]

private theorem rules_opt (m : HModule) (r : HEnv) (s : HEnv) :
    m.opt.rules.foldl (stepRule r) s = m.rules.foldl (stepRule r) s := by
  simp only [HModule.opt, List.foldl_map, stepRule_opt]

/-- **Hierarchical optimizer preservation (`stepModule_opt_hier_eq`).** Optimizing a module and
    (through `optLookup`) every child module it instantiates, at every depth, leaves `stepModule`
    unchanged — next state (including all child states) and outputs — for every fuel, state and
    input. Unlike `stepModule_opt_eq`, the children are optimized too. -/
theorem stepModule_opt_hier_eq : ∀ (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv),
    stepModule fuel (optLookup lookupMod) m.opt st inEnv = stepModule fuel lookupMod m st inEnv := by
  intro fuel
  induction fuel with
  | zero =>
    intro lookupMod m st inEnv
    rw [stepModule_eq, stepModule_eq]
    have hRound : ∀ e, combRound 0 (optLookup lookupMod) m.opt st e = combRound 0 lookupMod m st e := by
      intro e
      simp only [combRound]
      rw [show m.opt.wires = m.wires.map (fun w => { w with expr := w.expr.opt }) from rfl,
        evalWires_opt, combLoad_opt]
    have hP : combPortCount m.opt = combPortCount m := by
      simp only [combPortCount, HModule.opt, List.map_map, Function.comp_def, List.length_map]
    have hE0 : env0Of m.opt st inEnv = env0Of m st inEnv := rfl
    simp only [hP, hE0, syncLoad_opt, hRound]
    rw [show m.opt.wires = m.wires.map (fun w => { w with expr := w.expr.opt }) from rfl,
      evalWires_opt, rules_opt, nextMems_opt, outFold_opt]
  | succ f ih =>
    intro lookupMod m st inEnv
    rw [stepModule_eq, stepModule_eq]
    have hSub : ∀ (subs : List SubModInst) (acc : List (String × ModState) × HEnv),
        (subs.map fun sub =>
          { sub with inWires := sub.inWires.map fun iw => { iw with expr := iw.expr.opt } }).foldl
          (subStepFn f (optLookup lookupMod) st) acc =
        subs.foldl (subStepFn f lookupMod st) acc := by
      intro subs
      induction subs with
      | nil => intro _; rfl
      | cons sub rest ihs =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        rw [← ihs]
        congr 1
        obtain ⟨accC, env⟩ := acc
        simp only [subStepFn, optLookup]
        cases lookupMod sub.moduleName with
        | none => rfl
        | some cm =>
          simp only [Option.map, List.foldl_map, eval_opt, ih]
    have hRound : ∀ e, combRound (f + 1) (optLookup lookupMod) m.opt st e =
        combRound (f + 1) lookupMod m st e := by
      intro e
      simp only [combRound, subStep]
      rw [show m.opt.wires = m.wires.map (fun w => { w with expr := w.expr.opt }) from rfl,
        evalWires_opt, combLoad_opt]
      exact hSub m.submods _
    have hP : combPortCount m.opt = combPortCount m := by
      simp only [combPortCount, HModule.opt, List.map_map, Function.comp_def, List.length_map]
    have hE0 : env0Of m.opt st inEnv = env0Of m st inEnv := rfl
    simp only [hP, hE0, syncLoad_opt, hRound]
    rw [show m.opt.wires = m.wires.map (fun w => { w with expr := w.expr.opt }) from rfl,
      evalWires_opt, rules_opt, nextMems_opt, outFold_opt]

/-- Optimized and original modules have the same reset state, at every hierarchy depth. -/
theorem initModState_opt_hier_eq : ∀ (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule),
    initModState fuel (optLookup lookupMod) m.opt = initModState fuel lookupMod m := by
  intro fuel
  induction fuel with
  | zero =>
    intro lookupMod m
    unfold initModState
    have hm : m.opt.mems = m.mems.map optMemDecl := rfl
    rw [hm]; dsimp only
    congr 1
    funext memName; rw [find_map_name_eq]
    cases m.mems.find? (fun mem => mem.name == memName) with
    | none => rfl
    | some mem => simp [optMemDecl, List.map_map, Function.comp_def]
  | succ f ih =>
    intro lookupMod m
    unfold initModState
    have hm : m.opt.mems = m.mems.map optMemDecl := rfl
    rw [hm]; dsimp only
    congr 1
    · funext memName; rw [find_map_name_eq]
      cases m.mems.find? (fun mem => mem.name == memName) with
      | none => rfl
      | some mem => simp [optMemDecl, List.map_map, Function.comp_def]
    · simp only [HModule.opt, List.map_map, Function.comp_def, optLookup]
      apply List.map_congr_left
      intro sub _
      cases lookupMod sub.moduleName with
      | none => rfl
      | some cm => simp only [Option.map, ih]

theorem findModule_opt (d : HDesign) : d.opt.findModule = optLookup d.findModule := by
  funext n
  simp only [HDesign.findModule, HDesign.opt, optLookup, List.find?_map]
  rfl

/-- **Design-level optimizer preservation, one cycle (`stepDesign_opt_eq`).** -/
theorem stepDesign_opt_eq (d : HDesign) (st : ModState) (inEnv : HEnv) :
    stepDesign d.opt st inEnv = stepDesign d st inEnv := by
  unfold stepDesign
  have hTop : d.opt.top = d.top := rfl
  have hLen : d.opt.modules.length = d.modules.length := List.length_map _
  rw [hTop, hLen, findModule_opt]
  unfold optLookup
  cases d.findModule d.top with
  | none => rfl
  | some topMod =>
    simp only [Option.map]
    exact stepModule_opt_hier_eq _ _ topMod st inEnv

theorem initDesignState_opt_eq (d : HDesign) : initDesignState d.opt = initDesignState d := by
  unfold initDesignState
  have hTop : d.opt.top = d.top := rfl
  have hLen : d.opt.modules.length = d.modules.length := List.length_map _
  rw [hTop, hLen, findModule_opt]
  unfold optLookup
  cases h : d.findModule d.top with
  | none => rfl
  | some topMod =>
    simp only [Option.map]
    have := initModState_opt_hier_eq (d.modules.length + 1) d.findModule topMod
    unfold optLookup at this
    exact this

/-- **Design-level optimizer preservation (`runDesign_opt_eq`).** Optimizing every module of a
    design (`HDesign.opt`) produces exactly the same output trace under `runDesign`, for every
    input trace. No hypotheses (well-formedness is not needed). -/
theorem runDesign_opt_eq (d : HDesign) (inputs : List HEnv) :
    runDesign d.opt inputs = runDesign d inputs := by
  unfold runDesign
  rw [initDesignState_opt_eq]
  simp only [stepDesign_opt_eq]

/-- Same as `runDesign_opt_eq` for the full `(input, output, next state)` trace. -/
theorem traceDesign_opt_eq (d : HDesign) (inputs : List HEnv) :
    traceDesign d.opt inputs = traceDesign d inputs := by
  unfold traceDesign
  rw [initDesignState_opt_eq]
  simp only [stepDesign_opt_eq]

end LambdaHDL.DesignOpt
