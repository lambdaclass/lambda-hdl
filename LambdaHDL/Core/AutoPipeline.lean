import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Estimate

/-!
# Timing-Driven Automatic Retiming & Pipelining Pass (`LambdaHDL.Core.AutoPipeline`)

Combines `LambdaHDL.Estimate` (combinational 6-LUT depth analysis) with automatic
register insertion and sideband latency matching:
- Given ANY pure combinational wire-DAG `HModule` and a `targetDepth : Nat` (e.g. `10` LUT levels):
  1. Computes the exact depth of every wire in `m.wires` via `Estimate.exprDepth`.
  2. Assigns each wire `w` to pipeline stage `stageOf targetDepth depth(w) = depth(w) / targetDepth`.
  3. Automatically inserts inter-stage pipeline registers (`_ap_s{s}_{sig}`) AND
     **auto-balanced delay chains** for any input or earlier-stage wire read by a deeper stage!
  4. Returns `(pipelinedModule, totalLatency)` ready for `checkModule`, `FIRRTL`, `Verilog`,
     and `CppSim`!

## Formal Structural Invariant (`stageOf_mono`)
Proves `d1 ≤ d2 → stageOf target d1 ≤ stageOf target d2`, guaranteeing that every
dependency of a stage-`s` wire lives in stage `≤ s` (strictly acyclic forward pipeline!).
-/

namespace LambdaHDL.AutoPipeline

open LambdaHDL LambdaHDL.Estimate

/-- Pipeline stage index assigned to a combinational cone of depth `d` under `targetDepth`. -/
def stageOf (targetDepth d : Nat) : Nat :=
  d / max targetDepth 1

/-- **Monotonicity of Stage Partitioning (`stageOf_mono`)**:
    Deeper combinational cones are NEVER placed in an earlier pipeline stage than their inputs,
    guaranteeing zero backward combinational dependencies across stages! -/
theorem stageOf_mono (targetDepth d1 d2 : Nat) (hle : d1 ≤ d2) :
    stageOf targetDepth d1 ≤ stageOf targetDepth d2 :=
  Nat.div_le_div_right hle

/-- Rename `.ref` occurrences inside an `HExpr` according to a substitution map `renameFn`. -/
def substRefs (renameFn : String → String) : {t : HType} → HExpr t → HExpr t
  | _, .litBit b       => .litBit b
  | _, .litBV v        => .litBV v
  | t, .ref _ nm       => .ref t (renameFn nm)
  | _, .bNot a         => .bNot (substRefs renameFn a)
  | _, .bAnd a b       => .bAnd (substRefs renameFn a) (substRefs renameFn b)
  | _, .bOr  a b       => .bOr  (substRefs renameFn a) (substRefs renameFn b)
  | _, .bXor a b       => .bXor (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvAdd a b      => .bvAdd (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvSub a b      => .bvSub (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvMul a b      => .bvMul (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvAnd a b      => .bvAnd (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvOr  a b      => .bvOr  (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvXor a b      => .bvXor (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvNot a        => .bvNot (substRefs renameFn a)
  | _, .bvShl a sh     => .bvShl (substRefs renameFn a) (substRefs renameFn sh)
  | _, .bvShr a sh     => .bvShr (substRefs renameFn a) (substRefs renameFn sh)
  | _, .bvAshr a sh    => .bvAshr (substRefs renameFn a) (substRefs renameFn sh)
  | _, .bvEq  a b      => .bvEq  (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvUlt a b      => .bvUlt (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvSlt a b      => .bvSlt (substRefs renameFn a) (substRefs renameFn b)
  | _, .bvSlice a lo l => .bvSlice (substRefs renameFn a) lo l
  | _, .bvCat hi lo    => .bvCat (substRefs renameFn hi) (substRefs renameFn lo)
  | _, .bvZext a ow    => .bvZext (substRefs renameFn a) ow
  | _, .bvSext a ow    => .bvSext (substRefs renameFn a) ow
  | _, .mux c tV fV    => .mux (substRefs renameFn c) (substRefs renameFn tV) (substRefs renameFn fV)
  | _, .vecLit elems   => .vecLit (fun i => substRefs renameFn (elems i))
  | _, .vecGet v i     => .vecGet (substRefs renameFn v) i
  | _, .vecIdx hn v ix => .vecIdx hn (substRefs renameFn v) (substRefs renameFn ix)

/-- **Substitution Preservation Lemma (`substRefs_eval`)**:
    Renaming `.ref` nodes inside any `HExpr t` preserves its EXACT value whenever the
    target environment `env'` agrees with `env` on every renamed free reference! -/
theorem substRefs_eval (renameFn : String → String) (env env' : HEnv) :
    {t : HType} → (e : HExpr t) →
    (∀ nm ty, (nm, ty) ∈ e.freeRefs → env'.lookup ty (renameFn nm) = env.lookup ty nm) →
    (substRefs renameFn e).eval env' = e.eval env
  | _, .litBit _,       _ => rfl
  | _, .litBV _,        _ => rfl
  | t, .ref _ nm,       h => h nm t (by simp [HExpr.freeRefs])
  | _, .bNot a,         h => by simp only [substRefs, HExpr.eval, substRefs_eval renameFn env env' a h]
  | _, .bAnd a b,       h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bOr a b,        h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bXor a b,       h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvAdd a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvSub a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvMul a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvAnd a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvOr a b,       h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvXor a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvNot a,        h => by simp only [substRefs, HExpr.eval, substRefs_eval renameFn env env' a h]
  | _, .bvShl a sh,     h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' sh (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvShr a sh,     h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' sh (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvAshr a sh,    h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' sh (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvEq a b,       h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvUlt a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvSlt a b,      h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' a (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' b (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvSlice a _ _,  h => by simp only [substRefs, HExpr.eval, substRefs_eval renameFn env env' a h]
  | _, .bvCat hi lo,    h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' hi (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
        substRefs_eval renameFn env env' lo (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .bvZext a _,     h => by simp only [substRefs, HExpr.eval, substRefs_eval renameFn env env' a h]
  | _, .bvSext a _,     h => by simp only [substRefs, HExpr.eval, substRefs_eval renameFn env env' a h]
  | _, .mux c tV fV,    h => by
    simp only [substRefs, HExpr.eval]
    rw [substRefs_eval renameFn env env' c  (fun nm ty hm => h nm ty (List.mem_append_left _ (List.mem_append_left _ hm))),
        substRefs_eval renameFn env env' tV (fun nm ty hm => h nm ty (List.mem_append_left _ (List.mem_append_right _ hm))),
        substRefs_eval renameFn env env' fV (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]
  | _, .vecLit elems,   h => by
    simp only [substRefs, HExpr.eval]
    funext i
    apply substRefs_eval renameFn env env' (elems i)
    intro nm ty hm
    apply h nm ty
    simp only [HExpr.freeRefs, List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, hm⟩
  | _, .vecGet v i,     h => by simp only [substRefs, HExpr.eval, substRefs_eval renameFn env env' v h]
  | _, .vecIdx _ v ix,  h => by
    simp only [substRefs, HExpr.eval,
      substRefs_eval renameFn env env' v  (fun nm ty hm => h nm ty (List.mem_append_left _ hm)),
      substRefs_eval renameFn env env' ix (fun nm ty hm => h nm ty (List.mem_append_right _ hm))]

/-- **Timing-Driven Automatic Pipelining Pass (`autoPipelineModule`)**:
    Takes a pure combinational `HModule` (`m.regs = []`, `m.mems = []`) and a
    `targetDepth : Nat` (max combinational 6-LUT levels per stage).
    Automatically inserts balanced inter-stage pipeline registers + latency-matched
    shift registers on every input/wire crossing stage boundaries, returning
    `(pipelinedModule, latencyCycles)`! -/
def autoPipelineModule (targetDepth : Nat) (m : HModule) : HModule × Nat := Id.run do
  let td := max targetDepth 1
  -- 1. Compute depth and assigned pipeline stage for every wire (inputs live at stage 0)
  let mut depthMap : List (String × Nat) := []
  let mut stageMap : List (String × Nat) := m.inputs.map fun p => (p.name, 0)
  let mut tyMap    : List (String × HType) := m.inputs.map fun p => (p.name, p.ty)
  let lookupNat (tbl : List (String × Nat)) (nm : String) : Nat :=
    (tbl.find? (·.1 == nm)).map (·.2) |>.getD 0

  let mut maxStage : Nat := 0
  for w in m.wires do
    let d := exprDepth (lookupNat depthMap) w.expr.opt
    -- Stage is monotonic: at least the max stage of any referenced wire/input
    let depMaxS := w.expr.opt.freeRefs.foldl (fun acc (rnm, _) => max acc (lookupNat stageMap rnm)) 0
    let s := max depMaxS (stageOf td d)
    depthMap := (w.name, d) :: depthMap
    stageMap := (w.name, s) :: stageMap
    tyMap    := (w.name, w.ty) :: tyMap
    if s > maxStage then maxStage := s

  for o in m.outputs do
    let d := exprDepth (lookupNat depthMap) o.expr.opt
    let depMaxS := o.expr.opt.freeRefs.foldl (fun acc (rnm, _) => max acc (lookupNat stageMap rnm)) 0
    let s := max depMaxS (stageOf td d)
    if s > maxStage then maxStage := s

  if maxStage == 0 then
    return (m, 0)

  -- Helper: canonical signal name of `nm` when delayed up to stage `dstStage`
  let sigAtStage (nm : String) (dstStage : Nat) : String :=
    let srcS := lookupNat stageMap nm
    if dstStage <= srcS then nm else s!"_ap_s{dstStage}_{nm}"

  -- 2. Determine the maximum stage each signal (input or wire) is ever needed at
  let mut maxNeed : List (String × Nat) := []
  let recordNeed (cur : List (String × Nat)) (nm : String) (s : Nat) : List (String × Nat) :=
    let prev := lookupNat cur nm
    if s > prev then (nm, s) :: cur.filter (·.1 != nm) else cur

  for w in m.wires do
    let ws := lookupNat stageMap w.name
    for (rnm, _) in w.expr.opt.freeRefs do
      maxNeed := recordNeed maxNeed rnm ws
  for o in m.outputs do
    for (rnm, _) in o.expr.opt.freeRefs do
      maxNeed := recordNeed maxNeed rnm maxStage

  -- 3. Emit delay-matched pipeline registers & advance updates for every signal crossing stages!
  let mut newRegs : Array RegDecl := #[]
  let mut newUpds : Array RegUpdate := #[]
  let allSigs : List (String × HType) :=
    (m.inputs.map fun p => (p.name, p.ty)) ++ (m.wires.map fun w => (w.name, w.ty))
  for (nm, ty) in allSigs do
    let srcS := lookupNat stageMap nm
    let dstS := lookupNat maxNeed nm
    if dstS > srcS then
      for k in [srcS:dstS] do
        let prevNm := if k == srcS then nm else s!"_ap_s{k}_{nm}"
        let nextNm := s!"_ap_s{k + 1}_{nm}"
        newRegs := newRegs.push { name := nextNm, ty := ty, init := ty.zero }
        newUpds := newUpds.push (.setReg nextNm ty (.ref ty prevNm))

  -- 4. Rewrite wire and output expressions to read their stage-matched delayed references!
  let newWires : List WireDecl := m.wires.map fun w =>
    let ws := lookupNat stageMap w.name
    { w with expr := substRefs (fun nm => sigAtStage nm ws) w.expr.opt }
  let newOuts : List OutAssign := m.outputs.map fun o =>
    { o with expr := substRefs (fun nm => sigAtStage nm maxStage) o.expr.opt }

  let advRule : HRule := {
    name    := "rule_autopipe_advance"
    guard   := .litBit true
    updates := newUpds.toList
  }
  let m' : HModule :=
    { m with
      name    := s!"{m.name}_Pipe{maxStage}"
      wires   := newWires
      regs    := m.regs ++ newRegs.toList
      rules   := m.rules ++ [advRule]
      outputs := newOuts }
  (m', maxStage)

/-- **Stallable / Backpressured Elastic AutoPipeline (`autoPipelineElastic`)**:
    Upgrades `autoPipelineModule` with full `ReadyValid` elastic backpressure control:
    - Adds `in_valid` / `out_ready` input ports and `in_ready` / `out_valid` output ports.
    - Inserts a stage-matched valid shift chain (`_ap_v1` .. `_ap_v{maxStage}`).
    - Global elastic stall enable `pipeEn = !out_valid || out_ready` (zero-bubble streaming!).
    - Every data & valid pipeline register updates ONLY when `pipeEn = true`, freezing the
      entire pipeline bit-for-bit on downstream backpressure! -/
def autoPipelineElastic (targetDepth : Nat) (m : HModule) : HModule × Nat :=
  let (piped, lat) := autoPipelineModule targetDepth m
  if lat == 0 then
    let m0 : HModule :=
      { m with
        name    := s!"{m.name}_ElasticPipe0"
        inputs  := m.inputs ++ [{ name := "in_valid", ty := .bit }, { name := "out_ready", ty := .bit }]
        outputs := m.outputs ++ [
          { name := "in_ready",  ty := .bit, expr := .ref .bit "out_ready" },
          { name := "out_valid", ty := .bit, expr := .ref .bit "in_valid" }
        ] }
    (m0, 0)
  else
    let validRegs : List RegDecl :=
      (List.range lat).map fun k => { name := s!"_ap_v{k + 1}", ty := .bit, init := false }
    let validUpds : List RegUpdate :=
      (List.range lat).map fun k =>
        let src := if k == 0 then "in_valid" else s!"_ap_v{k}"
        .setReg s!"_ap_v{k + 1}" .bit (.ref .bit src)
    let outValidName := s!"_ap_v{lat}"
    let pipeEnWire : WireDecl := {
      name := "_ap_pipe_en"
      ty   := .bit
      expr := .bOr (.bNot (.ref .bit outValidName)) (.ref .bit "out_ready")
    }
    let pipeEnRef : HExpr .bit := .ref .bit "_ap_pipe_en"
    -- Gate the auto-pipeline advance rule with `_ap_pipe_en` and include valid shift chain!
    let newRules : List HRule := piped.rules.map fun r =>
      if r.name == "rule_autopipe_advance" then
        { name    := "rule_autopipe_elastic_advance"
          guard   := pipeEnRef
          updates := r.updates ++ validUpds }
      else r
    let mElastic : HModule :=
      { piped with
        name    := s!"{m.name}_ElasticPipe{lat}"
        inputs  := piped.inputs ++ [{ name := "in_valid", ty := .bit }, { name := "out_ready", ty := .bit }]
        wires   := piped.wires ++ [pipeEnWire]
        regs    := piped.regs ++ validRegs
        rules   := newRules
        outputs := piped.outputs ++ [
          { name := "in_ready",  ty := .bit, expr := pipeEnRef },
          { name := "out_valid", ty := .bit, expr := .ref .bit outValidName }
        ] }
    (mElastic, lat)

end LambdaHDL.AutoPipeline
