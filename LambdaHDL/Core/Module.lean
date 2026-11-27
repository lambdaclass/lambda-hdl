import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr

/-!
# Guarded Atomic Rules, Explicit BRAMs & Hierarchical Modules (`LambdaHDL.Core.Module`)

Core hardware module IR combining:
1. **Typed Ports (`PortDecl`) & Local Wires (`WireDecl`)**
2. **Typed Registers (`RegDecl`)** — including first-class `Vec n` register arrays!
3. **Explicit Memories (`MemDecl`)** — `MemKind.syncBRAM` (true 1-cycle FPGA `RAMB18E1`/`RAMB36E1`)
   vs. `MemKind.combLUT` (0-cycle combinational distributed RAM)
4. **Guarded Atomic Rules (`HRule`)** — Bluespec / MIT Koika style (`when guard => updates`)
   with deterministic priority-ordered atomic semantics and verified disjoint commutativity!
5. **True Hierarchical Submodule Instances (`SubModInst`)** — emits real `inst` in FIRRTL
   and real module instantiations in SystemVerilog (never flattens multi-core designs!)
-/

namespace LambdaHDL

/-- Port declaration (input or output). -/
structure PortDecl where
  name : String
  ty   : HType
  deriving Repr, DecidableEq

/-- Named combinational wire binding (`wire name : ty = expr`). -/
structure WireDecl where
  name : String
  ty   : HType
  expr : HExpr ty

/-- Register declaration (supports `bit`, `bv w`, AND `vec n el` arrays!). -/
structure RegDecl where
  name : String
  ty   : HType
  init : ty.denote

/-- Explicit memory declaration (`syncBRAM` or `combLUT`) with 1R1W ports.
    Read output is exposed in the module's environment as `bv dataWidth` named `name ++ "_rdata"`. -/
structure MemDecl where
  name      : String
  kind      : MemKind
  addrWidth : Nat
  dataWidth : Nat
  rAddr     : HExpr (.bv addrWidth)
  wEn       : HExpr .bit
  wAddr     : HExpr (.bv addrWidth)
  wData     : HExpr (.bv dataWidth)

/-- A single atomic register update inside a guarded rule. -/
inductive RegUpdate where
  /-- Full register write: `reg <= val` -/
  | setReg (name : String) (ty : HType) (val : HExpr ty)
  /-- Dynamic vector-register element write: `vecReg[idx] <= val` -/
  | setVecElem (name : String) (n idxW : Nat) (hn : n > 0) (el : HType)
      (idx : HExpr (.bv idxW)) (val : HExpr el)

namespace RegUpdate

def targetName : RegUpdate → String
  | .setReg n _ _ => n
  | .setVecElem n _ _ _ _ _ _ => n

/-- Apply a single update to a state environment, evaluating RHS against `readEnv`. -/
def apply (readEnv stateEnv : HEnv) : RegUpdate → HEnv
  | .setReg name ty val =>
    stateEnv.setVal (t := ty) name (val.eval readEnv)
  | .setVecElem name n _ _ el idx val =>
    let curVec := stateEnv.lookup (.vec n el) name
    let iNat   := (idx.eval readEnv).toNat % n
    let newVal := val.eval readEnv
    let nextVec : Fin n → el.denote := fun k =>
      if k.val == iNat then newVal else curVec k
    stateEnv.setVec name nextVec

end RegUpdate

/-- **Guarded Atomic Rule** (Bluespec / Koika style):
    When `guard` evaluates to `true`, all `updates` fire atomically at the clock edge. -/
structure HRule where
  name    : String
  guard   : HExpr .bit
  updates : List RegUpdate

/-- Input wiring entry for a submodule instance (`childPort := parentExpr`). -/
structure SubInputWire where
  portName : String
  ty       : HType
  expr     : HExpr ty

/-- True hierarchical submodule instance inside a parent `HModule`.
    Child output `outName` is exposed in parent's environment as `instName ++ "_" ++ outName`. -/
structure SubModInst where
  instName   : String
  moduleName : String
  inWires    : List SubInputWire
  outPorts   : List PortDecl

/-- Output port assignment. -/
structure OutAssign where
  name : String
  ty   : HType
  expr : HExpr ty

/-- Complete, deeply-embedded hardware module. -/
structure HModule where
  name    : String
  inputs  : List PortDecl
  outputs : List OutAssign
  wires   : List WireDecl       := []
  regs    : List RegDecl        := []
  mems    : List MemDecl        := []
  submods : List SubModInst     := []
  rules   : List HRule          := []

/-- Hierarchical hardware design: bottom-up list of unique modules + top module name. -/
structure HDesign where
  top     : String
  modules : List HModule

/-! ## Exact Pure Executable Semantics (`stepModule` / `stepDesign`) -/

/-- Runtime state of a single memory (backing store + 1-cycle sync read latch for `syncBRAM`). -/
structure MemRuntime where
  data      : Nat → Nat       -- word address -> unsigned Nat value
  syncLatch : Nat := 0        -- registered read output for `syncBRAM`

/-- Runtime state of a single module instance (registers + memories + child instances). -/
inductive ModState where
  | mk (regs : HEnv) (mems : String → MemRuntime) (children : List (String × ModState))

namespace ModState

def empty : ModState :=
  .mk HEnv.empty (fun _ => { data := fun _ => 0, syncLatch := 0 }) []

instance : Inhabited ModState := ⟨empty⟩

def regs : ModState → HEnv
  | .mk r _ _ => r

def mems : ModState → (String → MemRuntime)
  | .mk _ m _ => m

def children : ModState → List (String × ModState)
  | .mk _ _ c => c

def getChild (st : ModState) (instName : String) : ModState :=
  match st.children.find? (fun p => p.1 == instName) with
  | some (_, cst) => cst
  | none          => empty

end ModState

/-- Look up a module by name in a design. -/
def HDesign.findModule (d : HDesign) (name : String) : Option HModule :=
  d.modules.find? (fun m => m.name == name)

/-- Initialize all registers, memories, and submodule instances of a module
    to their declared reset values (total, fuel-bounded over acyclic hierarchies). -/
def initModState (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) : ModState :=
  let rEnv := m.regs.foldl (fun env r => env.setVal (t := r.ty) r.name r.init) HEnv.empty
  let memInit : String → MemRuntime := fun _ => { data := fun _ => 0, syncLatch := 0 }
  let childInit : List (String × ModState) :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      m.submods.map fun sub =>
        match lookupMod sub.moduleName with
        | some cm => (sub.instName, initModState fuel' lookupMod cm)
        | none    => (sub.instName, ModState.empty)
  .mk rEnv memInit childInit

/-- Initialize the full hierarchical state of an `HDesign`. -/
def initDesignState (d : HDesign) : ModState :=
  match d.findModule d.top with
  | some topMod => initModState (d.modules.length + 1) d.findModule topMod
  | none        => ModState.empty

/-- Apply a guarded atomic rule to `stateEnv`, evaluating guards and RHS against `readEnv`. -/
def stepRule (readEnv stateEnv : HEnv) (r : HRule) : HEnv :=
  if r.guard.eval readEnv then
    r.updates.foldl (RegUpdate.apply readEnv) stateEnv
  else stateEnv

/-- Execute one clock cycle of a module (including combinational wires, explicit
    `syncBRAM`/`combLUT` memories, hierarchical submodule instances, and guarded atomic rules).
    Returns `(nextState, outputEnv)`. -/
def stepModule (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) : ModState × HEnv :=
  -- 1. Current registers + external inputs
  let env0 := m.inputs.foldl (fun env p =>
    env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  -- 2. Expose syncBRAM registered read outputs (`<mem>_rdata`)
  let env1 := m.mems.foldl (fun env mem =>
    match mem.kind with
    | .syncBRAM =>
      let latch := (st.mems mem.name).syncLatch
      env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth latch)
    | .combLUT => env) env0
  -- 3. First combinational pass over wires (wires feeding combLUTs / submodules)
  let env2 := m.wires.foldl (fun env w =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) env1
  -- 4. Expose combLUT combinational read outputs (`<mem>_rdata`)
  let env3 := m.mems.foldl (fun env mem =>
    match mem.kind with
    | .combLUT =>
      let depth := 2 ^ mem.addrWidth
      let rAddr := (mem.rAddr.eval env).toNat % depth
      let rVal  := (st.mems mem.name).data rAddr
      env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rVal)
    | .syncBRAM => env) env2
  -- 5. Step child submodules hierarchically and bind `<inst>_<outPort>` into parent env
  let (nextChildren, env4) : List (String × ModState) × HEnv :=
    match fuel with
    | 0 => (st.children, env3)
    | fuel' + 1 =>
      m.submods.foldl (fun (acc : List (String × ModState) × HEnv) (sub : SubModInst) =>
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
        | none => (accC, env)) ([], env3)
  -- 6. Second combinational pass over wires (wires reading combLUT / submodule outputs)
  let readEnv : HEnv := m.wires.foldl (fun (env : HEnv) (w : WireDecl) =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) env4
  -- 7. Evaluate module outputs
  let outEnv : HEnv := m.outputs.foldl (fun (env : HEnv) (o : OutAssign) =>
    env.setVal (t := o.ty) o.name (o.expr.eval readEnv)) HEnv.empty
  -- 8. Next register state via priority-ordered guarded atomic rules
  let nextRegs : HEnv := m.rules.foldl (stepRule readEnv) st.regs
  -- 9. Next memory state (read-first sync latch update + synchronous write)
  let nextMems : String → MemRuntime := fun memName =>
    match m.mems.find? (fun (mem : MemDecl) => mem.name == memName) with
    | some mem =>
      let cur := st.mems memName
      let depth := 2 ^ mem.addrWidth
      let rAddr := (mem.rAddr.eval readEnv).toNat % depth
      let wEn   := mem.wEn.eval readEnv
      let wAddr := (mem.wAddr.eval readEnv).toNat % depth
      let wData := (mem.wData.eval readEnv).toNat
      let nextData :=
        if wEn then (fun a => if a == wAddr then wData else cur.data a)
        else cur.data
      let nextLatch := cur.data rAddr
      { data := nextData, syncLatch := nextLatch }
    | none => st.mems memName
  (.mk nextRegs nextMems nextChildren, outEnv)

/-- Run a single standalone module over a list of per-cycle input environments. -/
def runModule (m : HModule) (inputs : List HEnv)
    (lookupMod : String → Option HModule := fun _ => none) (fuel : Nat := 8) : List HEnv :=
  let initSt := initModState fuel lookupMod m
  (inputs.foldl (fun (st, outs) inp =>
    let (st', out) := stepModule fuel lookupMod m st inp
    (st', outs ++ [out])) (initSt, [])).2

/-- Step a complete hierarchical `HDesign` by one clock cycle. -/
def stepDesign (d : HDesign) (st : ModState) (inEnv : HEnv) : ModState × HEnv :=
  match d.findModule d.top with
  | some topMod => stepModule (d.modules.length + 1) d.findModule topMod st inEnv
  | none        => (st, HEnv.empty)

/-- Run a complete hierarchical `HDesign` over a list of per-cycle input environments. -/
def runDesign (d : HDesign) (inputs : List HEnv) : List HEnv :=
  let initSt := initDesignState d
  (inputs.foldl (fun (st, outs) inp =>
    let (st', out) := stepDesign d st inp
    (st', outs ++ [out])) (initSt, [])).2

end LambdaHDL
