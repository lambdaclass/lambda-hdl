import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr

/-!
# Guarded Atomic Rules, Explicit BRAMs, Assertions & Hierarchical Modules (`LambdaHDL.Core.Module`)

Core hardware module IR combining:
1. **Typed Ports (`PortDecl`) & Local Wires (`WireDecl`)**
2. **Typed Registers (`RegDecl`)** — including first-class `Vec n` register arrays!
3. **Explicit Memories (`MemDecl`)** — `MemKind.syncBRAM` (true 1-cycle FPGA `RAMB18E1`/`RAMB36E1`
   with explicit `rEn` read-enable for zero-overhead pipeline stalling!) vs. `MemKind.combLUT`
4. **Guarded Atomic Rules (`HRule`)** — Bluespec / MIT Koika style (`when guard => updates`)
   with deterministic priority-ordered atomic semantics and verified disjoint commutativity!
5. **Formal Hardware Assertions (`HAssert`)** — checked in Lean simulation, FIRRTL `assert`, SV, and C++!
6. **True Hierarchical Submodule Instances (`SubModInst`)** — emits real `inst` in FIRRTL
   and real module instantiations in SystemVerilog (never flattens multi-core designs!)
-/

namespace LambdaHDL

/-- Port declaration (input or output), tagged with its clock domain. -/
structure PortDecl where
  name   : String
  ty     : HType
  domain : String := "sys"
  deriving Repr, DecidableEq

/-- Named combinational wire binding (`wire name : ty = expr`), tagged with its clock domain. -/
structure WireDecl where
  name   : String
  ty     : HType
  expr   : HExpr ty
  domain : String := "sys"

/-- Register declaration (supports `bit`, `bv w`, AND `vec n el` arrays!), with clock domain
    and optional `cdcSync` flag marking explicit 2-FF CDC synchronizer capture registers. -/
structure RegDecl where
  name    : String
  ty      : HType
  init    : ty.denote
  domain  : String := "sys"
  cdcSync : Bool   := false

/-- Additional read port for multi-port (`2R1W` / `syncTDP`) memories.
    Exposes `<memName>_<suffix>_rdata` in the module's signal scope. -/
structure MemReadPort (addrWidth : Nat) where
  suffix : String
  rAddr  : HExpr (.bv addrWidth)
  rEn    : HExpr .bit := .litBit true

/-- Explicit memory declaration (`syncBRAM` or `combLUT`) supporting:
    - Primary 1R1W ports + optional `rEn` (exposes `<name>_rdata`)
    - Multi-port reads via `extraReads` (exposes `<name>_<suffix>_rdata`)
    - Per-byte write masks via `wStrb` (`max (dataWidth / 8) 1` bits)
    - Pre-initialized ROM / BRAM contents via `initData`! -/
structure MemDecl where
  name       : String
  kind       : MemKind
  addrWidth  : Nat
  dataWidth  : Nat
  rAddr      : HExpr (.bv addrWidth)
  rEn        : HExpr .bit := .litBit true
  wEn        : HExpr .bit
  wAddr      : HExpr (.bv addrWidth)
  wData      : HExpr (.bv dataWidth)
  extraReads : List (MemReadPort addrWidth) := []
  wStrb      : Option (HExpr (.bv (max (dataWidth / 8) 1))) := none
  initData   : Array Nat := #[]
  domain     : String := "sys"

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

def opt : RegUpdate → RegUpdate
  | .setReg n ty v => .setReg n ty v.opt
  | .setVecElem n len idxW hn el idx v => .setVecElem n len idxW hn el idx.opt v.opt

def freeRefs : RegUpdate → List (String × HType)
  | .setReg _ _ v => v.freeRefs
  | .setVecElem _ _ _ _ _ idx v => idx.freeRefs ++ v.freeRefs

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
    When `guard` evaluates to `true`, all `updates` fire atomically at the clock edge.
    In multi-clock modules, `domain` selects the clock domain and `cdcAllowed` marks
    explicit CDC synchronizer rules targeting `cdcSync` registers. -/
structure HRule where
  name       : String
  guard      : HExpr .bit
  updates    : List RegUpdate
  domain     : String := "sys"
  cdcAllowed : Bool   := false

def HRule.opt (r : HRule) : HRule :=
  { r with guard := r.guard.opt, updates := r.updates.map RegUpdate.opt }

def HRule.targets (r : HRule) : List String :=
  r.updates.map RegUpdate.targetName

/-- Synchronous formal hardware assertion (`assert(cond)` when `!reset`). -/
structure HAssert where
  name : String
  cond : HExpr .bit
  msg  : String

def HAssert.opt (a : HAssert) : HAssert :=
  { a with cond := a.cond.opt }

/-- Synchronous formal environmental assumption (`assume(cond)` when `!reset`) for
    assume-guarantee verification and compositional SMT2 proofs. -/
structure HAssume where
  name : String
  cond : HExpr .bit
  msg  : String

def HAssume.opt (a : HAssume) : HAssume :=
  { a with cond := a.cond.opt }

/-- Synchronous formal reachability cover point (`cover(cond)` when `!reset`):
    Z3 proves `sat` (witness exists) to guarantee non-vacuity and dump witness `.vcd`s! -/
structure HCover where
  name : String
  cond : HExpr .bit
  msg  : String

def HCover.opt (c : HCover) : HCover :=
  { c with cond := c.cond.opt }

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

/-- External vendor hard-macro / IP BlackBox instantiation (e.g., Xilinx `MMCME2_ADV` PLL,
    `BUFGCE`, Sky130 SRAM macro). Emits FIRRTL `extmodule` and parameterized SystemVerilog! -/
structure BlackBoxInst where
  instName   : String
  moduleName : String
  params     : List (String × String) := []
  hasClock   : Bool := true
  inWires    : List SubInputWire
  outPorts   : List PortDecl
  /-- Extra named clock pins `(blackboxPort, parentDomainName)`, e.g. `("CLK", "sys")` for a
      Xilinx `URAM288`: emitted as FIRRTL `Clock` ports wired to that domain's clock. -/
  clockPorts : List (String × String) := []

/-- Output port assignment, tagged with its clock domain. -/
structure OutAssign where
  name   : String
  ty     : HType
  expr   : HExpr ty
  domain : String := "sys"

/-- Complete, deeply-embedded hardware module (supports single-clock AND true multi-clock/CDC!). -/
structure HModule where
  name         : String
  domain       : ClockDomain         := ClockDomain.default
  extraDomains : List ClockDomain    := []
  inputs       : List PortDecl
  outputs      : List OutAssign
  wires        : List WireDecl       := []
  regs         : List RegDecl        := []
  mems         : List MemDecl        := []
  submods      : List SubModInst     := []
  blackboxes   : List BlackBoxInst   := []
  rules        : List HRule          := []
  asserts      : List HAssert        := []
  assumes      : List HAssume        := []
  covers       : List HCover         := []

/-- All clock domains belonging to a module (primary domain + any extra CDC domains). -/
def HModule.allDomains (m : HModule) : List ClockDomain :=
  m.domain :: m.extraDomains

/-- Look up a clock domain descriptor by name (falling back to the primary domain). -/
def HModule.findDomain (m : HModule) (domName : String) : ClockDomain :=
  (m.allDomains.find? (·.name == domName)).getD m.domain

/-- Optimize all expressions inside an `HModule` via the verified `HExpr.opt` pass. -/
def HModule.opt (m : HModule) : HModule :=
  { m with
    outputs    := m.outputs.map fun o => { o with expr := o.expr.opt }
    wires      := m.wires.map fun w => { w with expr := w.expr.opt }
    mems       := m.mems.map fun mem =>
      { mem with
        rAddr      := mem.rAddr.opt
        rEn        := mem.rEn.opt
        wEn        := mem.wEn.opt
        wAddr      := mem.wAddr.opt
        wData      := mem.wData.opt
        extraReads := mem.extraReads.map fun rp => { rp with rAddr := rp.rAddr.opt, rEn := rp.rEn.opt }
        wStrb      := mem.wStrb.map HExpr.opt }
    submods    := m.submods.map fun sub =>
      { sub with inWires := sub.inWires.map fun iw => { iw with expr := iw.expr.opt } }
    blackboxes := m.blackboxes.map fun bb =>
      { bb with inWires := bb.inWires.map fun iw => { iw with expr := iw.expr.opt } }
    rules      := m.rules.map HRule.opt
    asserts    := m.asserts.map HAssert.opt
    assumes    := m.assumes.map HAssume.opt
    covers     := m.covers.map HCover.opt }

/-- Hierarchical hardware design: bottom-up list of unique modules + top module name. -/
structure HDesign where
  top     : String
  modules : List HModule

def HDesign.opt (d : HDesign) : HDesign :=
  { d with modules := d.modules.map HModule.opt }

/-! ## Exact Pure Executable Semantics (`stepModule` / `stepDesign`) -/

/-- Runtime state of a single memory (backing store + 1-cycle sync read latches for `syncBRAM`). -/
structure MemRuntime where
  data         : Nat → Nat                    -- word address -> unsigned Nat value
  syncLatch    : Nat := 0                     -- primary registered read output for `syncBRAM`
  extraLatches : List (String × Nat) := []    -- registered outputs for `extraReads`

/-- Apply a byte-enable mask `strb` to merge `newWord` into `oldWord` across `numBytes` bytes. -/
def applyByteMask (oldWord newWord strb numBytes : Nat) : Nat :=
  (List.range numBytes).foldl (fun acc b =>
    let shift := b * 8
    let byteMask := 0xFF <<< shift
    if ((strb >>> b) &&& 1) == 1 then
      (acc &&& (acc ^^^ (acc &&& byteMask))) ||| (newWord &&& byteMask)
    else acc) oldWord

def getExtraLatch (rt : MemRuntime) (suffix : String) : Nat :=
  match rt.extraLatches.find? (·.1 == suffix) with
  | some (_, v) => v
  | none        => 0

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

/-- Initialize all registers, memories (including ROM `initData`), and submodule instances
    of a module to their declared reset values (total, fuel-bounded over acyclic hierarchies). -/
def initModState (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) : ModState :=
  let rEnv := m.regs.foldl (fun env r => env.setVal (t := r.ty) r.name r.init) HEnv.empty
  let memInit : String → MemRuntime := fun memName =>
    match m.mems.find? (·.name == memName) with
    | some mem =>
      let dataFn : Nat → Nat :=
        if mem.initData.isEmpty then fun _ => 0
        else fun a => mem.initData.getD a 0
      { data := dataFn, syncLatch := 0, extraLatches := mem.extraReads.map fun rp => (rp.suffix, 0) }
    | none => { data := fun _ => 0, syncLatch := 0, extraLatches := [] }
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

/-- Number of combinational "boundary" nodes of a module whose values are produced outside the
    in-order wire sweep: every `combLUT` read port plus every declared submodule output port.
    Any acyclic dependency chain through such nodes has at most this many hops, so this many
    settling rounds (plus one final round) reach the unique combinational fixpoint. -/
def combPortCount (m : HModule) : Nat :=
  (m.mems.map fun mem => match mem.kind with
    | .combLUT  => mem.extraReads.length + 1
    | .syncBRAM => 0).sum +
  (m.submods.map fun sub => sub.outPorts.length).sum

/-- Execute one clock cycle of a module (including combinational wires, explicit
    `syncBRAM`/`combLUT` memories with `rEn`, hierarchical submodule instances, and guarded atomic rules).
    Combinational values are resolved in dependency order: one *settling round* sweeps the wires
    (in declaration order), the `combLUT` read ports, and the child submodules; `combPortCount m`
    settling rounds followed by a final round reach the exact combinational fixpoint for every
    design accepted by `Check.checkDesign` (combLUT -> wire -> combLUT and
    submodule -> wire -> submodule chains included). Returns `(nextState, outputEnv)`. -/
def stepModule (fuel : Nat) (lookupMod : String → Option HModule)
    (m : HModule) (st : ModState) (inEnv : HEnv) : ModState × HEnv :=
  -- 1. Current registers + external inputs
  let env0 := m.inputs.foldl (fun env p =>
    env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  -- 2. Expose syncBRAM registered read outputs (`<mem>_rdata` and `<mem>_<suffix>_rdata`)
  let env1 := m.mems.foldl (fun env mem =>
    match mem.kind with
    | .syncBRAM =>
      let rt := st.mems mem.name
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rt.syncLatch)
      mem.extraReads.foldl (fun e rp =>
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch rt rp.suffix))) envA
    | .combLUT => env) env0
  -- 3-5. One combinational settling round: wires, `combLUT` reads, then child submodules
  let combRound : HEnv → List (String × ModState) × HEnv := fun envIn =>
    -- 3. Combinational pass over wires
    let env2 := m.wires.foldl (fun env w =>
      env.setVal (t := w.ty) w.name (w.expr.eval env)) envIn
    -- 4. Expose combLUT combinational read outputs (`<mem>_rdata` and `<mem>_<suffix>_rdata`)
    let env3 := m.mems.foldl (fun env mem =>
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
      | .syncBRAM => env) env2
    -- 5. Step child submodules hierarchically and bind `<inst>_<outPort>` into parent env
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
  -- Settle combinational boundary nodes in dependency order, then run the final round
  let envS := Nat.repeat (fun e => (combRound e).2) (combPortCount m) env1
  let (nextChildren, env4) : List (String × ModState) × HEnv := combRound envS
  -- 6. Final combinational pass over wires (wires reading combLUT / submodule outputs)
  let readEnv : HEnv := m.wires.foldl (fun (env : HEnv) (w : WireDecl) =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) env4
  -- 7. Evaluate module outputs
  let outEnv : HEnv := m.outputs.foldl (fun (env : HEnv) (o : OutAssign) =>
    env.setVal (t := o.ty) o.name (o.expr.eval readEnv)) HEnv.empty
  -- 8. Next register state via priority-ordered guarded atomic rules
  let nextRegs : HEnv := m.rules.foldl (stepRule readEnv) st.regs
  -- 9. Next memory state (read-first sync latches gated by `rEn` + byte-masked synchronous write)
  let nextMems : String → MemRuntime := fun memName =>
    match m.mems.find? (fun (mem : MemDecl) => mem.name == memName) with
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
  (.mk nextRegs nextMems nextChildren, outEnv)

/-- Step ONLY a single clock domain `domName` of a multi-clock module (e.g. `"wr"` vs `"rd"`
    on `AsyncFIFO4DualClk`), allowing exact asynchronous clock-ratio simulation in pure Lean! -/
def stepModuleDomain (domName : String) (m : HModule) (st : ModState) (inEnv : HEnv) :
    ModState × HEnv :=
  let env0 := m.inputs.foldl (fun env p =>
    env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  let env1 := m.mems.foldl (fun env mem =>
    match mem.kind with
    | .syncBRAM =>
      let rt := st.mems mem.name
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rt.syncLatch)
      mem.extraReads.foldl (fun e rp =>
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch rt rp.suffix))) envA
    | .combLUT => env) env0
  let combRound : HEnv → HEnv := fun envIn =>
    let env2 := m.wires.foldl (fun env w =>
      env.setVal (t := w.ty) w.name (w.expr.eval env)) envIn
    m.mems.foldl (fun env mem =>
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
      | .syncBRAM => env) env2
  -- Same dependency-ordered settling as `stepModule` (no submodules are stepped per-domain)
  let env3 := combRound (Nat.repeat combRound (combPortCount m) env1)
  let readEnv := m.wires.foldl (fun env w =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) env3
  let outEnv := m.outputs.foldl (fun env o =>
    env.setVal (t := o.ty) o.name (o.expr.eval readEnv)) HEnv.empty
  let domRules := m.rules.filter fun r => (m.findDomain r.domain).name == domName
  let nextRegs := domRules.foldl (stepRule readEnv) st.regs
  let nextMems : String → MemRuntime := fun memName =>
    match m.mems.find? (fun mem => mem.name == memName) with
    | some mem =>
      if (m.findDomain mem.domain).name == domName then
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
            | none => (fun a => if a == wAddr then wData else cur.data a)
            | some strbExpr =>
              let merged := applyByteMask (cur.data wAddr) wData (strbExpr.eval readEnv).toNat (max (mem.dataWidth / 8) 1)
              (fun a => if a == wAddr then merged else cur.data a)
          else cur.data
        let nextLatch := if rEn then cur.data rAddr else cur.syncLatch
        let nextExtra := mem.extraReads.map fun rp =>
          let ra := (rp.rAddr.eval readEnv).toNat % depth
          let re := rp.rEn.eval readEnv
          (rp.suffix, if re then cur.data ra else getExtraLatch cur rp.suffix)
        { data := nextData, syncLatch := nextLatch, extraLatches := nextExtra }
      else st.mems memName
    | none => st.mems memName
  (.mk nextRegs nextMems st.children, outEnv)

/-- Evaluate all `HAssert`s of a module in the given combinational environment;
    returns list of failing assertion messages (empty = all passed). -/
def checkModuleAsserts (m : HModule) (readEnv : HEnv) : List String :=
  m.asserts.filterMap fun a =>
    if a.cond.eval readEnv then none else some s!"{m.name}.{a.name}: {a.msg}"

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

/-- Run a design and return the full trace of `(inEnv, outEnv, nextModState)` per cycle
    (used by VCD waveform dumping and property checking). -/
def traceDesign (d : HDesign) (inputs : List HEnv) : List (HEnv × HEnv × ModState) :=
  let initSt := initDesignState d
  (inputs.foldl (fun (st, tr) inp =>
    let (st', out) := stepDesign d st inp
    (st', tr ++ [(inp, out, st')])) (initSt, [])).2

end LambdaHDL
