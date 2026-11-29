import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Settle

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
    submodule -> wire -> submodule chains included). Returns `(nextState, outputEnv)`.
    This is the reference semantics; compiled code runs `stepModuleFast` instead (equal by
    `stepModule_eq_fast`, `@[csimp]`), which stops settling at the first round that changes
    nothing and uses hash-map-backed environments. -/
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

/-! ## Compiled implementation of `stepModule` (`stepModuleFast`, `@[csimp]`)

`stepModule` is the reference semantics; its compiled code would be slow for two reasons: it
always runs `combPortCount m` settling rounds, and `HEnv` is a chain of closures, so every lookup
walks back through every earlier write (including the rule updates of all earlier cycles).

`stepModuleFast` computes the same function faster:
- Every settling round recomputes only the typed slots in `combSlots m` (wires, `combLUT` read
  ports, submodule outputs) and leaves all other slots unchanged (`combRoundF_agreeOff`). So once
  a round leaves those values unchanged the environment is a fixpoint and the remaining rounds are
  identities; `settleRoundsF` checks this after each round (`agreeOn`, a decidable comparison on
  the finitely many written slots) and stops early (`settleRounds_eq`).
- Environments inside a cycle are hash-map backed (`FEnv`, `FEnv.view_set`), and the next register
  state is snapshotted into a hash map (`cacheOn_eq`).

`stepModule_eq_fast` proves `stepModule = stepModuleFast` with no hypotheses, and `@[csimp]` makes
compiled code use the fast version. The kernel definition, and every proof about it, is unchanged.
The same is done for `stepModuleDomain`. -/

namespace Settle

/-- Typed slots written by the `combLUT` read ports of `mem`. -/
def memSlots (mem : MemDecl) : List (String × HType) :=
  match mem.kind with
  | .combLUT => (mem.name ++ "_rdata", HType.bv mem.dataWidth) ::
      mem.extraReads.map (fun rp => (s!"{mem.name}_{rp.suffix}_rdata", HType.bv mem.dataWidth))
  | .syncBRAM => []

/-- Typed slots `(name, type)` that one settling round of `m` may write. -/
def combSlots (m : HModule) : List (String × HType) :=
  m.wires.map (fun w => (w.name, w.ty)) ++
  m.mems.flatMap memSlots ++
  m.submods.flatMap (fun sub => sub.outPorts.map fun op => (sub.instName ++ "_" ++ op.name, op.ty))

/-- Steps 1-2 of `stepModule`: registers, external inputs and `syncBRAM` read latches. -/
def env1Of (m : HModule) (st : ModState) (inEnv : HEnv) : HEnv :=
  let env0 := m.inputs.foldl (fun env p =>
    env.setVal (t := p.ty) p.name (inEnv.lookup p.ty p.name)) st.regs
  m.mems.foldl (fun env mem =>
    match mem.kind with
    | .syncBRAM =>
      let rt := st.mems mem.name
      let envA := env.setBV (w := mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rt.syncLatch)
      mem.extraReads.foldl (fun e rp =>
        e.setBV (w := mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch rt rp.suffix))) envA
    | .combLUT => env) env0

/-- One settling round of `stepModule` (steps 3-5), with the child step passed explicitly
    (`none` = fuel exhausted: children are not stepped). -/
def combRoundF (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv))
    (m : HModule) (st : ModState) (envIn : HEnv) : List (String × ModState) × HEnv :=
  let env2 := m.wires.foldl (fun env w =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) envIn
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
  match child with
  | none => (st.children, env3)
  | some step =>
    m.submods.foldl (fun (acc : List (String × ModState) × HEnv) (sub : SubModInst) =>
      let (accC, env) := acc
      match lookupMod sub.moduleName with
      | some cm =>
        let childIn := sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
          cenv.setVal (t := iw.ty) iw.portName (iw.expr.eval env)) HEnv.empty
        let childSt := st.getChild sub.instName
        let (nextChildSt, childOut) := step cm childSt childIn
        let env' := sub.outPorts.foldl (fun (e : HEnv) (op : PortDecl) =>
          e.setVal (t := op.ty) (sub.instName ++ "_" ++ op.name) (childOut.lookup op.ty op.name)) env
        (accC ++ [(sub.instName, nextChildSt)], env')
      | none => (accC, env)) ([], env3)

/-- Steps 6-9 of `stepModule`, from the final round's `(nextChildren, env4)`. -/
def stepTail (m : HModule) (st : ModState) (r : List (String × ModState) × HEnv) :
    ModState × HEnv :=
  let (nextChildren, env4) := r
  let readEnv : HEnv := m.wires.foldl (fun (env : HEnv) (w : WireDecl) =>
    env.setVal (t := w.ty) w.name (w.expr.eval env)) env4
  let outEnv : HEnv := m.outputs.foldl (fun (env : HEnv) (o : OutAssign) =>
    env.setVal (t := o.ty) o.name (o.expr.eval readEnv)) HEnv.empty
  let nextRegs : HEnv := m.rules.foldl (stepRule readEnv) st.regs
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

theorem stepModule_zero (lookupMod : String → Option HModule) (m : HModule) (st : ModState)
    (inEnv : HEnv) :
    stepModule 0 lookupMod m st inEnv =
      stepTail m st (combRoundF lookupMod none m st
        (Nat.repeat (fun e => (combRoundF lookupMod none m st e).2) (combPortCount m)
          (env1Of m st inEnv))) := rfl

theorem stepModule_succ (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule)
    (st : ModState) (inEnv : HEnv) :
    stepModule (fuel + 1) lookupMod m st inEnv =
      stepTail m st (combRoundF lookupMod (some (stepModule fuel lookupMod)) m st
        (Nat.repeat (fun e => (combRoundF lookupMod (some (stepModule fuel lookupMod)) m st e).2)
          (combPortCount m) (env1Of m st inEnv))) := rfl

/-- Every settling round writes only slots in `combSlots m`. -/
theorem combRoundF_agreeOff (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv)) (m : HModule) (st : ModState)
    (e : HEnv) : AgreeOff (combSlots m) e (combRoundF lookupMod child m st e).2 := by
  have hWires : ∀ e', AgreeOff (combSlots m) e' (m.wires.foldl (fun env w =>
      env.setVal (t := w.ty) w.name (w.expr.eval env)) e') :=
    AgreeOff.foldl _ m.wires fun w hw e' =>
      AgreeOff.setVal e' w.name _ (by
        simp only [combSlots, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨w, hw, rfl⟩))
  have hMems : ∀ e', AgreeOff (combSlots m) e' (m.mems.foldl (fun env mem =>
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
    | .syncBRAM => env) e') := by
    refine AgreeOff.foldl _ m.mems fun mem hmem e' => ?_
    have hSlots : ∀ s ∈ memSlots mem, s ∈ combSlots m := by
      intro s hs
      simp only [combSlots, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨mem, hmem, hs⟩)
    unfold memSlots at hSlots
    revert hSlots
    cases mem.kind with
    | syncBRAM => intro _; exact AgreeOff.refl _ _
    | combLUT =>
      intro hSlots
      dsimp only
      refine AgreeOff.trans (AgreeOff.setVal (t := .bv mem.dataWidth) e' (mem.name ++ "_rdata") _
        (hSlots _ List.mem_cons_self)) (AgreeOff.foldl _ mem.extraReads (fun rp hrp e'' => ?_) _)
      exact AgreeOff.setVal (t := .bv mem.dataWidth) e'' _ _
        (hSlots _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hrp)))
  refine (hWires e).trans ((hMems _).trans ?_)
  unfold combRoundF
  cases child with
  | none => exact AgreeOff.refl _ _
  | some step =>
    dsimp only
    refine AgreeOff.foldl_snd _ m.submods (fun sub hsub accC env => ?_) _ _
    dsimp only
    cases lookupMod sub.moduleName with
    | none => exact AgreeOff.refl _ _
    | some cm =>
      dsimp only
      refine AgreeOff.foldl _ sub.outPorts (fun op hop e'' => ?_) _
      refine AgreeOff.setVal e'' _ _ ?_
      simp only [combSlots, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨sub, hsub, op, hop, rfl⟩


/-! ### The same steps over hash-map-backed environments (`FEnv`) -/

/-- Typed slots kept in the hash-map snapshot of the next register state: the declared registers,
    the `combLUT` read ports and the submodule outputs. Lookups of other slots fall back to the
    previous state's environment (and from there to earlier cycles). In a checked design every
    expression reads inputs or `syncBRAM` latches (both in the per-cycle map), earlier wires (in
    the per-cycle map once written) or these slots, so no read walks back through earlier
    cycles. Any list is sound (`cacheOn_eq`); this one only matters for speed. -/
def stateSlots (m : HModule) : List (String × HType) :=
  m.regs.map (fun r => (r.name, r.ty)) ++ m.mems.flatMap memSlots ++
  m.submods.flatMap (fun sub => sub.outPorts.map fun op => (sub.instName ++ "_" ++ op.name, op.ty))

/-- `env1Of` over `FEnv`. -/
def env1FF (m : HModule) (st : ModState) (inEnv : HEnv) : FEnv :=
  m.mems.foldl (fun fe mem =>
    match mem.kind with
    | .syncBRAM =>
      let rt := st.mems mem.name
      let feA := fe.set (t := .bv mem.dataWidth) (mem.name ++ "_rdata")
        (BitVec.ofNat mem.dataWidth rt.syncLatch)
      mem.extraReads.foldl (fun e rp =>
        e.set (t := .bv mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata"
          (BitVec.ofNat mem.dataWidth (getExtraLatch rt rp.suffix))) feA
    | .combLUT => fe)
    (m.inputs.foldl (fun fe p => fe.set (t := p.ty) p.name (inEnv.lookup p.ty p.name))
      (FEnv.ofEnv st.regs))

theorem env1FF_view (m : HModule) (st : ModState) (inEnv : HEnv) :
    (env1FF m st inEnv).view = env1Of m st inEnv := by
  unfold env1FF env1Of
  dsimp only
  apply FEnv.foldl_view'
  · intro fe mem
    cases mem.kind with
    | combLUT => rfl
    | syncBRAM =>
      dsimp only
      apply FEnv.foldl_view'
      · intro fe' rp; exact FEnv.view_setBV fe' _ _
      · exact FEnv.view_setBV fe _ _
  · apply FEnv.foldl_view'
    · intro fe p; exact FEnv.view_set fe _ _
    · exact FEnv.view_ofEnv _

/-- The wire sweep over `FEnv`. -/
def wiresFF (ws : List WireDecl) (fe : FEnv) : FEnv :=
  ws.foldl (fun fe w => fe.set (t := w.ty) w.name (materialize w.ty (w.expr.evalF fe))) fe

theorem wiresFF_view (ws : List WireDecl) (fe : FEnv) :
    (wiresFF ws fe).view = ws.foldl (fun env w => env.setVal (t := w.ty) w.name (w.expr.eval env)) fe.view :=
  FEnv.foldl_view' (fun fe _ => by rw [FEnv.view_set, materialize_eq, HExpr.evalF_eq]) rfl

/-- Steps 4-5 of a settling round over `FEnv` (`combLUT` reads, then submodules), applied to
    the environment after the wire sweep. -/
def combRoundFF (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv))
    (m : HModule) (st : ModState) (fe2 : FEnv) : List (String × ModState) × FEnv :=
  let fe3 := m.mems.foldl (fun fe mem =>
    match mem.kind with
    | .combLUT =>
      let depth := 2 ^ mem.addrWidth
      let rAddr := (mem.rAddr.evalF fe).toNat % depth
      let rVal  := (st.mems mem.name).data rAddr
      let feA := fe.set (t := .bv mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rVal)
      mem.extraReads.foldl (fun e rp =>
        let ra := (rp.rAddr.evalF fe).toNat % depth
        let rv := (st.mems mem.name).data ra
        e.set (t := .bv mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata" (BitVec.ofNat mem.dataWidth rv)) feA
    | .syncBRAM => fe) fe2
  match child with
  | none => (st.children, fe3)
  | some step =>
    m.submods.foldl (fun (acc : List (String × ModState) × FEnv) (sub : SubModInst) =>
      let (accC, fe) := acc
      match lookupMod sub.moduleName with
      | some cm =>
        let childIn := sub.inWires.foldl (fun (cenv : HEnv) (iw : SubInputWire) =>
          cenv.setVal (t := iw.ty) iw.portName (iw.expr.evalF fe)) HEnv.empty
        let childSt := st.getChild sub.instName
        let (nextChildSt, childOut) := step cm childSt childIn
        let fe' := sub.outPorts.foldl (fun (e : FEnv) (op : PortDecl) =>
          e.set (t := op.ty) (sub.instName ++ "_" ++ op.name) (childOut.lookup op.ty op.name)) fe
        (accC ++ [(sub.instName, nextChildSt)], fe')
      | none => (accC, fe)) ([], fe3)

theorem combRoundFF_view (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv)) (m : HModule) (st : ModState)
    (fe : FEnv) :
    ((combRoundFF lookupMod child m st (wiresFF m.wires fe)).1,
      (combRoundFF lookupMod child m st (wiresFF m.wires fe)).2.view) =
      combRoundF lookupMod child m st fe.view := by
  have hMems : ∀ fe0 : FEnv, ∀ e0 : HEnv, fe0.view = e0 →
      (m.mems.foldl (fun fe mem =>
        match mem.kind with
        | .combLUT =>
          let depth := 2 ^ mem.addrWidth
          let rAddr := (mem.rAddr.evalF fe).toNat % depth
          let rVal  := (st.mems mem.name).data rAddr
          let feA := fe.set (t := .bv mem.dataWidth) (mem.name ++ "_rdata") (BitVec.ofNat mem.dataWidth rVal)
          mem.extraReads.foldl (fun e rp =>
            let ra := (rp.rAddr.evalF fe).toNat % depth
            let rv := (st.mems mem.name).data ra
            e.set (t := .bv mem.dataWidth) s!"{mem.name}_{rp.suffix}_rdata" (BitVec.ofNat mem.dataWidth rv)) feA
        | .syncBRAM => fe) fe0).view =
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
        | .syncBRAM => env) e0 := by
    intro fe0 e0 he
    apply FEnv.foldl_view' _ he
    intro fe mem
    cases mem.kind with
    | syncBRAM => rfl
    | combLUT =>
      dsimp only
      simp only [HExpr.evalF_eq]
      apply FEnv.foldl_view'
      · intro fe' rp; exact FEnv.view_setBV fe' _ _
      · exact FEnv.view_setBV fe _ _
  have h3 := hMems _ _ (wiresFF_view m.wires fe)
  unfold combRoundFF combRoundF
  dsimp only
  cases child with
  | none => simp only [h3]
  | some step =>
    dsimp only
    apply FEnv.foldl_view_pair' _ h3
    intro accC fe sub
    dsimp only
    cases lookupMod sub.moduleName with
    | none => rfl
    | some cm =>
      dsimp only
      simp only [HExpr.evalF_eq]
      congr 1
      exact FEnv.foldl_view' (fun e op => FEnv.view_set e _ _) rfl

/-- One settling round over `FEnv`: `((nextChildren, afterWires), afterRound)`. The environment
    right after the wire sweep is kept so that, when the round turns out to be a fixpoint, the
    final wire sweep of the cycle can reuse it (`stepModule_eq_fast`). -/
def combRoundFX (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv))
    (m : HModule) (st : ModState) (fe : FEnv) :
    (List (String × ModState) × FEnv) × FEnv :=
  let fe2 := wiresFF m.wires fe
  let r := combRoundFF lookupMod child m st fe2
  ((r.1, fe2), r.2)

theorem combRoundFX_view (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv)) (m : HModule) (st : ModState)
    (fe : FEnv) :
    ((combRoundFX lookupMod child m st fe).1.1, (combRoundFX lookupMod child m st fe).2.view) =
      combRoundF lookupMod child m st fe.view :=
  combRoundFF_view lookupMod child m st fe

/-- Finish a cycle from the result of `settle1F`: reuse the last round's wire sweep when the
    settling stopped at a fixpoint, otherwise sweep the wires once more. -/
def readEnvF (m : HModule) (res : ((List (String × ModState) × FEnv) × FEnv) × Bool) : FEnv :=
  if res.2 then res.1.1.2 else wiresFF m.wires res.1.2

theorem readEnvF_view (lookupMod : String → Option HModule)
    (child : Option (HModule → ModState → HEnv → ModState × HEnv)) (m : HModule) (st : ModState)
    (n : Nat) (fe : FEnv) :
    (readEnvF m (settle1F (combRoundFX lookupMod child m st) (combSlots m) n fe)).view =
      m.wires.foldl (fun env w => env.setVal (t := w.ty) w.name (w.expr.eval env))
        (settle1F (combRoundFX lookupMod child m st) (combSlots m) n fe).1.2.view := by
  unfold readEnvF
  split
  · rename_i hex
    obtain ⟨i, hi, hiv⟩ := settle1F_exit Prod.fst _ _ _ (combRoundFX_view lookupMod child m st)
      (combRoundF_agreeOff lookupMod child m st) n fe hex
    rw [hi, ← hiv]
    exact wiresFF_view m.wires i
  · exact wiresFF_view m.wires _

/-- `RegUpdate.apply` over `FEnv` (updated vectors are materialized as arrays). -/
def applyF (readF : FEnv) (fe : FEnv) : RegUpdate → FEnv
  | .setReg name ty val => fe.set (t := ty) name (val.evalF readF)
  | .setVecElem name n _ _ el idx val =>
    let curVec := fe.get (.vec n el) name
    let iNat   := (idx.evalF readF).toNat % n
    let newVal := val.evalF readF
    let nextVec : Fin n → el.denote := fun k =>
      if k.val == iNat then newVal else curVec k
    fe.set (t := .vec n el) name (materializeB (.vec n el) nextVec).fn

theorem applyF_view (readF : FEnv) (fe : FEnv) (u : RegUpdate) :
    (applyF readF fe u).view = RegUpdate.apply readF.view fe.view u := by
  cases u with
  | setReg name ty val => rw [applyF, FEnv.view_set, HExpr.evalF_eq]; rfl
  | setVecElem name n idxW hn el idx val =>
    simp only [applyF, RegUpdate.apply]
    rw [FEnv.view_set, materializeB_fn, HExpr.evalF_eq, HExpr.evalF_eq, ← FEnv.lookup_view]
    rfl

/-- `stepRule` over `FEnv`. -/
def stepRuleF (readF : FEnv) (fe : FEnv) (r : HRule) : FEnv :=
  if r.guard.evalF readF then r.updates.foldl (applyF readF) fe else fe

theorem stepRuleF_view (readF : FEnv) (fe : FEnv) (r : HRule) :
    (stepRuleF readF fe r).view = stepRule readF.view fe.view r := by
  unfold stepRuleF stepRule
  rw [HExpr.evalF_eq]
  split
  · exact FEnv.foldl_view' (fun fe u => applyF_view readF fe u) rfl
  · rfl

/-- `stepTail` over `FEnv`; also snapshots the next register state (`cacheOn`) and the next
    memory states (`cacheFnB`) so later reads do not re-run the updates of every earlier cycle. -/
def stepTailF (m : HModule) (st : ModState) (nextChildren : List (String × ModState))
    (readF : FEnv) : ModState × HEnv :=
  let readEnv : HEnv := readF.view
  let outEnv : HEnv := (m.outputs.foldl (fun (fe : FEnv) (o : OutAssign) =>
    fe.set (t := o.ty) o.name (o.expr.evalF readF)) (FEnv.ofEnv HEnv.empty)).view
  let nextRegs : HEnv :=
    cacheOn (stateSlots m) (m.rules.foldl (stepRuleF readF) (FEnv.ofEnv st.regs)).view
  let nextMems : String → MemRuntime := (cacheFnB (m.mems.map (·.name)) fun memName =>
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
    | none => st.mems memName).fn
  (.mk nextRegs nextMems nextChildren, outEnv)

theorem stepTailF_eq (m : HModule) (st : ModState) (nc : List (String × ModState))
    (readF : FEnv) (env4 : HEnv)
    (h : readF.view = m.wires.foldl (fun env w => env.setVal (t := w.ty) w.name (w.expr.eval env)) env4) :
    stepTailF m st nc readF = stepTail m st (nc, env4) := by
  unfold stepTailF stepTail
  dsimp only
  have ho : (m.outputs.foldl (fun (fe : FEnv) (o : OutAssign) =>
      fe.set (t := o.ty) o.name (o.expr.evalF readF)) (FEnv.ofEnv HEnv.empty)).view =
      m.outputs.foldl (fun (env : HEnv) (o : OutAssign) =>
        env.setVal (t := o.ty) o.name (o.expr.eval readF.view)) HEnv.empty :=
    FEnv.foldl_view' (fun fe o => by rw [FEnv.view_set, HExpr.evalF_eq]) (FEnv.view_ofEnv _)
  rw [cacheOn_eq, cacheFnB_fn, ho,
    FEnv.foldl_view' (fun fe r => stepRuleF_view _ fe r) (FEnv.view_ofEnv st.regs), h]

end Settle

open Settle in
/-- Compiled implementation of `stepModule` (see `stepModule_eq_fast`). -/
def stepModuleFast : Nat → (String → Option HModule) → HModule → ModState → HEnv →
    ModState × HEnv
  | 0, lookupMod, m, st, inEnv =>
    let res := settle1F (combRoundFX lookupMod none m st) (combSlots m) (combPortCount m)
      (env1FF m st inEnv)
    stepTailF m st res.1.1.1 (readEnvF m res)
  | fuel + 1, lookupMod, m, st, inEnv =>
    let res := settle1F
      (combRoundFX lookupMod (some fun cm cst cin => stepModuleFast fuel lookupMod cm cst cin) m st)
      (combSlots m) (combPortCount m) (env1FF m st inEnv)
    stepTailF m st res.1.1.1 (readEnvF m res)

open Settle in
/-- `stepModule` and its compiled implementation agree on every module, state and input. -/
@[csimp] theorem stepModule_eq_fast : @stepModule = @stepModuleFast := by
  funext fuel
  induction fuel with
  | zero =>
    funext lookupMod m st inEnv
    have hv := settle1F_view Prod.fst _ _ _ (combRoundFX_view lookupMod none m st)
      (combRoundF_agreeOff _ _ m st) (combPortCount m) (env1FF m st inEnv)
    rw [env1FF_view] at hv
    rw [stepModule_zero, stepModuleFast, ← hv]
    exact (stepTailF_eq _ _ _ _ _ (readEnvF_view _ _ _ _ _ _)).symm
  | succ fuel ih =>
    funext lookupMod m st inEnv
    have hv := settle1F_view Prod.fst _ _ _
      (combRoundFX_view lookupMod (some (stepModule fuel lookupMod)) m st)
      (combRoundF_agreeOff _ _ m st) (combPortCount m) (env1FF m st inEnv)
    rw [env1FF_view] at hv
    have hc : (stepModule fuel lookupMod) =
        fun cm cst cin => stepModuleFast fuel lookupMod cm cst cin := by
      rw [ih]
    rw [stepModule_succ, ← hv, stepModuleFast, ← hc]
    exact (stepTailF_eq _ _ _ _ _ (readEnvF_view _ _ _ _ _ _)).symm

namespace Settle

/-- Everything `stepModuleDomain` does after the final wire sweep. -/
def domTail (domName : String) (m : HModule) (st : ModState) (readEnv : HEnv) : ModState × HEnv :=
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

theorem stepModuleDomain_unfold (domName : String) (m : HModule) (st : ModState) (inEnv : HEnv) :
    stepModuleDomain domName m st inEnv =
      domTail domName m st (m.wires.foldl (fun env w =>
        env.setVal (t := w.ty) w.name (w.expr.eval env)) (combRoundF (fun _ => none) none m st
          (Nat.repeat (fun e => (combRoundF (fun _ => none) none m st e).2) (combPortCount m)
            (env1Of m st inEnv))).2) := rfl

end Settle

open Settle in
/-- Compiled implementation of `stepModuleDomain` (see `stepModuleDomain_eq_fast`). -/
def stepModuleDomainFast (domName : String) (m : HModule) (st : ModState) (inEnv : HEnv) :
    ModState × HEnv :=
  let res := settle1F (combRoundFX (fun _ => none) none m st) (combSlots m) (combPortCount m)
    (env1FF m st inEnv)
  domTail domName m st (readEnvF m res).view

open Settle in
/-- `stepModuleDomain` and its compiled implementation agree on every input. -/
@[csimp] theorem stepModuleDomain_eq_fast : @stepModuleDomain = @stepModuleDomainFast := by
  funext domName m st inEnv
  have h := congrArg Prod.snd
    (settle1F_view Prod.fst _ _ (combSlots m) (combRoundFX_view (fun _ => none) none m st)
      (combRoundF_agreeOff _ _ m st) (combPortCount m) (env1FF m st inEnv))
  simp only at h
  rw [stepModuleDomain_unfold, stepModuleDomainFast, readEnvF_view, h, env1FF_view]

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
