import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Type-Safe Monadic Hardware Builder (`LambdaHDL.Core.Builder`)

Provides an ergonomic, zero-string-typo `ModuleM` monad (superseding Sparkle's
fragile `circuit do` + `declare_signal_state` macros!) for constructing arbitrarily
large `HModule`s (including pipelined GPU cores and multi-core meshes):

- `input name ty : ModuleM (HExpr ty)`
- `wire name expr : ModuleM (HExpr ty)`
- `reg name init : ModuleM (RegRef ty)` (with `.val` and `.set`)
- `regVec name n el init : ModuleM (VecRegRef n el)` (with `.val`, `.get`, `.idx`, `.setElem`, `.setAll`)
- `memBRAM` / `memLUT` (returns typed `rdata : HExpr (.bv dw)` handle!)
- `whenRule name guard do ...` (Bluespec-style atomic rule builder with `r <== val` and `v.setElem`!)
- `submod instName childMod inWires` (typed submodule instantiation with `.out` lookup!)
- `rvInput` / `rvOutput` (typed `ReadyValid` stream ports!)
- `assertProp name cond msg` (formal hardware assertions!)
-/

namespace LambdaHDL.Builder

open LambdaHDL

/-- Typed handle to a scalar or bitvector register. -/
structure RegRef (ty : HType) where
  name : String

namespace RegRef
def val {ty : HType} (r : RegRef ty) : HExpr ty := .ref ty r.name
def set {ty : HType} (r : RegRef ty) (v : HExpr ty) : RegUpdate := .setReg r.name ty v
end RegRef

/-- Typed handle to a `Vec n el` register array. -/
structure VecRegRef (n : Nat) (el : HType) where
  name : String

namespace VecRegRef
def val {n : Nat} {el : HType} (r : VecRegRef n el) : HExpr (.vec n el) :=
  .ref (.vec n el) r.name

def get {n : Nat} {el : HType} (r : VecRegRef n el) (i : Fin n) : HExpr el :=
  .vecGet r.val i

def idx {n idxW : Nat} {el : HType} (hn : n > 0) (r : VecRegRef n el) (ix : HExpr (.bv idxW)) : HExpr el :=
  .vecIdx hn r.val ix

def setElem {n idxW : Nat} {el : HType} (hn : n > 0) (r : VecRegRef n el)
    (ix : HExpr (.bv idxW)) (v : HExpr el) : RegUpdate :=
  .setVecElem r.name n idxW hn el ix v

def setAll {n : Nat} {el : HType} (r : VecRegRef n el) (v : HExpr (.vec n el)) : RegUpdate :=
  .setReg r.name (.vec n el) v
end VecRegRef

/-- Typed handle to a named signal (input or wire), preventing raw string typos across helper functions. -/
structure Sig (ty : HType) where
  name : String

namespace Sig
def expr {ty : HType} (s : Sig ty) : HExpr ty := .ref ty s.name
instance {ty : HType} : Coe (Sig ty) (HExpr ty) := ⟨Sig.expr⟩
end Sig

/-- Typed handle to an explicit memory (`syncBRAM` or `combLUT`). -/
structure MemRef (addrWidth dataWidth : Nat) where
  name : String

namespace MemRef
def rdata {aw dw : Nat} (m : MemRef aw dw) : HExpr (.bv dw) :=
  .ref (.bv dw) (m.name ++ "_rdata")
end MemRef

/-- Handle to an instantiated submodule (`u_inst`), exposing typed output references. -/
structure SubModHandle where
  instName : String
  outPorts : List PortDecl

def SubModHandle.out (h : SubModHandle) (portName : String) (ty : HType) : HExpr ty :=
  .ref ty s!"{h.instName}_{portName}"

/-! ### Kernel-cheap typed port membership checks

The typed-submodule obligations are stated as *Bool-valued* equations
`portListHas ports name ty = true`, where `portListHas` / `HType.eqb` are plain structural
recursions (no `List.any` closures, no `DecidableEq`-instance search, `Nat.beq` for widths).
They are discharged by `typed_submod_check` (= `decide +kernel`), which skips the elaborator's
`Meta.whnf` entirely and lets the Lean *kernel* evaluate `child` (including its whole
`ModuleM` builder program) once. This scales to wide wire-DAG children (thousands of wires,
e.g. `Examples.WideMulPipe.mulPipeMod 32`) within default `maxRecDepth`/`maxHeartbeats`,
whereas plain `by decide` times out. No axioms are introduced (`decide +kernel` produces an
ordinary `Eq.refl`-checked proof; unlike `native_decide` it does not use `Lean.ofReduceBool`). -/

/-- Structural, kernel-friendly `HType` equality (`Nat.beq` on widths/lengths). -/
def _root_.LambdaHDL.HType.eqb : HType → HType → Bool
  | .bit,       .bit       => true
  | .bv w1,     .bv w2     => Nat.beq w1 w2
  | .vec n1 e1, .vec n2 e2 => Nat.beq n1 n2 && HType.eqb e1 e2
  | _,          _          => false

/-- Structural port-list membership test on `(name, ty)` pairs. -/
def portListHas : List PortDecl → String → HType → Bool
  | [],      _,    _  => false
  | p :: ps, name, ty => (p.name == name && HType.eqb p.ty ty) || portListHas ps name ty

/-- Structural output-list membership test on `(name, ty)` pairs. -/
def outListHas : List OutAssign → String → HType → Bool
  | [],      _,    _  => false
  | o :: os, name, ty => (o.name == name && HType.eqb o.ty ty) || outListHas os name ty

/-- `true` iff `m` declares an input port `name : ty`. -/
def _root_.LambdaHDL.HModule.hasInputB (m : HModule) (name : String) (ty : HType) : Bool :=
  portListHas m.inputs name ty

/-- `true` iff `m` declares an output port `name : ty`. -/
def _root_.LambdaHDL.HModule.hasOutputB (m : HModule) (name : String) (ty : HType) : Bool :=
  outListHas m.outputs name ty

theorem _root_.LambdaHDL.HType.eqb_iff (a b : HType) : HType.eqb a b = true ↔ a = b := by
  induction a generalizing b with
  | bit => cases b <;> simp [HType.eqb]
  | bv w => cases b <;> simp [HType.eqb]
  | vec n e ih => cases b <;> simp [HType.eqb, ih]

theorem portListHas_sound : ∀ (ps : List PortDecl) (name : String) (ty : HType),
    portListHas ps name ty = true → ∃ p ∈ ps, p.name = name ∧ p.ty = ty
  | [], _, _, h => by simp [portListHas] at h
  | p :: ps, name, ty, h => by
    simp only [portListHas, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, HType.eqb_iff] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨p, by simp, h1, h2⟩
    · obtain ⟨q, hq, hq'⟩ := portListHas_sound ps name ty h
      exact ⟨q, by simp [hq], hq'⟩

theorem outListHas_sound : ∀ (os : List OutAssign) (name : String) (ty : HType),
    outListHas os name ty = true → ∃ o ∈ os, o.name = name ∧ o.ty = ty
  | [], _, _, h => by simp [outListHas] at h
  | o :: os, name, ty, h => by
    simp only [outListHas, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, HType.eqb_iff] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨o, by simp, h1, h2⟩
    · obtain ⟨q, hq, hq'⟩ := outListHas_sound os name ty h
      exact ⟨q, by simp [hq], hq'⟩

/-- Soundness of the cheap check: it agrees with the obvious membership specification. -/
theorem _root_.LambdaHDL.HModule.hasInputB_sound (m : HModule) (name : String) (ty : HType)
    (h : m.hasInputB name ty = true) : ∃ p ∈ m.inputs, p.name = name ∧ p.ty = ty :=
  portListHas_sound _ _ _ h

/-- Soundness of the cheap check: it agrees with the obvious membership specification. -/
theorem _root_.LambdaHDL.HModule.hasOutputB_sound (m : HModule) (name : String) (ty : HType)
    (h : m.hasOutputB name ty = true) : ∃ o ∈ m.outputs, o.name = name ∧ o.ty = ty :=
  outListHas_sound _ _ _ h

/-- Discharge a typed-submodule port obligation (`child.hasInputB .. = true` /
    `child.hasOutputB .. = true`) by **kernel** reduction (`decide +kernel`). Scales to wide
    wire-DAG children where `by decide` hits `maxRecDepth`/`maxHeartbeats`. -/
macro "typed_submod_check" : tactic => `(tactic| decide +kernel)

/-- Compile-time-verified submodule output lookup: Lean's kernel statically proves
    (`typed_submod_check`) that `portName` exists on `child` with exact `HType` `ty`! -/
def SubModHandle.outChecked (h : SubModHandle) (child : HModule) (portName : String) (ty : HType)
    (_hMem : child.hasOutputB portName ty = true := by typed_submod_check) :
    HExpr ty :=
  .ref ty s!"{h.instName}_{portName}"

/-- Compile-time-verified submodule input binding: Lean's kernel statically proves
    (`typed_submod_check`) that `portName` is a declared input port on `child` with exact `HType` `ty`! -/
def SubInputWire.bind (child : HModule) (portName : String) {ty : HType} (expr : HExpr ty)
    (_hMem : child.hasInputB portName ty = true := by typed_submod_check) :
    SubInputWire :=
  { portName, ty, expr }

/-- Compile-time-indexed handle to an instantiated child `HModule`, allowing zero-string-typo
    `.out` lookups checked directly against `child.outputs` by Lean's kernel! -/
structure TypedSubMod (child : HModule) where
  instName : String

def TypedSubMod.out {child : HModule} (h : TypedSubMod child) (portName : String) (ty : HType)
    (_hMem : child.hasOutputB portName ty = true := by typed_submod_check) :
    HExpr ty :=
  .ref ty s!"{h.instName}_{portName}"

def TypedSubMod.toHandle {child : HModule} (h : TypedSubMod child) : SubModHandle :=
  { instName := h.instName, outPorts := child.outputs.map fun o => { name := o.name, ty := o.ty } }

/-- Typed `ReadyValid` input stream handle (valid & data are inputs; ready is driven as an output). -/
structure RVIn (ty : HType) where
  prefixName : String
  valid      : HExpr .bit
  data       : HExpr ty

/-- Typed `ReadyValid` output stream handle (ready is an input; valid & data are driven as outputs). -/
structure RVOut (ty : HType) where
  prefixName : String
  ready      : HExpr .bit

/-- Builder state accumulated inside `ModuleM`. -/
structure BuildState where
  domain       : ClockDomain         := ClockDomain.default
  extraDomains : Array ClockDomain   := #[]
  curDomain    : String              := "sys"
  inputs       : Array PortDecl      := #[]
  outputs      : Array OutAssign     := #[]
  wires        : Array WireDecl      := #[]
  regs         : Array RegDecl       := #[]
  mems         : Array MemDecl       := #[]
  submods      : Array SubModInst    := #[]
  blackboxes   : Array BlackBoxInst  := #[]
  rules        : Array HRule         := #[]
  asserts      : Array HAssert       := #[]
  assumes      : Array HAssume       := #[]
  covers       : Array HCover        := #[]

abbrev ModuleM := StateM BuildState

/-- Mini-monad for accumulating atomic register updates inside a `whenRule` block. -/
abbrev RuleM := StateM (Array RegUpdate)

/-- Assign a register inside a `whenRule` block. -/
def assign {ty : HType} (r : RegRef ty) (v : HExpr ty) : RuleM Unit :=
  modify fun acc => acc.push (r.set v)

/-- Assign a dynamic vector register element inside a `whenRule` block. -/
def assignElem {n idxW : Nat} {el : HType} (hn : n > 0)
    (r : VecRegRef n el) (ix : HExpr (.bv idxW)) (v : HExpr el) : RuleM Unit :=
  modify fun acc => acc.push (r.setElem hn ix v)

/-- Assign an entire vector register inside a `whenRule` block. -/
def assignVec {n : Nat} {el : HType} (r : VecRegRef n el) (v : HExpr (.vec n el)) : RuleM Unit :=
  modify fun acc => acc.push (r.setAll v)

scoped infix:40 " <== " => assign

/-- Set the primary clock domain of the module being built. -/
def setDomain (dom : ClockDomain) : ModuleM Unit :=
  modify fun s => { s with domain := dom, curDomain := dom.name }

/-- Register an additional clock domain on a multi-clock CDC module. -/
def addDomain (dom : ClockDomain) : ModuleM Unit :=
  modify fun s => { s with extraDomains := s.extraDomains.push dom }

/-- Execute a `ModuleM` block inside a specific clock domain `dom`, tagging every declared
    input, wire, register, memory, rule, and output with `dom.name` for static CDC checking! -/
def inDomain {α : Type} (dom : ClockDomain) (body : ModuleM α) : ModuleM α := do
  let prev := (← get).curDomain
  modify fun s => { s with curDomain := dom.name }
  let res ← body
  modify fun s => { s with curDomain := prev }
  return res

/-- Declare a typed module input port and return its expression handle. -/
def input (name : String) (ty : HType) : ModuleM (HExpr ty) := do
  let dom := (← get).curDomain
  modify fun s => { s with inputs := s.inputs.push { name, ty, domain := dom } }
  return .ref ty name

/-- Declare a `bit` input port. -/
def inputBit (name : String) : ModuleM (HExpr .bit) := input name .bit

/-- Declare a `bv w` input port. -/
def inputBV (name : String) (w : Nat) : ModuleM (HExpr (.bv w)) := input name (.bv w)

/-- Declare a named combinational wire and return its expression handle. -/
def wire {ty : HType} (name : String) (expr : HExpr ty) : ModuleM (HExpr ty) := do
  let dom := (← get).curDomain
  modify fun s => { s with wires := s.wires.push { name, ty, expr, domain := dom } }
  return .ref ty name

/-- Declare a typed register with initial reset value and return a `RegRef`. -/
def reg {ty : HType} (name : String) (init : ty.denote := ty.zero) : ModuleM (RegRef ty) := do
  let dom := (← get).curDomain
  modify fun s => { s with regs := s.regs.push { name, ty, init, domain := dom } }
  return { name }

/-- Declare an explicit CDC synchronizer capture register (`cdcSync := true`, emits
    `ASYNC_REG` attribute & `.sdc`/`.xdc` false-path constraints). -/
def cdcSyncReg {ty : HType} (name : String) (init : ty.denote := ty.zero) : ModuleM (RegRef ty) := do
  let dom := (← get).curDomain
  modify fun s => { s with regs := s.regs.push { name, ty, init, domain := dom, cdcSync := true } }
  return { name }

/-- Declare a `Vec n el` register array and return a `VecRegRef`. -/
def regVec (name : String) (n : Nat) (el : HType)
    (init : (HType.vec n el).denote := (HType.vec n el).zero) : ModuleM (VecRegRef n el) := do
  let dom := (← get).curDomain
  modify fun s => { s with regs := s.regs.push { name, ty := .vec n el, init, domain := dom } }
  return { name }

/-- Declare an explicit 1-cycle synchronous Block RAM (`MemKind.syncBRAM`) with optional `rEn`.
    Returns the typed registered read-data wire `name ++ "_rdata"`. -/
def memBRAM (name : String) (addrWidth dataWidth : Nat)
    (rAddr : HExpr (.bv addrWidth))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv addrWidth)) (wData : HExpr (.bv dataWidth))
    (rEn : HExpr .bit := .litBit true) : ModuleM (HExpr (.bv dataWidth)) := do
  let dom := (← get).curDomain
  modify fun s => { s with mems := s.mems.push {
    name, kind := .syncBRAM, addrWidth, dataWidth, rAddr, rEn, wEn, wAddr, wData, domain := dom } }
  return .ref (.bv dataWidth) (name ++ "_rdata")

/-- Declare an explicit 2-Read / 1-Write Synchronous Block RAM (`2R1W` / `syncTDP`).
    Returns `(rdata0, rdata1)` handles (`name ++ "_rdata"` and `name ++ "_r1_rdata"`). -/
def memBRAM2R1W (name : String) (addrWidth dataWidth : Nat)
    (rAddr0 rAddr1 : HExpr (.bv addrWidth))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv addrWidth)) (wData : HExpr (.bv dataWidth))
    (rEn0 : HExpr .bit := .litBit true) (rEn1 : HExpr .bit := .litBit true) :
    ModuleM (HExpr (.bv dataWidth) × HExpr (.bv dataWidth)) := do
  let dom := (← get).curDomain
  modify fun s => { s with mems := s.mems.push {
    name, kind := .syncBRAM, addrWidth, dataWidth, rAddr := rAddr0, rEn := rEn0,
    wEn, wAddr, wData,
    extraReads := [{ suffix := "r1", rAddr := rAddr1, rEn := rEn1 }],
    domain := dom } }
  return (.ref (.bv dataWidth) (name ++ "_rdata"), .ref (.bv dataWidth) (name ++ "_r1_rdata"))

/-- Declare a byte-masked synchronous Block RAM with per-byte write strobes (`wStrb`). -/
def memBRAMByteMasked (name : String) (addrWidth dataWidth : Nat)
    (rAddr : HExpr (.bv addrWidth))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv addrWidth)) (wData : HExpr (.bv dataWidth))
    (wStrb : HExpr (.bv (max (dataWidth / 8) 1)))
    (rEn : HExpr .bit := .litBit true) : ModuleM (HExpr (.bv dataWidth)) := do
  let dom := (← get).curDomain
  modify fun s => { s with mems := s.mems.push {
    name, kind := .syncBRAM, addrWidth, dataWidth, rAddr, rEn, wEn, wAddr, wData,
    wStrb := some wStrb, domain := dom } }
  return .ref (.bv dataWidth) (name ++ "_rdata")

/-- Declare a pre-initialized Read-Only Memory (`ROM`) backed by `initData` (sync or comb). -/
def memROM (name : String) (addrWidth dataWidth : Nat)
    (initData : Array Nat) (rAddr : HExpr (.bv addrWidth))
    (sync : Bool := true) (rEn : HExpr .bit := .litBit true) :
    ModuleM (HExpr (.bv dataWidth)) := do
  let dom := (← get).curDomain
  modify fun s => { s with mems := s.mems.push {
    name, kind := if sync then .syncBRAM else .combLUT, addrWidth, dataWidth,
    rAddr, rEn, wEn := .litBit false,
    wAddr := .litBV (BitVec.ofNat addrWidth 0),
    wData := .litBV (BitVec.ofNat dataWidth 0),
    initData, domain := dom } }
  return .ref (.bv dataWidth) (name ++ "_rdata")

/-- Declare an explicit 0-cycle combinational distributed LUTRAM (`MemKind.combLUT`).
    Returns the typed combinational read-data wire `name ++ "_rdata"`. -/
def memLUT (name : String) (addrWidth dataWidth : Nat)
    (rAddr : HExpr (.bv addrWidth))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv addrWidth)) (wData : HExpr (.bv dataWidth)) :
    ModuleM (HExpr (.bv dataWidth)) := do
  let dom := (← get).curDomain
  modify fun s => { s with mems := s.mems.push {
    name, kind := .combLUT, addrWidth, dataWidth, rAddr, rEn := .litBit true, wEn, wAddr, wData, domain := dom } }
  return .ref (.bv dataWidth) (name ++ "_rdata")

/-- Add a Guarded Atomic Rule using the `RuleM` builder (`whenRule "name" guard do r <== ...`). -/
def whenRule (name : String) (guard : HExpr .bit) (body : RuleM Unit) : ModuleM Unit := do
  let (_, upds) := body.run #[]
  let dom := (← get).curDomain
  modify fun s => { s with rules := s.rules.push { name, guard, updates := upds.toList, domain := dom } }

/-- Add an explicit CDC synchronizer rule (`cdcAllowed := true`) in the current clock domain;
    `Check.checkCDC` enforces that every target register of this rule is a `cdcSyncReg`! -/
def cdcSyncRule (name : String) (body : RuleM Unit) : ModuleM Unit := do
  let (_, upds) := body.run #[]
  let dom := (← get).curDomain
  modify fun s => { s with rules := s.rules.push {
    name, guard := .litBit true, updates := upds.toList, domain := dom, cdcAllowed := true } }

/-- Add an unconditional rule (`always`). -/
def alwaysRule (name : String) (body : RuleM Unit) : ModuleM Unit :=
  whenRule name (.litBit true) body

/-- Instantiate a child `HModule` hierarchically and return a typed `SubModHandle`. -/
def submod (instName : String) (child : HModule) (inWires : List SubInputWire) : ModuleM SubModHandle := do
  let outPorts := child.outputs.map fun o => { name := o.name, ty := o.ty : PortDecl }
  modify fun s => { s with submods := s.submods.push {
    instName, moduleName := child.name, inWires, outPorts } }
  return { instName, outPorts }

/-- Declare a typed module output port. -/
def output {ty : HType} (name : String) (expr : HExpr ty) : ModuleM Unit := do
  let dom := (← get).curDomain
  modify fun s => { s with outputs := s.outputs.push { name, ty, expr, domain := dom } }

/-- Declare a typed module input port and return a named `Sig ty` handle (coerces to `HExpr ty`). -/
def inputSig (name : String) (ty : HType) : ModuleM (Sig ty) := do
  let dom := (← get).curDomain
  modify fun s => { s with inputs := s.inputs.push { name, ty, domain := dom } }
  return { name }

/-- Declare a named combinational wire and return a named `Sig ty` handle (coerces to `HExpr ty`). -/
def wireSig {ty : HType} (name : String) (expr : HExpr ty) : ModuleM (Sig ty) := do
  let dom := (← get).curDomain
  modify fun s => { s with wires := s.wires.push { name, ty, expr, domain := dom } }
  return { name }

/-- Instantiate a child `HModule` hierarchically and return a compile-time-checked `TypedSubMod child`. -/
def submodTyped (instName : String) (child : HModule) (inWires : List SubInputWire) :
    ModuleM (TypedSubMod child) := do
  let outPorts := child.outputs.map fun o => { name := o.name, ty := o.ty : PortDecl }
  modify fun s => { s with submods := s.submods.push {
    instName, moduleName := child.name, inWires, outPorts } }
  return { instName }

/-- Declare a formal synchronous hardware assertion (`assert(cond)` when `!reset`). -/
def assertProp (name : String) (cond : HExpr .bit) (msg : String) : ModuleM Unit :=
  modify fun s => { s with asserts := s.asserts.push { name, cond, msg } }

/-- Declare a formal synchronous environmental assumption (`assume(cond)` when `!reset`)
    for assume-guarantee SMT2 BMC, unbounded $k$-induction, and compositional verification. -/
def assumeProp (name : String) (cond : HExpr .bit) (msg : String) : ModuleM Unit :=
  modify fun s => { s with assumes := s.assumes.push { name, cond, msg } }

/-- Declare a formal synchronous reachability cover point (`cover(cond)` when `!reset`).
    Z3 verifies `sat` (confirming key hardware states are reachable!) and dumps witness `.vcd`s! -/
def coverProp (name : String) (cond : HExpr .bit) (msg : String) : ModuleM Unit :=
  modify fun s => { s with covers := s.covers.push { name, cond, msg } }

/-- Instantiate an external vendor hard-macro / BlackBox (`extmodule` in FIRRTL,
    parameterized module instantiation in SystemVerilog). Returns a `SubModHandle`. -/
def blackbox (instName moduleName : String) (inWires : List SubInputWire)
    (outPorts : List PortDecl) (params : List (String × String) := [])
    (hasClock : Bool := true) (clockPorts : List (String × String) := []) : ModuleM SubModHandle := do
  modify fun s => { s with blackboxes := s.blackboxes.push {
    instName, moduleName, params, hasClock, inWires, outPorts, clockPorts } }
  return { instName, outPorts }

/-- Declare a `ReadyValid` input stream (`<pfx>_valid`, `<pfx>_data` inputs).
    Call `rvIn.driveReady readyExpr` to emit `<pfx>_ready` output! -/
def rvInput (pfx : String) (dataTy : HType) : ModuleM (RVIn dataTy) := do
  let v ← input (pfx ++ "_valid") .bit
  let d ← input (pfx ++ "_data") dataTy
  return { prefixName := pfx, valid := v, data := d }

def RVIn.driveReady {ty : HType} (rv : RVIn ty) (readyExpr : HExpr .bit) : ModuleM Unit :=
  output (rv.prefixName ++ "_ready") readyExpr

def RVIn.fire {ty : HType} (rv : RVIn ty) (readyExpr : HExpr .bit) : HExpr .bit :=
  .bAnd rv.valid readyExpr

/-- Declare a `ReadyValid` output stream (`<pfx>_ready` input).
    Call `rvOut.drive validExpr dataExpr` to emit `<pfx>_valid` and `<pfx>_data` outputs! -/
def rvOutput (pfx : String) (dataTy : HType) : ModuleM (RVOut dataTy) := do
  let r ← input (pfx ++ "_ready") .bit
  return { prefixName := pfx, ready := r }

def RVOut.drive {ty : HType} (rv : RVOut ty) (validExpr : HExpr .bit) (dataExpr : HExpr ty) : ModuleM Unit := do
  output (rv.prefixName ++ "_valid") validExpr
  output (rv.prefixName ++ "_data") dataExpr

def RVOut.fire {ty : HType} (rv : RVOut ty) (validExpr : HExpr .bit) : HExpr .bit :=
  .bAnd validExpr rv.ready

/-- Finalize a `ModuleM` program into a pure `HModule`. -/
def buildModule (name : String) (prog : ModuleM Unit) : HModule :=
  let (_, st) := prog.run {}
  { name         := name
    domain       := st.domain
    extraDomains := st.extraDomains.toList
    inputs       := st.inputs.toList
    outputs      := st.outputs.toList
    wires        := st.wires.toList
    regs         := st.regs.toList
    mems         := st.mems.toList
    submods      := st.submods.toList
    blackboxes   := st.blackboxes.toList
    rules        := st.rules.toList
    asserts      := st.asserts.toList
    assumes      := st.assumes.toList
    covers       := st.covers.toList }

end LambdaHDL.Builder
