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

/-- Compile-time-verified submodule output lookup: Lean statically proves at compile time via
    `decide` that `portName` exists on `child` with exact `HType` `ty`! -/
def SubModHandle.outChecked (h : SubModHandle) (child : HModule) (portName : String) (ty : HType)
    (_hMem : (child.outputs.any fun o => o.name == portName && o.ty == ty) = true := by decide) :
    HExpr ty :=
  .ref ty s!"{h.instName}_{portName}"

/-- Compile-time-verified submodule input binding: Lean statically proves at compile time via
    `decide` that `portName` is a declared input port on `child` with exact `HType` `ty`! -/
def SubInputWire.bind (child : HModule) (portName : String) {ty : HType} (expr : HExpr ty)
    (_hMem : (child.inputs.any fun p => p.name == portName && p.ty == ty) = true := by decide) :
    SubInputWire :=
  { portName, ty, expr }

/-- Compile-time-indexed handle to an instantiated child `HModule`, allowing zero-string-typo
    `.out` lookups checked directly against `child.outputs` by Lean's kernel (`decide`)! -/
structure TypedSubMod (child : HModule) where
  instName : String

def TypedSubMod.out {child : HModule} (h : TypedSubMod child) (portName : String) (ty : HType)
    (_hMem : (child.outputs.any fun o => o.name == portName && o.ty == ty) = true := by decide) :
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
  domain  : ClockDomain       := ClockDomain.default
  inputs  : Array PortDecl    := #[]
  outputs : Array OutAssign   := #[]
  wires   : Array WireDecl    := #[]
  regs    : Array RegDecl     := #[]
  mems    : Array MemDecl     := #[]
  submods : Array SubModInst  := #[]
  rules   : Array HRule       := #[]
  asserts : Array HAssert     := #[]
  assumes : Array HAssume     := #[]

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

/-- Set the clock domain of the module being built. -/
def setDomain (dom : ClockDomain) : ModuleM Unit :=
  modify fun s => { s with domain := dom }

/-- Declare a typed module input port and return its expression handle. -/
def input (name : String) (ty : HType) : ModuleM (HExpr ty) := do
  modify fun s => { s with inputs := s.inputs.push { name, ty } }
  return .ref ty name

/-- Declare a `bit` input port. -/
def inputBit (name : String) : ModuleM (HExpr .bit) := input name .bit

/-- Declare a `bv w` input port. -/
def inputBV (name : String) (w : Nat) : ModuleM (HExpr (.bv w)) := input name (.bv w)

/-- Declare a named combinational wire and return its expression handle. -/
def wire {ty : HType} (name : String) (expr : HExpr ty) : ModuleM (HExpr ty) := do
  modify fun s => { s with wires := s.wires.push { name, ty, expr } }
  return .ref ty name

/-- Declare a typed register with initial reset value and return a `RegRef`. -/
def reg {ty : HType} (name : String) (init : ty.denote := ty.zero) : ModuleM (RegRef ty) := do
  modify fun s => { s with regs := s.regs.push { name, ty, init } }
  return { name }

/-- Declare a `Vec n el` register array and return a `VecRegRef`. -/
def regVec (name : String) (n : Nat) (el : HType)
    (init : (HType.vec n el).denote := (HType.vec n el).zero) : ModuleM (VecRegRef n el) := do
  modify fun s => { s with regs := s.regs.push { name, ty := .vec n el, init } }
  return { name }

/-- Declare an explicit 1-cycle synchronous Block RAM (`MemKind.syncBRAM`) with optional `rEn`.
    Returns the typed registered read-data wire `name ++ "_rdata"`. -/
def memBRAM (name : String) (addrWidth dataWidth : Nat)
    (rAddr : HExpr (.bv addrWidth))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv addrWidth)) (wData : HExpr (.bv dataWidth))
    (rEn : HExpr .bit := .litBit true) : ModuleM (HExpr (.bv dataWidth)) := do
  modify fun s => { s with mems := s.mems.push {
    name, kind := .syncBRAM, addrWidth, dataWidth, rAddr, rEn, wEn, wAddr, wData } }
  return .ref (.bv dataWidth) (name ++ "_rdata")

/-- Declare an explicit 0-cycle combinational distributed LUTRAM (`MemKind.combLUT`).
    Returns the typed combinational read-data wire `name ++ "_rdata"`. -/
def memLUT (name : String) (addrWidth dataWidth : Nat)
    (rAddr : HExpr (.bv addrWidth))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv addrWidth)) (wData : HExpr (.bv dataWidth)) :
    ModuleM (HExpr (.bv dataWidth)) := do
  modify fun s => { s with mems := s.mems.push {
    name, kind := .combLUT, addrWidth, dataWidth, rAddr, rEn := .litBit true, wEn, wAddr, wData } }
  return .ref (.bv dataWidth) (name ++ "_rdata")

/-- Add a Guarded Atomic Rule using the `RuleM` builder (`whenRule "name" guard do r <== ...`). -/
def whenRule (name : String) (guard : HExpr .bit) (body : RuleM Unit) : ModuleM Unit := do
  let (_, upds) := body.run #[]
  modify fun s => { s with rules := s.rules.push { name, guard, updates := upds.toList } }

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
def output {ty : HType} (name : String) (expr : HExpr ty) : ModuleM Unit :=
  modify fun s => { s with outputs := s.outputs.push { name, ty, expr } }

/-- Declare a typed module input port and return a named `Sig ty` handle (coerces to `HExpr ty`). -/
def inputSig (name : String) (ty : HType) : ModuleM (Sig ty) := do
  modify fun s => { s with inputs := s.inputs.push { name, ty } }
  return { name }

/-- Declare a named combinational wire and return a named `Sig ty` handle (coerces to `HExpr ty`). -/
def wireSig {ty : HType} (name : String) (expr : HExpr ty) : ModuleM (Sig ty) := do
  modify fun s => { s with wires := s.wires.push { name, ty, expr } }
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
  { name    := name
    domain  := st.domain
    inputs  := st.inputs.toList
    outputs := st.outputs.toList
    wires   := st.wires.toList
    regs    := st.regs.toList
    mems    := st.mems.toList
    submods := st.submods.toList
    rules   := st.rules.toList
    asserts := st.asserts.toList
    assumes := st.assumes.toList }

end LambdaHDL.Builder
