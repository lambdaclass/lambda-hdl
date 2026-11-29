import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder

/-!
# Xilinx UltraScale+ Hard Primitives as Typed BlackBoxes (`LambdaHDL.Protocols.Xilinx`)

Port-accurate `BlackBoxInst` wrappers (FIRRTL `extmodule` + SystemVerilog instance) for:

| Primitive  | Source of port list | Notes |
|------------|---------------------|-------|
| `URAM288`  | UG573 / UG974; cross-checked against yosys `xilinx/cells_xtra.v` by `make xilinx` | 4K x 72 UltraRAM, 2 ports (A then B per cycle), cascade pins tied off |
| `RAMB36E2` | UG573 / UG974; cross-checked against yosys `cells_xtra.v` | 36Kb BRAM, two clock pins |
| `DSP48E2`  | UG579 / UG974; cross-checked against yosys `cells_xtra.v` | 27x18 multiplier + 48-bit ALU |
| HBM IP     | PG276 (AXI HBM Controller), **IP-generated top, not a primitive** | one AXI3 pseudo-channel port per `AXI_xx_*` group (+ APB/ref-clock/status) |

Every primitive is described by a `PrimSpec` (exact input / output / clock pin lists). Instantiation
via `instPrim` **ties every undriven input to its documented inactive value** (all-zeros, or
all-ones for the pins in `tieHigh`), so the instance is always fully connected. Pin bindings made
through `PrimSpec.pin` and output lookups through `PrimHandle.out` are **kernel-checked at
elaboration time** (`typed_submod_check`), exactly like `submodTyped`. `checkPrimInstances`
additionally re-validates a finished module fail-closed (used by `lambda-hdl-gen`).

## Behavioral caveats (blackbox = no Lean semantics)
`stepModule` treats blackbox outputs as unconstrained-zero, and SMT2 backends fail closed on
blackboxes; functional evidence for the URAM wrapper comes from `make xilinx` (iverilog
co-simulation against `sim/xilinx/URAM288_stub.v` and yosys `synth_xilinx -family xcup`).

## Uncertain / version-dependent items (marked `UNCERTAIN` below)
* HBM: the module name is whatever the user named the IP (`hbm_0` by default); `AXI_xx_ARADDR` /
  `AXI_xx_AWADDR` width is 33 bits for two-stack (8 GB) parts and 32 bits for one-stack (4 GB)
  parts; `AXI_xx_WDATA_PARITY` / `AXI_xx_RDATA_PARITY` exist when write-data parity is enabled in
  the IP GUI; optional `AXI_xx_DFI_*` debug pins and `DRAM_x_STAT_*` widths may differ per IP
  version. Regenerate the port list from the IP's `*_stub.v` for production use.
-/

namespace LambdaHDL.Protocols.Xilinx

open LambdaHDL LambdaHDL.Builder

/-- Pin type helper: width 1 is a scalar `bit`, otherwise `bv w` (matches Xilinx stub ABI). -/
def pinTy (w : Nat) : HType := if w == 1 then .bit else .bv w

/-- Exact pin-level description of a vendor primitive / IP top. -/
structure PrimSpec where
  moduleName : String
  /-- Clock pins (emitted as FIRRTL `Clock`; wired to a parent clock domain). -/
  clockPins  : List String
  inputs     : List PortDecl
  outputs    : List PortDecl
  /-- Inputs whose inactive tie-off value is all-ones (e.g. `ADDRENA`, DSP `CE*`). -/
  tieHigh    : List String := []
  /-- Parameters always emitted on the instance (overridable by `instPrim ... params`). -/
  params     : List (String × String) := []

private def ports (l : List (String × Nat)) : List PortDecl :=
  l.map fun (n, w) => { name := n, ty := pinTy w }

/-- Kernel-cheap typed membership check for a primitive input pin. -/
def PrimSpec.hasInputB (s : PrimSpec) (name : String) (ty : HType) : Bool :=
  portListHas s.inputs name ty

/-- Kernel-cheap typed membership check for a primitive output pin. -/
def PrimSpec.hasOutputB (s : PrimSpec) (name : String) (ty : HType) : Bool :=
  portListHas s.outputs name ty

/-- Kernel-checked pin binding (`spec.pin "ADDR_A" addr`): rejected at elaboration time if the
    pin does not exist on the primitive or has a different width. -/
def PrimSpec.pin (spec : PrimSpec) (name : String) {ty : HType} (e : HExpr ty)
    (_h : spec.hasInputB name ty = true := by typed_submod_check) : SubInputWire :=
  { portName := name, ty, expr := e }

/-- Typed handle to an instantiated primitive. -/
structure PrimHandle (spec : PrimSpec) where
  instName : String

/-- Kernel-checked primitive output lookup (`h.out "DOUT_A" (.bv 72)`). -/
def PrimHandle.out {spec : PrimSpec} (h : PrimHandle spec) (name : String) (ty : HType)
    (_h : spec.hasOutputB name ty = true := by typed_submod_check) : HExpr ty :=
  .ref ty s!"{h.instName}_{name}"

/-- Inactive tie-off literal for a pin. -/
def tieOff (high : Bool) : (ty : HType) → HExpr ty
  | .bit      => .litBit high
  | .bv w     => .litBV (if high then BitVec.allOnes w else 0#w)
  | .vec _ el => .vecLit fun _ => tieOff high el

/-- Instantiate a primitive: `pins` override the tie-offs; every other input is tied inactive.
    `clockDomain` names the parent clock domain driving **all** `spec.clockPins`
    (use `clockMap` for per-pin domains, e.g. RAMB36E2 `CLKARDCLK` / `CLKBWRCLK`). -/
def instPrim (instName : String) (spec : PrimSpec) (pins : List SubInputWire)
    (params : List (String × String) := []) (clockDomain : String := "sys")
    (clockMap : List (String × String) := []) : ModuleM (PrimHandle spec) := do
  let driven := pins.map (·.portName)
  let ties := spec.inputs.filterMap fun p =>
    if driven.contains p.name then none
    else some { portName := p.name, ty := p.ty, expr := tieOff (spec.tieHigh.contains p.name) p.ty }
  let userKeys := params.map (·.1)
  let allParams := spec.params.filter (fun kv => !userKeys.contains kv.1) ++ params
  let clocks := spec.clockPins.map fun c => (c, (clockMap.lookup c).getD clockDomain)
  let _ ← blackbox instName spec.moduleName (pins ++ ties) spec.outputs allParams
    (hasClock := false) (clockPorts := clocks)
  return { instName }

/-- Fail-closed structural re-validation of every blackbox in `m` whose `moduleName` matches a
    spec: all pins exist with exact types, no duplicates, every spec input is driven, every clock
    pin is connected, and the output list is exactly the spec's. -/
def checkPrimInstances (specs : List PrimSpec) (m : HModule) : Except String Unit := do
  for bb in m.blackboxes do
    match specs.find? (·.moduleName == bb.moduleName) with
    | none => pure ()
    | some s =>
      let ctx := s!"{m.name}.{bb.instName} ({bb.moduleName})"
      for iw in bb.inWires do
        if !s.hasInputB iw.portName iw.ty then
          throw s!"{ctx}: unknown input pin or width mismatch `{iw.portName}`"
      let names := bb.inWires.map (·.portName)
      if names.eraseDups.length != names.length then throw s!"{ctx}: duplicate input pin binding"
      for p in s.inputs do
        if !names.contains p.name then throw s!"{ctx}: input pin `{p.name}` left undriven"
      let clks := bb.clockPorts.map (·.1)
      if clks.mergeSort (· ≤ ·) != s.clockPins.mergeSort (· ≤ ·) then
        throw s!"{ctx}: clock pins {clks} != spec {s.clockPins}"
      if bb.outPorts != s.outputs then throw s!"{ctx}: output pin list differs from spec"
      if bb.hasClock then throw s!"{ctx}: implicit `clock`/`reset` pins are not primitive pins"

/-- Emit a port-accurate empty Verilog stub (`(* blackbox *)`) for elaboration-only flows
    (used for the HBM IP, for which no vendor simulation library is available here). -/
def PrimSpec.emitStubVerilog (s : PrimSpec) : String :=
  let decl (dir : String) (p : PortDecl) : String :=
    match p.ty with
    | .bv w => s!"  {dir} wire [{w - 1}:0] {p.name}"
    | _     => s!"  {dir} wire {p.name}"
  let ps := s.clockPins.map (fun c => s!"  input  wire {c}") ++
    s.inputs.map (decl "input ") ++ s.outputs.map (decl "output")
  s!"(* blackbox *)\nmodule {s.moduleName} (\n{String.intercalate ",\n" ps}\n);\nendmodule\n"

/-- Machine-readable pin list (`<module> <dir> <pin> <width>` per line) for the yosys
    `cells_xtra.v` cross-check in `scripts/check_xilinx_prims.py`. -/
def PrimSpec.pinListText (s : PrimSpec) : String :=
  let line (dir : String) (n : String) (w : Nat) := s!"{s.moduleName} {dir} {n} {w}"
  String.intercalate "\n" (
    s.clockPins.map (fun c => line "input" c 1) ++
    s.inputs.map (fun p => line "input" p.name p.ty.width) ++
    s.outputs.map (fun p => line "output" p.name p.ty.width)) ++ "\n"

/-! ## URAM288 (UltraRAM, 4096 x 72, UG573 ch. 3) -/

/-- Per-port (`A`/`B`) URAM288 data/control input pins. -/
private def uramPortIns (x : String) : List (String × Nat) :=
  [(s!"ADDR_{x}", 23), (s!"BWE_{x}", 9),
   (s!"CAS_IN_ADDR_{x}", 23), (s!"CAS_IN_BWE_{x}", 9), (s!"CAS_IN_DBITERR_{x}", 1),
   (s!"CAS_IN_DIN_{x}", 72), (s!"CAS_IN_DOUT_{x}", 72), (s!"CAS_IN_EN_{x}", 1),
   (s!"CAS_IN_RDACCESS_{x}", 1), (s!"CAS_IN_RDB_WR_{x}", 1), (s!"CAS_IN_SBITERR_{x}", 1),
   (s!"DIN_{x}", 72), (s!"EN_{x}", 1), (s!"INJECT_DBITERR_{x}", 1), (s!"INJECT_SBITERR_{x}", 1),
   (s!"OREG_CE_{x}", 1), (s!"OREG_ECC_CE_{x}", 1), (s!"RDB_WR_{x}", 1), (s!"RST_{x}", 1)]

private def uramPortOuts (x : String) : List (String × Nat) :=
  [(s!"CAS_OUT_ADDR_{x}", 23), (s!"CAS_OUT_BWE_{x}", 9), (s!"CAS_OUT_DBITERR_{x}", 1),
   (s!"CAS_OUT_DIN_{x}", 72), (s!"CAS_OUT_DOUT_{x}", 72), (s!"CAS_OUT_EN_{x}", 1),
   (s!"CAS_OUT_RDACCESS_{x}", 1), (s!"CAS_OUT_RDB_WR_{x}", 1), (s!"CAS_OUT_SBITERR_{x}", 1),
   (s!"DBITERR_{x}", 1), (s!"DOUT_{x}", 72), (s!"RDACCESS_{x}", 1), (s!"SBITERR_{x}", 1)]

/-- `URAM288` pin list (non-cascaded use: all `CAS_IN_*` tie to 0). Defaults chosen here:
    `BWE_MODE_* = "PARITY_INDEPENDENT"` (`BWE[i]` gates `DIN[8i+7:8i]` for `i < 8`, `BWE[8]`
    gates `DIN[71:64]`), no input/output pipeline registers (1-cycle read latency), no ECC,
    `CASCADE_ORDER_* = "NONE"`, synchronous `RST_*` (resets the `DOUT_*` latch to 0). -/
def uram288Spec : PrimSpec where
  moduleName := "URAM288"
  clockPins  := ["CLK"]
  inputs     := ports (uramPortIns "A" ++ uramPortIns "B" ++ [("SLEEP", 1)])
  outputs    := ports (uramPortOuts "A" ++ uramPortOuts "B")
  params     := [("BWE_MODE_A", "\"PARITY_INDEPENDENT\""), ("BWE_MODE_B", "\"PARITY_INDEPENDENT\""),
                 ("CASCADE_ORDER_A", "\"NONE\""), ("CASCADE_ORDER_B", "\"NONE\""),
                 ("IREG_PRE_A", "\"FALSE\""), ("IREG_PRE_B", "\"FALSE\""),
                 ("OREG_A", "\"FALSE\""), ("OREG_B", "\"FALSE\""),
                 ("EN_ECC_RD_A", "\"FALSE\""), ("EN_ECC_RD_B", "\"FALSE\""),
                 ("EN_ECC_WR_A", "\"FALSE\""), ("EN_ECC_WR_B", "\"FALSE\""),
                 ("RST_MODE_A", "\"SYNC\""), ("RST_MODE_B", "\"SYNC\""),
                 ("USE_EXT_CE_A", "\"FALSE\""), ("USE_EXT_CE_B", "\"FALSE\"")]

/-- **Simple-dual-port URAM288 (4096 x 72) with `memBRAM` read-first semantics.**
    Port A is the *read* port, port B the *write* port. Because URAM288 executes port A before
    port B within a cycle (UG573), a same-address read returns the **old** word — exactly the
    `MemKind.syncBRAM` (`memBRAM`) semantics of LambdaHDL — and `rdata` holds while `rEn = 0`.
    `wBwe` (9 bits) is the byte-write mask in `PARITY_INDEPENDENT` mode (default all-ones).
    Returns the registered read data (`DOUT_A`, 1-cycle latency). -/
def uram288SDP (instName : String) (rEn : HExpr .bit) (rAddr : HExpr (.bv 12))
    (wEn : HExpr .bit) (wAddr : HExpr (.bv 12)) (wData : HExpr (.bv 72))
    (wBwe : HExpr (.bv 9) := .litBV (BitVec.allOnes 9)) (clockDomain : String := "sys") :
    ModuleM (HExpr (.bv 72)) := do
  let s := uram288Spec
  let h ← instPrim instName s [
      s.pin "EN_A" rEn, s.pin "RDB_WR_A" (.litBit false),
      s.pin "ADDR_A" (.bvZext rAddr 23),
      s.pin "EN_B" wEn, s.pin "RDB_WR_B" (.litBit true),
      s.pin "ADDR_B" (.bvZext wAddr 23), s.pin "DIN_B" wData, s.pin "BWE_B" wBwe]
    (clockDomain := clockDomain)
  return h.out "DOUT_A" (.bv 72)

/-! ## RAMB36E2 (36Kb block RAM, UG573 ch. 1) -/

/-- `RAMB36E2` pin list. `ADDRENA`/`ADDRENB` tie high (address latches always enabled). -/
def ramb36e2Spec : PrimSpec where
  moduleName := "RAMB36E2"
  clockPins  := ["CLKARDCLK", "CLKBWRCLK"]
  inputs     := ports [
    ("ADDRARDADDR", 15), ("ADDRBWRADDR", 15), ("ADDRENA", 1), ("ADDRENB", 1),
    ("CASDIMUXA", 1), ("CASDIMUXB", 1), ("CASDINA", 32), ("CASDINB", 32),
    ("CASDINPA", 4), ("CASDINPB", 4), ("CASDOMUXA", 1), ("CASDOMUXB", 1),
    ("CASDOMUXEN_A", 1), ("CASDOMUXEN_B", 1), ("CASINDBITERR", 1), ("CASINSBITERR", 1),
    ("CASOREGIMUXA", 1), ("CASOREGIMUXB", 1), ("CASOREGIMUXEN_A", 1), ("CASOREGIMUXEN_B", 1),
    ("DINADIN", 32), ("DINBDIN", 32), ("DINPADINP", 4), ("DINPBDINP", 4),
    ("ECCPIPECE", 1), ("ENARDEN", 1), ("ENBWREN", 1), ("INJECTDBITERR", 1), ("INJECTSBITERR", 1),
    ("REGCEAREGCE", 1), ("REGCEB", 1), ("RSTRAMARSTRAM", 1), ("RSTRAMB", 1),
    ("RSTREGARSTREG", 1), ("RSTREGB", 1), ("SLEEP", 1), ("WEA", 4), ("WEBWE", 8)]
  outputs    := ports [
    ("CASDOUTA", 32), ("CASDOUTB", 32), ("CASDOUTPA", 4), ("CASDOUTPB", 4),
    ("CASOUTDBITERR", 1), ("CASOUTSBITERR", 1), ("DBITERR", 1),
    ("DOUTADOUT", 32), ("DOUTBDOUT", 32), ("DOUTPADOUTP", 4), ("DOUTPBDOUTP", 4),
    ("ECCPARITY", 8), ("RDADDRECC", 9), ("SBITERR", 1)]
  tieHigh    := ["ADDRENA", "ADDRENB"]
  params     := [("DOA_REG", "0"), ("DOB_REG", "0"),
                 ("READ_WIDTH_A", "36"), ("WRITE_WIDTH_B", "36"),
                 ("WRITE_MODE_A", "\"READ_FIRST\""), ("WRITE_MODE_B", "\"READ_FIRST\"")]

/-! ## DSP48E2 (UG579) -/

/-- `DSP48E2` pin list. All clock-enables tie high; resets, cascades & carries tie low. -/
def dsp48e2Spec : PrimSpec where
  moduleName := "DSP48E2"
  clockPins  := ["CLK"]
  inputs     := ports [
    ("A", 30), ("ACIN", 30), ("ALUMODE", 4), ("B", 18), ("BCIN", 18), ("C", 48),
    ("CARRYCASCIN", 1), ("CARRYIN", 1), ("CARRYINSEL", 3),
    ("CEA1", 1), ("CEA2", 1), ("CEAD", 1), ("CEALUMODE", 1), ("CEB1", 1), ("CEB2", 1),
    ("CEC", 1), ("CECARRYIN", 1), ("CECTRL", 1), ("CED", 1), ("CEINMODE", 1), ("CEM", 1),
    ("CEP", 1), ("D", 27), ("INMODE", 5), ("MULTSIGNIN", 1), ("OPMODE", 9), ("PCIN", 48),
    ("RSTA", 1), ("RSTALLCARRYIN", 1), ("RSTALUMODE", 1), ("RSTB", 1), ("RSTC", 1),
    ("RSTCTRL", 1), ("RSTD", 1), ("RSTINMODE", 1), ("RSTM", 1), ("RSTP", 1)]
  outputs    := ports [
    ("ACOUT", 30), ("BCOUT", 18), ("CARRYCASCOUT", 1), ("CARRYOUT", 4), ("MULTSIGNOUT", 1),
    ("OVERFLOW", 1), ("P", 48), ("PATTERNBDETECT", 1), ("PATTERNDETECT", 1), ("PCOUT", 48),
    ("UNDERFLOW", 1), ("XOROUT", 8)]
  tieHigh    := ["CEA1", "CEA2", "CEAD", "CEALUMODE", "CEB1", "CEB2", "CEC", "CECARRYIN",
                 "CECTRL", "CED", "CEINMODE", "CEM", "CEP"]
  params     := [("AREG", "1"), ("BREG", "1"), ("MREG", "1"), ("PREG", "1"),
                 ("CREG", "0"), ("DREG", "0"), ("ADREG", "0"), ("ACASCREG", "1"), ("BCASCREG", "1"),
                 ("USE_MULT", "\"MULTIPLY\""), ("AMULTSEL", "\"A\""), ("BMULTSEL", "\"B\"")]

/-- Pipelined signed `27 x 18 -> 48` multiply on a DSP48E2 (`AREG=BREG=MREG=PREG=1`:
    3-cycle latency; `OPMODE = 0b000000101` selects `X = Y = M`, `Z = 0`; `ALUMODE = 0`: add).
    `a` is sign-extended into the 30-bit `A` port. -/
def dsp48e2Mul (instName : String) (a : HExpr (.bv 27)) (b : HExpr (.bv 18))
    (clockDomain : String := "sys") : ModuleM (HExpr (.bv 48)) := do
  let s := dsp48e2Spec
  let h ← instPrim instName s [
      s.pin "A" (.bvSext a 30), s.pin "B" b,
      s.pin "OPMODE" (.litBV 0b000000101#9), s.pin "ALUMODE" (.litBV 0#4),
      s.pin "INMODE" (.litBV 0#5), s.pin "CARRYINSEL" (.litBV 0#3)]
    (clockDomain := clockDomain)
  return h.out "P" (.bv 48)

/-! ## HBM (AXI HBM Controller IP, PG276) — IP blackbox, not a primitive -/

/-- Two-digit AXI port index (`AXI_00` .. `AXI_31`). -/
def hbmIdx (i : Nat) : String := if i < 10 then s!"0{i}" else toString i

/-- Input pins of one HBM AXI3 pseudo-channel slave port `AXI_xx_*` (256-bit data, 6-bit IDs,
    4-bit AXI3 `LEN`). `AXI_xx_ACLK` is a clock pin. UNCERTAIN: address width (33 = 2-stack). -/
def hbmAxiIns (i : Nat) (addrW : Nat := 33) : List (String × Nat) :=
  let p := s!"AXI_{hbmIdx i}_"
  [(p ++ "ARESET_N", 1),
   (p ++ "ARADDR", addrW), (p ++ "ARBURST", 2), (p ++ "ARID", 6), (p ++ "ARLEN", 4),
   (p ++ "ARSIZE", 3), (p ++ "ARVALID", 1),
   (p ++ "AWADDR", addrW), (p ++ "AWBURST", 2), (p ++ "AWID", 6), (p ++ "AWLEN", 4),
   (p ++ "AWSIZE", 3), (p ++ "AWVALID", 1),
   (p ++ "RREADY", 1), (p ++ "BREADY", 1),
   (p ++ "WDATA", 256), (p ++ "WLAST", 1), (p ++ "WSTRB", 32), (p ++ "WDATA_PARITY", 32),
   (p ++ "WVALID", 1)]

/-- Output pins of one HBM AXI3 pseudo-channel slave port. -/
def hbmAxiOuts (i : Nat) : List (String × Nat) :=
  let p := s!"AXI_{hbmIdx i}_"
  [(p ++ "ARREADY", 1), (p ++ "AWREADY", 1),
   (p ++ "RDATA_PARITY", 32), (p ++ "RDATA", 256), (p ++ "RID", 6), (p ++ "RLAST", 1),
   (p ++ "RRESP", 2), (p ++ "RVALID", 1), (p ++ "WREADY", 1),
   (p ++ "BID", 6), (p ++ "BRESP", 2), (p ++ "BVALID", 1)]

/-- HBM IP top for the enabled AXI ports `axiPorts` and `stacks` (1 or 2) HBM stacks:
    per stack `HBM_REF_CLK_s` + `APB_s_PCLK` (clock pins), the APB configuration port,
    `apb_complete_s`, and `DRAM_s_STAT_CATTRIP` / `DRAM_s_STAT_TEMP[6:0]` status outputs.
    UNCERTAIN: `ipName` is user-chosen; optional DFI debug pins are omitted. -/
def hbmSpec (ipName : String := "hbm_0") (axiPorts : List Nat := [0]) (stacks : Nat := 2)
    (addrW : Nat := 33) : PrimSpec :=
  let ss := List.range (max 1 (min stacks 2))
  { moduleName := ipName
    clockPins  := ss.flatMap (fun s => [s!"HBM_REF_CLK_{s}", s!"APB_{s}_PCLK"]) ++
                  axiPorts.map (fun i => s!"AXI_{hbmIdx i}_ACLK")
    inputs     := ports (ss.flatMap (fun s =>
                    [(s!"APB_{s}_PRESET_N", 1), (s!"APB_{s}_PWDATA", 32), (s!"APB_{s}_PADDR", 22),
                     (s!"APB_{s}_PENABLE", 1), (s!"APB_{s}_PSEL", 1), (s!"APB_{s}_PWRITE", 1)]) ++
                  axiPorts.flatMap (hbmAxiIns · addrW))
    outputs    := ports (ss.flatMap (fun s =>
                    [(s!"APB_{s}_PRDATA", 32), (s!"APB_{s}_PREADY", 1), (s!"APB_{s}_PSLVERR", 1),
                     (s!"apb_complete_{s}", 1), (s!"DRAM_{s}_STAT_CATTRIP", 1),
                     (s!"DRAM_{s}_STAT_TEMP", 7)]) ++
                  axiPorts.flatMap hbmAxiOuts)
    -- Inactive APB/AXI resets are active-low: tie `*_RESET_N` / `*_PRESET_N` high.
    tieHigh    := ss.map (fun s => s!"APB_{s}_PRESET_N") ++
                  axiPorts.map (fun i => s!"AXI_{hbmIdx i}_ARESET_N") }

/-- Typed AXI3 master-side drive bundle for one HBM pseudo-channel (256-bit, ID 6, LEN 4). -/
structure HBMAxi3Master (addrW : Nat := 33) where
  aresetN : HExpr .bit
  arAddr  : HExpr (.bv addrW)
  arId    : HExpr (.bv 6)    := .litBV 0
  arLen   : HExpr (.bv 4)    := .litBV 0
  arSize  : HExpr (.bv 3)    := .litBV 5#3   -- 32 bytes / beat
  arBurst : HExpr (.bv 2)    := .litBV 1#2   -- INCR
  arValid : HExpr .bit
  awAddr  : HExpr (.bv addrW)
  awId    : HExpr (.bv 6)    := .litBV 0
  awLen   : HExpr (.bv 4)    := .litBV 0
  awSize  : HExpr (.bv 3)    := .litBV 5#3
  awBurst : HExpr (.bv 2)    := .litBV 1#2
  awValid : HExpr .bit
  wData   : HExpr (.bv 256)
  wStrb   : HExpr (.bv 32)   := .litBV (BitVec.allOnes 32)
  wLast   : HExpr .bit       := .litBit true
  wValid  : HExpr .bit
  rReady  : HExpr .bit
  bReady  : HExpr .bit

/-- Pin bindings for AXI port `i` driven by master bundle `m`. -/
def HBMAxi3Master.pins {addrW : Nat} (i : Nat) (m : HBMAxi3Master addrW) : List SubInputWire :=
  let p := s!"AXI_{hbmIdx i}_"
  let b {ty : HType} (n : String) (e : HExpr ty) : SubInputWire := { portName := p ++ n, ty, expr := e }
  [b "ARESET_N" m.aresetN, b "ARADDR" m.arAddr, b "ARID" m.arId, b "ARLEN" m.arLen,
   b "ARSIZE" m.arSize, b "ARBURST" m.arBurst, b "ARVALID" m.arValid,
   b "AWADDR" m.awAddr, b "AWID" m.awId, b "AWLEN" m.awLen, b "AWSIZE" m.awSize,
   b "AWBURST" m.awBurst, b "AWVALID" m.awValid,
   b "WDATA" m.wData, b "WSTRB" m.wStrb, b "WLAST" m.wLast, b "WVALID" m.wValid,
   b "RREADY" m.rReady, b "BREADY" m.bReady]

/-- All fully-specified Xilinx primitive specs (cross-checked against yosys `cells_xtra.v`). -/
def unisimSpecs : List PrimSpec := [uram288Spec, ramb36e2Spec, dsp48e2Spec]

end LambdaHDL.Protocols.Xilinx
