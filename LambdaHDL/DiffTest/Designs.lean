import LambdaHDL

/-!
# Differential-test corpus of shipped designs (`LambdaHDL.DiffTest.Designs`)

Every design that `lambda-hdl-gen` (`LambdaHDL/Main.lean`) emits that all four
backends can simulate (everything except the `PLLClockWrap` BlackBox demo).
`Main.lean` builds a few designs from `private`/`let`-local definitions; those are
rebuilt here from the same library constructors so `Main.lean` stays untouched.
-/

namespace LambdaHDL.DiffTest.Designs

open LambdaHDL LambdaHDL.Examples LambdaHDL.StdLib LambdaHDL.Builder

/-- Same as `combMACChainMod` in `Main.lean`. -/
def combMACChainMod : HModule :=
  buildModule "CombMACChain" do
    let a ← inputBV "a" 32
    let b ← inputBV "b" 32
    let c ← inputBV "c" 32
    let p1 ← wire "p1" (a * b)
    let s1 ← wire "s1" (p1 + c)
    let p2 ← wire "p2" (s1 * c)
    let s2 ← wire "s2" (p2 + a)
    output "out" s2

def skidMod : HModule := skidBuffer "SkidBuffer32" (.bv 32)

/-- Same as the local `dualSkidTop` in `Main.lean` (untyped `submod` instead of `submodTyped`). -/
def dualSkidTop : HModule :=
  buildModule "DualSkidTop" do
    let v0 ← inputBit "in0_valid"
    let d0 ← inputBV  "in0_data" 32
    let r0 ← inputBit "out0_ready"
    let v1 ← inputBit "in1_valid"
    let d1 ← inputBV  "in1_data" 32
    let r1 ← inputBit "out1_ready"
    let u0 ← submod "u_s0" skidMod [
      { portName := "in_valid", ty := .bit, expr := v0 },
      { portName := "in_data", ty := .bv 32, expr := d0 },
      { portName := "out_ready", ty := .bit, expr := r0 }]
    let u1 ← submod "u_s1" skidMod [
      { portName := "in_valid", ty := .bit, expr := v1 },
      { portName := "in_data", ty := .bv 32, expr := d1 },
      { portName := "out_ready", ty := .bit, expr := r1 }]
    let ov0 := u0.out "out_valid" .bit
    let ov1 := u1.out "out_valid" .bit
    let ir0 := u0.out "in_ready" .bit
    let ir1 := u1.out "in_ready" .bit
    let anyV ← wire "any_valid" (ov0 ||| ov1)
    assertProp "dual_skid_liveness"
      ((.bOr ir0 ov0) &&& (.bOr ir1 ov1))
      "DualSkidTop: stalled channel must hold valid output"
    output "any_valid_out" anyV
    output "out0_valid" ov0
    output "out1_valid" ov1
    output "in0_ready" ir0
    output "in1_ready" ir1

/-- Same as the local `contractGate` in `Main.lean`. -/
def contractGate : HModule :=
  buildModule "ContractGate" do
    let reqV ← inputBit "req_valid"
    let reqA ← inputBV  "req_addr" 8
    let lastA ← reg (ty := .bv 8) "last_addr_r" 0#8
    let lastV ← reg (ty := .bit) "last_valid_r" false
    assumeProp "req_addr_bounded"
      ((~~~reqV) ||| (.bvUlt reqA (.litBV 16#8)))
      "Environment must issue req_addr < 16"
    whenRule "rule_latch" reqV do
      assign lastA reqA
      assign lastV (.litBit true)
    assertProp "last_addr_bounded"
      ((~~~lastV.val) ||| (.bvUlt lastA.val (.litBV 16#8)))
      "Latched address must remain < 16"
    output "out_valid" lastV.val
    output "out_addr" lastA.val

/-- Same as the local `contractWrap` in `Main.lean`. -/
def contractWrap : HModule :=
  buildModule "ContractWrap" do
    let en ← inputBit "en"
    let rawIdx ← inputBV "raw_idx" 8
    let safeIdx ← wire "safe_idx" (rawIdx &&& .litBV 15#8)
    let uG ← submod "u_gate" contractGate [
      { portName := "req_valid", ty := .bit, expr := en },
      { portName := "req_addr", ty := .bv 8, expr := safeIdx }]
    output "out_valid" (uG.out "out_valid" .bit)
    output "out_addr"  (uG.out "out_addr" (.bv 8))

/-- All shipped, fully simulatable designs (mirrors the emit lists in `Main.lean`). -/
def shipped : List HDesign :=
  let single (m : HModule) : HDesign := { top := m.name, modules := [m] }
  [ pipelinedMAC4Design,
    guardedFIFO4Design,
    syncBRAM256Design,
    dualCoreTopDesign,
    single (skidBuffer "SkidBuffer32" (.bv 32)),
    single (rrArbiter4 "RRArbiter4"),
    single (cdcSync2FF "CDCSync2FF" 8),
    sync2R1W256Design,
    byteMaskBRAM256Design,
    lookupROM64Design,
    single (LambdaHDL.AutoPipeline.autoPipelineElastic 10 combMACChainMod).1,
    LambdaHDL.Protocols.Peripherals.uartTxDesign,
    LambdaHDL.Protocols.Peripherals.spiMasterDesign,
    LambdaHDL.Protocols.Cache.directMappedCache16Design,
    LambdaHDL.Protocols.AXI4.splitToAXI4BridgeDesign,
    LambdaHDL.Protocols.AXI4Lite.gpuAXI4LiteCSRDesign,
    LambdaHDL.Protocols.AXI4Mux4.axi4Mux4Design,
    LambdaHDL.Protocols.AXI4Burst.axi4BurstDMADesign,
    LambdaHDL.Protocols.AXIS.axisSkid32Design,
    LambdaHDL.Protocols.AXIS.axisWidthUp32to64Design,
    LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2Design,
    LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4Design,
    LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClkDesign,
    single (LambdaHDL.AutoPipeline.autoPipelineModule 10 combMACChainMod).1,
    single (LambdaHDL.Examples.guardedFIFO "GuardedFIFO8" 3 32),
    single (LambdaHDL.Examples.guardedFIFO "GuardedFIFO16" 4 32),
    single (skidBuffer "SkidBuffer64" (.bv 64)),
    LambdaHDL.Examples.ULX3STop.ulx3sDemoSoCDesign,
    { top := "DualSkidTop", modules := [skidMod, dualSkidTop] },
    single contractGate,
    { top := "ContractWrap", modules := [contractGate, contractWrap] },
    single LambdaHDL.Examples.StreamingExamples.manchesterTx8,
    single LambdaHDL.Examples.StreamingExamples.mixChecker ]

end LambdaHDL.DiffTest.Designs
