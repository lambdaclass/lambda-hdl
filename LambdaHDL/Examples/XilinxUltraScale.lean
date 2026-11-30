import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.Protocols.Xilinx
import LambdaHDL.Protocols.AsyncFIFO
import LambdaHDL.Backend.XDC

/-!
# Xilinx UltraScale+ Example Designs (`LambdaHDL.Examples.XilinxUltraScale`)

* `URAMScratchpad` — 4096 x 72 simple-dual-port scratchpad on a single **`URAM288` blackbox**
  (`Xilinx.uram288SDP`), plus `URAMInferred`, the identical interface written with the portable
  `memBRAM` (used as the co-simulation reference and for `synth_xilinx -uram` inference).
* `XilinxPrimsDemo` — one `DSP48E2` (pipelined 27x18 multiply) and one `RAMB36E2` (SDP x36).
* `HBMPortDemo` — one HBM AXI3 pseudo-channel (`AXI_00`) of an HBM IP blackbox (`hbm_0`) with
  three clock domains (AXI / HBM reference / APB).
* XDC timing constraints (`Backend.XDC.emitXDCTiming`) for these plus the dual-clock
  `AsyncFIFO4DualClk` (per-domain periods, IR-derived CDC `set_max_delay -datapath_only`).
-/

namespace LambdaHDL.Examples.XilinxUltraScale

open LambdaHDL LambdaHDL.Builder LambdaHDL.Protocols.Xilinx

/-- URAM288-backed 4096 x 72 scratchpad (read-first, 1-cycle read latency). -/
def uramScratchpad : HModule := buildModule "URAMScratchpad" do
  let rdEn   ← inputBit "rd_en"
  let rdAddr ← inputBV "rd_addr" 12
  let wrEn   ← inputBit "wr_en"
  let wrAddr ← inputBV "wr_addr" 12
  let wrData ← inputBV "wr_data" 72
  let rd ← uram288SDP "u_uram" rdEn rdAddr wrEn wrAddr wrData
  output "rd_data" rd

/-- Same interface with the portable inferred `memBRAM` (reference model). -/
def uramInferred : HModule := buildModule "URAMInferred" do
  let rdEn   ← inputBit "rd_en"
  let rdAddr ← inputBV "rd_addr" 12
  let wrEn   ← inputBit "wr_en"
  let wrAddr ← inputBV "wr_addr" 12
  let wrData ← inputBV "wr_data" 72
  let rd ← memBRAM "mem" 12 72 rdAddr wrEn wrAddr wrData rdEn
  output "rd_data" rd

/-- One DSP48E2 multiplier and one RAMB36E2 (36-bit simple dual port, read-first). -/
def xilinxPrimsDemo : HModule := buildModule "XilinxPrimsDemo" do
  let a ← inputBV "mul_a" 27
  let b ← inputBV "mul_b" 18
  let p ← dsp48e2Mul "u_dsp" a b
  output "mul_p" p
  let rAddr ← inputBV "bram_raddr" 10
  let wAddr ← inputBV "bram_waddr" 10
  let wEn   ← inputBit "bram_we"
  let wData ← inputBV "bram_wdata" 32
  let s := ramb36e2Spec
  -- x36 mode: address bits [14:5] select the word (UG573 Table 1-12)
  let h ← instPrim "u_bram" s [
      s.pin "ADDRARDADDR" (.bvCat rAddr (.litBV 0#5)), s.pin "ENARDEN" (.litBit true),
      s.pin "ADDRBWRADDR" (.bvCat wAddr (.litBV 0#5)), s.pin "ENBWREN" wEn,
      s.pin "WEBWE" (.litBV 0xFF#8),
      s.pin "DINADIN" wData, s.pin "DINBDIN" (.litBV 0#32)]
  output "bram_rdata" (h.out "DOUTADOUT" (.bv 32))

/-- HBM AXI3 pseudo-channel `AXI_00` driven straight from top-level ports. -/
def hbmPortDemo : HModule :=
  let axiDom := ClockDomain.mkNamed "axi" "axi_clk" "axi_rst"
  let refDom := ClockDomain.mkNamed "hbmref" "hbm_ref_clk" "hbm_ref_rst"
  let apbDom := ClockDomain.mkNamed "apb" "apb_clk" "apb_rst"
  buildModule "HBMPortDemo" do
    setDomain axiDom
    addDomain refDom
    addDomain apbDom
    let arValid ← inputBit "ar_valid"
    let arAddr  ← inputBV "ar_addr" 33
    let awValid ← inputBit "aw_valid"
    let awAddr  ← inputBV "aw_addr" 33
    let wValid  ← inputBit "w_valid"
    let wData   ← inputBV "w_data" 256
    let rReady  ← inputBit "r_ready"
    let bReady  ← inputBit "b_ready"
    let s := hbmSpec "hbm_0" [0] 1
    let m : HBMAxi3Master := {
      aresetN := .litBit true, arAddr, arValid, awAddr, awValid, wData, wValid, rReady, bReady }
    let h ← instPrim "u_hbm" s (m.pins 0)
      (clockDomain := "axi")
      (clockMap := [("HBM_REF_CLK_0", "hbmref"), ("APB_0_PCLK", "apb")])
    output "ar_ready" (h.out "AXI_00_ARREADY" .bit)
    output "aw_ready" (h.out "AXI_00_AWREADY" .bit)
    output "w_ready"  (h.out "AXI_00_WREADY" .bit)
    output "r_valid"  (h.out "AXI_00_RVALID" .bit)
    output "r_data"   (h.out "AXI_00_RDATA" (.bv 256))
    output "b_valid"  (h.out "AXI_00_BVALID" .bit)
    output "hbm_cattrip" (h.out "DRAM_0_STAT_CATTRIP" .bit)

/-- HBM spec used by `hbmPortDemo` (single stack, AXI_00 only). -/
def hbmDemoSpec : PrimSpec := hbmSpec "hbm_0" [0] 1

/-! Kernel-checked negative regressions: wrong pins / widths are rejected. -/
example : uram288Spec.hasInputB "DIN_A" (.bv 64) = false := by decide +kernel
example : uram288Spec.hasInputB "ADDR_C" (.bv 23) = false := by decide +kernel
example : uram288Spec.hasOutputB "DOUT_A" (.bv 72) = true := by decide +kernel
example : dsp48e2Spec.hasInputB "A" (.bv 27) = false := by decide +kernel
example : hbmDemoSpec.hasOutputB "AXI_00_RDATA" (.bv 256) = true := by decide +kernel

/-- XDC timing configs.
    - `fastCfg`: DSP48E2 / RAMB36E2 at 500 MHz (2.000 ns) with 0.2/0.6 ns board I/O delays.
    - `uramCfg`: un-pipelined URAM288 (`OREG_A = "FALSE"`, 1-cycle read latency matching
      `URAMInferred`) at 400 MHz (2.500 ns); on UltraScale+ -2E, `T_URCKO_DO` (~1.41 ns) plus
      0.6 ns output delay slightly exceeds 2.000 ns (WNS -0.010 ns in Vivado 2025.2). -/
def fastCfg : Backend.XDC.TimingConfig :=
  { defaultPeriodPs := 2000, inputDelayPs := some (200, 600), outputDelayPs := some (200, 600) }

def uramCfg : Backend.XDC.TimingConfig :=
  { defaultPeriodPs := 2500, inputDelayPs := some (200, 600), outputDelayPs := some (200, 600) }

/-- HBM demo: AXI 450 MHz, HBM reference 100 MHz, APB 100 MHz. -/
def hbmCfg : Backend.XDC.TimingConfig :=
  { periodsPs := [("axi", 2222), ("hbmref", 10000), ("apb", 10000)],
    inputDelayPs := some (100, 500), outputDelayPs := some (100, 500) }

/-- AsyncFIFO: write 250 MHz, read 300 MHz, with 0.2/1.0 ns I/O delays
    (0.0 ns min input delay violates OOC partition-pin hold by 80 ps on VU47P). -/
def fifoCfg (style : Backend.XDC.CDCStyle) : Backend.XDC.TimingConfig :=
  { periodsPs := [("wr", 4000), ("rd", 3333)], cdcStyle := style,
    inputDelayPs := some (200, 1000), outputDelayPs := some (200, 1000) }

/-- All Xilinx example designs (top name, design). -/
def designs : List HDesign :=
  [{ top := "URAMScratchpad", modules := [uramScratchpad] },
   { top := "URAMInferred", modules := [uramInferred] },
   { top := "XilinxPrimsDemo", modules := [xilinxPrimsDemo] },
   { top := "HBMPortDemo", modules := [hbmPortDemo] }]

/-- `(fileStem, xdcText)` for every emitted constraint file. -/
def xdcFiles : List (String × String) :=
  [("URAMScratchpad", Backend.XDC.emitXDCTiming uramScratchpad uramCfg),
   ("XilinxPrimsDemo", Backend.XDC.emitXDCTiming xilinxPrimsDemo fastCfg),
   ("HBMPortDemo", Backend.XDC.emitXDCTiming hbmPortDemo hbmCfg),
   ("AsyncFIFO4DualClk_timing",
     Backend.XDC.emitXDCTiming (LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClk) (fifoCfg .maxDelay)),
   ("AsyncFIFO4DualClk_groups",
     Backend.XDC.emitXDCTiming (LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClk) (fifoCfg .asyncGroups))]

end LambdaHDL.Examples.XilinxUltraScale
