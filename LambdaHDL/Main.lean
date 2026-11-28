import LambdaHDL
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.CppSim
import LambdaHDL.Sim.VCD
import LambdaHDL.Core.Check
import LambdaHDL.StdLib
import LambdaHDL.Examples.Showcase

/-!
# LambdaHDL v0.2 Hardware Generator & Reference Oracle (`lambda-hdl-gen`)

Emits AND statically validates (`LambdaHDL.Check.checkDesign`):
1. FIRRTL 4.0 circuits (`gen/<Design>.fir`) for CIRCT `firtool`
2. Direct hierarchical SystemVerilog (`gen/<Design>.sv`)
3. Standalone Native C++17 cycle-accurate simulators (`gen/Sim_<Design>.hpp`)
4. Pure Lean VCD waveforms (`gen/<Design>.vcd`) via `LambdaHDL.Sim.VCD`
5. Exact Lean-evaluated golden C++ test vectors (`gen/golden_vectors.h`)
-/

open LambdaHDL LambdaHDL.Examples LambdaHDL.StdLib

private def mkVec4 (v0 v1 v2 v3 : Nat) : Fin 4 → BitVec 32 := fun i =>
  match i.val with
  | 0 => BitVec.ofNat 32 v0
  | 1 => BitVec.ofNat 32 v1
  | 2 => BitVec.ofNat 32 v2
  | _ => BitVec.ofNat 32 v3

private def skidBuffer32Design : HDesign :=
  { top := "SkidBuffer32", modules := [skidBuffer "SkidBuffer32" (.bv 32)] }

private def rrArbiter4Design : HDesign :=
  { top := "RRArbiter4", modules := [rrArbiter4 "RRArbiter4"] }

private def cdcSync2FFDesign : HDesign :=
  { top := "CDCSync2FF", modules := [cdcSync2FF "CDCSync2FF" 8] }

private def combMACChainMod : HModule :=
  LambdaHDL.Builder.buildModule "CombMACChain" do
    let a ← LambdaHDL.Builder.inputBV "a" 32
    let b ← LambdaHDL.Builder.inputBV "b" 32
    let c ← LambdaHDL.Builder.inputBV "c" 32
    let p1 ← LambdaHDL.Builder.wire "p1" (a * b)
    let s1 ← LambdaHDL.Builder.wire "s1" (p1 + c)
    let p2 ← LambdaHDL.Builder.wire "p2" (s1 * c)
    let s2 ← LambdaHDL.Builder.wire "s2" (p2 + a)
    LambdaHDL.Builder.output "out" s2

private def elasticPipeDesign : HDesign :=
  let (m, _) := LambdaHDL.AutoPipeline.autoPipelineElastic 10 combMACChainMod
  { top := m.name, modules := [m] }

/-- Generate golden reference C++ header + VCD inputs. -/
private def buildGoldenAndVCD : String × List HEnv :=
  -- 1. PipelinedMAC4 test sequence
  let macInputsRaw : List (UInt32 × UInt32 × UInt32) := [
    (3, 4, 5),
    (10, 20, 30),
    (0xFFFFFFFE, 1, 0),
    (100, 50, 0xFFFFFCE0),
    (7, 8, 9),
    (0, 0, 0xFFFFFFFF),
    (123, 456, 789),
    (0, 0, 0),
    (0, 0, 0),
    (0, 0, 0)
  ]
  let macEnvs := macInputsRaw.map fun (a, b, c) =>
    HEnv.empty
      |>.setBV (w := 32) "a" (BitVec.ofNat 32 a.toNat)
      |>.setBV (w := 32) "b" (BitVec.ofNat 32 b.toNat)
      |>.setBV (w := 32) "c" (BitVec.ofNat 32 c.toNat)
  let macOuts := runDesign pipelinedMAC4Design macEnvs
  let macLines := (macInputsRaw.zip macOuts).map fun ((a, b, c), o) =>
    let outVal := (o.lookup (.bv 32) "out").toNat
    s!"  \{{a.toNat}u, {b.toNat}u, {c.toNat}u, {outVal}u},"

  -- 2. GuardedFIFO4 test sequence
  let fifoInputsRaw : List (Bool × UInt32 × Bool) := [
    (true,  0x11111111, false),
    (true,  0x22222222, false),
    (true,  0x33333333, false),
    (true,  0x44444444, false),
    (true,  0xDEADBEEF, false),
    (true,  0x55555555, true),
    (true,  0x55555555, true),
    (false, 0,          true),
    (false, 0,          true),
    (false, 0,          true),
    (false, 0,          true),
    (true,  0xCAFEBABE, false),
    (false, 0,          true)
  ]
  let fifoEnvs := fifoInputsRaw.map fun (ev, ed, dr) =>
    HEnv.empty
      |>.setBit "enq_valid" ev
      |>.setBV (w := 32) "enq_data" (BitVec.ofNat 32 ed.toNat)
      |>.setBit "deq_ready" dr
  let fifoOuts := runDesign guardedFIFO4Design fifoEnvs
  let fifoLines := (fifoInputsRaw.zip fifoOuts).map fun ((ev, ed, dr), o) =>
    let er  := if o.lookup .bit "enq_ready" then 1 else 0
    let dv  := if o.lookup .bit "deq_valid" then 1 else 0
    let dd  := (o.lookup (.bv 32) "deq_data").toNat
    let occ := (o.lookup (.bv 3) "occ").toNat
    s!"  \{{if ev then 1 else 0}, {ed.toNat}u, {if dr then 1 else 0}, {er}, {dv}, {dd}u, {occ}u},"

  -- 3. SyncBRAM256 test sequence
  let bramInputsRaw : List (UInt32 × Bool × UInt32 × UInt32) := [
    (0,   true,  10,  0x10101010),
    (0,   true,  42,  0x42424242),
    (0,   true,  255, 0xFF00AA55),
    (10,  false, 0,   0),
    (42,  false, 0,   0),
    (255, true,  10,  0x99887766),
    (10,  false, 0,   0),
    (0,   false, 0,   0)
  ]
  let bramEnvs := bramInputsRaw.map fun (ra, we, wa, wd) =>
    HEnv.empty
      |>.setBV (w := 8) "r_addr" (BitVec.ofNat 8 ra.toNat)
      |>.setBit "w_en" we
      |>.setBV (w := 8) "w_addr" (BitVec.ofNat 8 wa.toNat)
      |>.setBV (w := 32) "w_data" (BitVec.ofNat 32 wd.toNat)
  let bramOuts := runDesign syncBRAM256Design bramEnvs
  let bramLines := (bramInputsRaw.zip bramOuts).map fun ((ra, we, wa, wd), o) =>
    let rd := (o.lookup (.bv 32) "r_data").toNat
    s!"  \{{ra.toNat}u, {if we then 1 else 0}, {wa.toNat}u, {wd.toNat}u, {rd}u},"

  -- 4. DualCoreTop test sequence
  let dualInputsRaw : List ((List Nat) × (List Nat) × (List Nat) × (List Nat) × Bool × Bool) := [
    ([1, 2, 3, 4],     [5, 6, 7, 8],   [2, 2, 2, 2],   [10, 20, 30, 40], true,  false),
    ([10, 0, 5, 1],    [3, 9, 2, 7],   [1, 1, 1, 1],   [100, 200, 300, 400], true, false),
    ([4, 4, 4, 4],     [1, 2, 3, 4],   [3, 5, 7, 9],   [2, 2, 2, 2],     false, false),
    ([9, 8, 7, 6],     [1, 1, 1, 1],   [5, 5, 5, 5],   [4, 4, 4, 4],     true,  true),
    ([7, 3, 2, 1],     [2, 4, 6, 8],   [10, 10, 10, 10], [1, 2, 3, 4],   true,  false),
    ([0, 0, 0, 0],     [0, 0, 0, 0],   [0, 0, 0, 0],   [0, 0, 0, 0],     false, false)
  ]
  let toV4 (xs : List Nat) : Fin 4 → BitVec 32 :=
    mkVec4 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0)
  let dualEnvs := dualInputsRaw.map fun (a0, w0, a1, w1, en, clr) =>
    HEnv.empty
      |>.setVec (n := 4) (el := .bv 32) "a0" (toV4 a0)
      |>.setVec (n := 4) (el := .bv 32) "w0" (toV4 w0)
      |>.setVec (n := 4) (el := .bv 32) "a1" (toV4 a1)
      |>.setVec (n := 4) (el := .bv 32) "w1" (toV4 w1)
      |>.setBit "acc_en" en
      |>.setBit "acc_clr" clr
  let dualOuts := runDesign dualCoreTopDesign dualEnvs
  let dualLines := (dualInputsRaw.zip dualOuts).map fun ((a0, w0, a1, w1, en, clr), o) =>
    let c0 := (o.lookup (.bv 32) "core0_acc").toNat
    let c1 := (o.lookup (.bv 32) "core1_acc").toNat
    let ta := (o.lookup (.bv 32) "total_acc").toNat
    let td := (o.lookup (.bv 32) "total_dot").toNat
    let fmt4 (xs : List Nat) := s!"\{{xs.getD 0 0}u, {xs.getD 1 0}u, {xs.getD 2 0}u, {xs.getD 3 0}u}"
    s!"  \{{fmt4 a0}, {fmt4 w0}, {fmt4 a1}, {fmt4 w1}, {if en then 1 else 0}, {if clr then 1 else 0}, {c0}u, {c1}u, {ta}u, {td}u},"

  -- 5. SkidBuffer32 test sequence (backpressure + zero-bubble streaming)
  let skidInputsRaw : List (Bool × UInt32 × Bool) := [
    (true,  0xAAAA0001, true),  -- accept 1 into out
    (true,  0xAAAA0002, false), -- stall out! capture 2 into skid
    (true,  0xAAAA0003, false), -- in_ready=0, hold
    (true,  0xAAAA0003, true),  -- drain 1, refill out from skid (2), in_ready=0
    (true,  0xAAAA0003, true),  -- drain 2, pass 3 straight into out
    (false, 0,          true),  -- drain 3 -> empty
    (false, 0,          true)   -- idle
  ]
  let skidEnvs := skidInputsRaw.map fun (iv, id, ordy) =>
    HEnv.empty
      |>.setBit "in_valid" iv
      |>.setBV (w := 32) "in_data" (BitVec.ofNat 32 id.toNat)
      |>.setBit "out_ready" ordy
  let skidOuts := runDesign skidBuffer32Design skidEnvs
  let skidLines := (skidInputsRaw.zip skidOuts).map fun ((iv, id, ordy), o) =>
    let ir := if o.lookup .bit "in_ready" then 1 else 0
    let ov := if o.lookup .bit "out_valid" then 1 else 0
    let od := (o.lookup (.bv 32) "out_data").toNat
    s!"  \{{if iv then 1 else 0}, {id.toNat}u, {if ordy then 1 else 0}, {ir}, {ov}, {od}u},"

  -- 6. RRArbiter4 test sequence (fair round-robin rotation under full contention)
  let arbInputsRaw : List (UInt32 × Bool) := [
    (0b1111, true), -- grant 0, rr->1
    (0b1111, true), -- grant 1, rr->2
    (0b1111, true), -- grant 2, rr->3
    (0b1111, true), -- grant 3, rr->0
    (0b1010, true), -- grant 1, rr->2
    (0b1010, true), -- grant 3, rr->0
    (0b0000, true)  -- no req -> grant_valid=0
  ]
  let arbEnvs := arbInputsRaw.map fun (req, en) =>
    HEnv.empty
      |>.setBV (w := 4) "req" (BitVec.ofNat 4 req.toNat)
      |>.setBit "gnt_en" en
  let arbOuts := runDesign rrArbiter4Design arbEnvs
  let arbLines := (arbInputsRaw.zip arbOuts).map fun ((req, en), o) =>
    let gv := if o.lookup .bit "grant_valid" then 1 else 0
    let gi := (o.lookup (.bv 2) "grant_id").toNat
    s!"  \{{req.toNat}u, {if en then 1 else 0}, {gv}, {gi}u},"

  -- 7. Sync2R1W256 test sequence (2 independent simultaneous read ports + 1 write port)
  let tdpInputsRaw : List (UInt32 × UInt32 × Bool × UInt32 × UInt32) := [
    (0,  0,  true,  5,  0xCAFE0005),
    (0,  0,  true,  17, 0xBEEF0017),
    (5,  17, true,  99, 0x12345678),
    (17, 99, false, 0,  0),
    (99, 5,  false, 0,  0),
    (0,  0,  false, 0,  0)
  ]
  let tdpEnvs := tdpInputsRaw.map fun (ra0, ra1, we, wa, wd) =>
    HEnv.empty
      |>.setBV (w := 8) "r_addr0" (BitVec.ofNat 8 ra0.toNat)
      |>.setBV (w := 8) "r_addr1" (BitVec.ofNat 8 ra1.toNat)
      |>.setBit "w_en" we
      |>.setBV (w := 8) "w_addr" (BitVec.ofNat 8 wa.toNat)
      |>.setBV (w := 32) "w_data" (BitVec.ofNat 32 wd.toNat)
  let tdpOuts := runDesign sync2R1W256Design tdpEnvs
  let tdpLines := (tdpInputsRaw.zip tdpOuts).map fun ((ra0, ra1, we, wa, wd), o) =>
    let d0 := (o.lookup (.bv 32) "r_data0").toNat
    let d1 := (o.lookup (.bv 32) "r_data1").toNat
    s!"  \{{ra0.toNat}u, {ra1.toNat}u, {if we then 1 else 0}, {wa.toNat}u, {wd.toNat}u, {d0}u, {d1}u},"

  -- 8. ByteMaskBRAM256 test sequence (per-byte write strobes, no same-cycle R/W collision!)
  let bmInputsRaw : List (UInt32 × Bool × UInt32 × UInt32 × UInt32) := [
    (0, true,  3, 0x11223344, 0b1111), -- write all 4 bytes to addr 3
    (3, false, 0, 0,          0b0000), -- read addr 3 -> 0x11223344 next cycle
    (0, true,  3, 0xAA00BB00, 0b1010), -- overwrite bytes 3 and 1 -> 0xAA22BB44
    (3, false, 0, 0,          0b0000), -- read addr 3 -> 0xAA22BB44 next cycle
    (0, true,  3, 0x00CC00DD, 0b0101), -- overwrite bytes 2 and 0 -> 0xAACCBBDD
    (3, false, 0, 0,          0b0000), -- read addr 3 -> 0xAACCBBDD next cycle
    (3, false, 0, 0,          0b0000)  -- confirm 0xAACCBBDD
  ]
  let bmEnvs := bmInputsRaw.map fun (ra, we, wa, wd, ws) =>
    HEnv.empty
      |>.setBV (w := 8) "r_addr" (BitVec.ofNat 8 ra.toNat)
      |>.setBit "w_en" we
      |>.setBV (w := 8) "w_addr" (BitVec.ofNat 8 wa.toNat)
      |>.setBV (w := 32) "w_data" (BitVec.ofNat 32 wd.toNat)
      |>.setBV (w := 4) "w_strb" (BitVec.ofNat 4 ws.toNat)
  let bmOuts := runDesign byteMaskBRAM256Design bmEnvs
  let bmLines := (bmInputsRaw.zip bmOuts).map fun ((ra, we, wa, wd, ws), o) =>
    let rd := (o.lookup (.bv 32) "r_data").toNat
    s!"  \{{ra.toNat}u, {if we then 1 else 0}, {wa.toNat}u, {wd.toNat}u, {ws.toNat}u, {rd}u},"

  -- 9. LookupROM64 test sequence (pre-initialized synchronous ROM)
  let romInputsRaw : List UInt32 := [0, 1, 7, 15, 63, 42, 0]
  let romEnvs := romInputsRaw.map fun ra =>
    HEnv.empty |>.setBV (w := 6) "r_addr" (BitVec.ofNat 6 ra.toNat)
  let romOuts := runDesign lookupROM64Design romEnvs
  let romLines := (romInputsRaw.zip romOuts).map fun (ra, o) =>
    let rd := (o.lookup (.bv 32) "r_data").toNat
    s!"  \{{ra.toNat}u, {rd}u},"

  -- 10. CombMACChain_ElasticPipe2 test sequence (backpressure stalls!)
  let epInputsRaw : List (UInt32 × UInt32 × UInt32 × Bool × Bool) := [
    (2, 3, 4, true,  true),  -- accept T0
    (5, 6, 7, true,  true),  -- accept T1
    (8, 9, 1, true,  false), -- T0 arrives at out_valid=1, STALLED (out_ready=0)!
    (8, 9, 1, true,  false), -- still stalled! must hold T0 bit-exact!
    (8, 9, 1, true,  true),  -- drain T0, accept T2
    (3, 3, 3, false, true),  -- drain T1
    (0, 0, 0, false, true),  -- drain T2
    (0, 0, 0, false, true)   -- empty
  ]
  let epEnvs := epInputsRaw.map fun (a, b, c, iv, orr) =>
    HEnv.empty
      |>.setBV (w := 32) "a" (BitVec.ofNat 32 a.toNat)
      |>.setBV (w := 32) "b" (BitVec.ofNat 32 b.toNat)
      |>.setBV (w := 32) "c" (BitVec.ofNat 32 c.toNat)
      |>.setBit "in_valid" iv
      |>.setBit "out_ready" orr
  let epOuts := runDesign elasticPipeDesign epEnvs
  let epLines := (epInputsRaw.zip epOuts).map fun ((a, b, c, iv, orr), o) =>
    let outVal := (o.lookup (.bv 32) "out").toNat
    let ir := if o.lookup .bit "in_ready" then 1 else 0
    let ov := if o.lookup .bit "out_valid" then 1 else 0
    s!"  \{{a.toNat}u, {b.toNat}u, {c.toNat}u, {if iv then 1 else 0}, {if orr then 1 else 0}, {ir}, {ov}, {outVal}u},"

  -- 11. UARTTx test sequence (send byte 0xA5 over 8N1 at 4 clocks/bit = 44 cycles!)
  let uartInputsRaw : List (Bool × UInt32) :=
    [(false, 0), (true, 0xA5)] ++ List.replicate 44 (false, 0)
  let uartEnvs := uartInputsRaw.map fun (v, d) =>
    HEnv.empty |>.setBit "tx_valid" v |>.setBV (w := 8) "tx_data" (BitVec.ofNat 8 d.toNat)
  let uartOuts := runDesign LambdaHDL.Protocols.Peripherals.uartTxDesign uartEnvs
  let uartLines := (uartInputsRaw.zip uartOuts).map fun ((v, d), o) =>
    let rdy := if o.lookup .bit "tx_ready" then 1 else 0
    let bsy := if o.lookup .bit "tx_busy"  then 1 else 0
    let txo := if o.lookup .bit "tx_out"   then 1 else 0
    s!"  \{{if v then 1 else 0}, {d.toNat}u, {rdy}, {bsy}, {txo}},"

  -- 12. SPIMaster test sequence (full-duplex 0xC3 TX while shifting 0x5A on MISO!)
  let spiMisoBits : List Bool := [false, true, false, true, true, false, true, false] -- 0x5A MSB-first
  let spiInputsRaw : List (Bool × UInt32 × Bool) :=
    [(false, 0, false), (true, 0xC3, false)] ++
    (List.range 36).map fun k =>
      let bitIdx := min (k / 4) 7
      (false, 0, spiMisoBits.getD bitIdx false)
  let spiEnvs := spiInputsRaw.map fun (st, tb, mi) =>
    HEnv.empty
      |>.setBit "start" st
      |>.setBV (w := 8) "tx_byte" (BitVec.ofNat 8 tb.toNat)
      |>.setBit "miso" mi
  let spiOuts := runDesign LambdaHDL.Protocols.Peripherals.spiMasterDesign spiEnvs
  let spiLines := (spiInputsRaw.zip spiOuts).map fun ((st, tb, mi), o) =>
    let sck := if o.lookup .bit "sclk"     then 1 else 0
    let mos := if o.lookup .bit "mosi"     then 1 else 0
    let csn := if o.lookup .bit "cs_n"     then 1 else 0
    let bsy := if o.lookup .bit "busy"     then 1 else 0
    let rxv := if o.lookup .bit "rx_valid" then 1 else 0
    let rxb := (o.lookup (.bv 8) "rx_byte").toNat
    s!"  \{{if st then 1 else 0}, {tb.toNat}u, {if mi then 1 else 0}, {sck}, {mos}, {csn}, {bsy}, {rxv}, {rxb}u},"

  let hdr := String.intercalate "\n" [
    "// Auto-generated by LambdaHDL v0.14 (`lambda-hdl-gen`) from Lean's exact executable semantics.",
    "#pragma once",
    "#include <cstdint>",
    "",
    "struct MACVec { uint32_t a, b, c, exp_out; };",
    "static const MACVec kMACVectors[] = {",
    String.intercalate "\n" macLines,
    "};",
    "",
    "struct FIFOVec { uint8_t enq_valid; uint32_t enq_data; uint8_t deq_ready; uint8_t exp_enq_ready; uint8_t exp_deq_valid; uint32_t exp_deq_data; uint8_t exp_occ; };",
    "static const FIFOVec kFIFOVectors[] = {",
    String.intercalate "\n" fifoLines,
    "};",
    "",
    "struct BRAMVec { uint8_t r_addr; uint8_t w_en; uint8_t w_addr; uint32_t w_data; uint32_t exp_r_data; };",
    "static const BRAMVec kBRAMVectors[] = {",
    String.intercalate "\n" bramLines,
    "};",
    "",
    "struct DualVec { uint32_t a0[4], w0[4], a1[4], w1[4]; uint8_t acc_en, acc_clr; uint32_t exp_c0, exp_c1, exp_total_acc, exp_total_dot; };",
    "static const DualVec kDualVectors[] = {",
    String.intercalate "\n" dualLines,
    "};",
    "",
    "struct SkidVec { uint8_t in_valid; uint32_t in_data; uint8_t out_ready; uint8_t exp_in_ready; uint8_t exp_out_valid; uint32_t exp_out_data; };",
    "static const SkidVec kSkidVectors[] = {",
    String.intercalate "\n" skidLines,
    "};",
    "",
    "struct ArbVec { uint8_t req; uint8_t gnt_en; uint8_t exp_grant_valid; uint8_t exp_grant_id; };",
    "static const ArbVec kArbVectors[] = {",
    String.intercalate "\n" arbLines,
    "};",
    "",
    "struct TDPVec { uint8_t r_addr0, r_addr1, w_en, w_addr; uint32_t w_data, exp_r_data0, exp_r_data1; };",
    "static const TDPVec kTDPVectors[] = {",
    String.intercalate "\n" tdpLines,
    "};",
    "",
    "struct BMVec { uint8_t r_addr, w_en, w_addr; uint32_t w_data; uint8_t w_strb; uint32_t exp_r_data; };",
    "static const BMVec kBMVectors[] = {",
    String.intercalate "\n" bmLines,
    "};",
    "",
    "struct ROMVec { uint8_t r_addr; uint32_t exp_r_data; };",
    "static const ROMVec kROMVectors[] = {",
    String.intercalate "\n" romLines,
    "};",
    "",
    "struct ElasticPipeVec { uint32_t a, b, c; uint8_t in_valid, out_ready, exp_in_ready, exp_out_valid; uint32_t exp_out; };",
    "static const ElasticPipeVec kElasticPipeVectors[] = {",
    String.intercalate "\n" epLines,
    "};",
    "",
    "struct UARTVec { uint8_t tx_valid; uint8_t tx_data; uint8_t exp_tx_ready, exp_tx_busy, exp_tx_out; };",
    "static const UARTVec kUARTVectors[] = {",
    String.intercalate "\n" uartLines,
    "};",
    "",
    "struct SPIVec { uint8_t start; uint8_t tx_byte; uint8_t miso; uint8_t exp_sclk, exp_mosi, exp_cs_n, exp_busy, exp_rx_valid, exp_rx_byte; };",
    "static const SPIVec kSPIVectors[] = {",
    String.intercalate "\n" spiLines,
    "};",
    ""
  ]
  (hdr, fifoEnvs)

def main : IO Unit := do
  let outDir : System.FilePath := "gen"
  IO.FS.createDirAll outDir

  let designs : List HDesign := [
    pipelinedMAC4Design,
    guardedFIFO4Design,
    syncBRAM256Design,
    dualCoreTopDesign,
    skidBuffer32Design,
    rrArbiter4Design,
    cdcSync2FFDesign,
    sync2R1W256Design,
    byteMaskBRAM256Design,
    lookupROM64Design,
    elasticPipeDesign,
    LambdaHDL.Protocols.Peripherals.uartTxDesign,
    LambdaHDL.Protocols.Peripherals.spiMasterDesign
  ]

  for d in designs do
    -- 1. Static well-formedness & acyclicity check BEFORE codegen!
    match LambdaHDL.Check.checkDesign d with
    | .error err =>
      throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for {d.top}: {err}"
    | .ok () => pure ()

    -- 2. Emit FIRRTL 4.0, Direct SystemVerilog, AND Standalone C++17 Simulator!
    let firPath := outDir / s!"{d.top}.fir"
    let svPath  := outDir / s!"{d.top}.sv"
    let cppPath := outDir / s!"Sim_{d.top}.hpp"
    IO.FS.writeFile firPath (LambdaHDL.Backend.FIRRTL.emitDesign d)
    IO.FS.writeFile svPath  (LambdaHDL.Backend.Verilog.emitDesign d)
    IO.FS.writeFile cppPath (LambdaHDL.Backend.CppSim.emitDesign d)
    IO.println s!"[lambda-hdl-gen] Checked & emitted {d.top}: .fir + .sv + Sim_{d.top}.hpp ({d.modules.length} module(s))"

  let (goldenHdr, fifoEnvs) := buildGoldenAndVCD
  IO.FS.writeFile (outDir / "golden_vectors.h") goldenHdr
  IO.FS.writeFile (outDir / "GuardedFIFO4.vcd") (LambdaHDL.Sim.VCD.dumpVCD guardedFIFO4Design fifoEnvs)
  -- Check & emit SoC Protocol IP: SplitToAXI4Bridge, AXI4LiteCSR, AXI4Mux4
  let skidMod := skidBuffer "SkidBuffer32" (.bv 32)
  let axi4Mod := LambdaHDL.Protocols.AXI4.splitToAXI4Bridge "SplitToAXI4Bridge"
  let axilMod := LambdaHDL.Protocols.AXI4Lite.gpuAXI4LiteCSR "AXI4LiteCSR"
  let mux4Mod := LambdaHDL.Protocols.AXI4Mux4.axi4Mux4 "AXI4Mux4"
  let burstMod := LambdaHDL.Protocols.AXI4Burst.axi4BurstDMA "AXI4BurstDMA"
  let afifoMod := LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4 "AsyncFIFO4" 32
  -- Exercise Timing-Driven AutoPipeline (both free-running and elastic backpressured!)
  let (autoPipedMod, apLat) := LambdaHDL.AutoPipeline.autoPipelineModule 10 combMACChainMod
  let autoPipedDesign : HDesign := { top := autoPipedMod.name, modules := [autoPipedMod] }
  let autoSchedFifo := LambdaHDL.AutoSchedule.autoScheduleModule guardedFIFO4
  match LambdaHDL.Check.checkModule autoSchedFifo with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] AutoSchedule check failed: {err}"
  | .ok () => pure ()

  -- v0.13: True Dual-Clock AsyncFIFO + SDC/XDC Timing Constraints + Negative Static CDC Violation Rejection!
  let dualClkFifo := LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClk "AsyncFIFO4DualClk" 32
  IO.FS.writeFile (outDir / "AsyncFIFO4DualClk.sdc") (LambdaHDL.Backend.Verilog.emitSDCConstraints dualClkFifo "10.0")
  IO.FS.writeFile (outDir / "AsyncFIFO4DualClk.xdc") (LambdaHDL.Backend.Verilog.emitXDCConstraints dualClkFifo "10.0")
  let buggyCDCCross : HModule :=
    let wrDom := ClockDomain.mkNamed "wr" "wr_clk" "wr_rst"
    let rdDom := ClockDomain.mkNamed "rd" "rd_clk" "rd_rst"
    LambdaHDL.Builder.buildModule "BuggyCDCCross" do
      LambdaHDL.Builder.setDomain wrDom
      LambdaHDL.Builder.addDomain rdDom
      let wrIn ← LambdaHDL.Builder.inputBV "wr_in" 8
      LambdaHDL.Builder.inDomain rdDom do
        -- Illegal raw combinational cross-domain read from wr_clk into rd_clk!
        let badW ← LambdaHDL.Builder.wire "bad_cross" (wrIn + .litBV 1#8)
        LambdaHDL.Builder.output "rd_out" badW
  match LambdaHDL.Check.checkModule buggyCDCCross with
  | .ok () => throw <| IO.userError "[lambda-hdl-gen] Static CDC checker FAILED to reject illegal cross-domain wire!"
  | .error err => IO.println s!"[lambda-hdl-gen] [CDC NEG PASS] Rejected illegal CDC crossing: {err}"

  for d in [LambdaHDL.Protocols.AXI4.splitToAXI4BridgeDesign,
            LambdaHDL.Protocols.AXI4Lite.gpuAXI4LiteCSRDesign,
            LambdaHDL.Protocols.AXI4Mux4.axi4Mux4Design,
            LambdaHDL.Protocols.AXI4Burst.axi4BurstDMADesign,
            LambdaHDL.Protocols.AXIS.axisSkid32Design,
            LambdaHDL.Protocols.AXIS.axisWidthUp32to64Design,
            LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2Design,
            LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4Design,
            LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClkDesign,
            autoPipedDesign] do
    match LambdaHDL.Check.checkDesign d with
    | .error err =>
      throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for {d.top}: {err}"
    | .ok () => pure ()
    IO.FS.writeFile (outDir / s!"{d.top}.fir") (LambdaHDL.Backend.FIRRTL.emitDesign d)
    IO.FS.writeFile (outDir / s!"{d.top}.sv")  (LambdaHDL.Backend.Verilog.emitDesign d)
  IO.println s!"[lambda-hdl-gen] AutoPipeline partitioned CombMACChain -> {autoPipedMod.name} (latency={apLat} cycles, regs={autoPipedMod.regs.length})"

  -- Auto-generate C header for AXI4-Lite GPU CSRs (zero RTL/SW address drift!)
  IO.FS.writeFile (outDir / "gpu_soc_csr.h")
    (LambdaHDL.Protocols.AXI4Lite.emitCSRHeader "GPU_SOC_CSR_H" "GPU_CSR" LambdaHDL.Protocols.AXI4Lite.gpuSoCCSRs)

  -- Emit 11 Positive Z3 Formal Proofs (16-Cycle BMC + Unbounded k-Induction for ALL t >= 0!)
  IO.FS.writeFile (outDir / "SkidBuffer32_bmc.smt2")       (LambdaHDL.Backend.SMT2.emitBMC skidMod 16)
  IO.FS.writeFile (outDir / "SkidBuffer32_kind.smt2")      (LambdaHDL.Backend.SMT2.emitKInductionStep skidMod 2)
  IO.FS.writeFile (outDir / "GuardedFIFO4_bmc.smt2")       (LambdaHDL.Backend.SMT2.emitBMC guardedFIFO4 16)
  IO.FS.writeFile (outDir / "GuardedFIFO4_kind.smt2")      (LambdaHDL.Backend.SMT2.emitKInductionStep guardedFIFO4 2)
  IO.FS.writeFile (outDir / "SplitToAXI4Bridge_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC axi4Mod 16)
  IO.FS.writeFile (outDir / "SplitToAXI4Bridge_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep axi4Mod 1)
  IO.FS.writeFile (outDir / "AXI4LiteCSR_bmc.smt2")        (LambdaHDL.Backend.SMT2.emitBMC axilMod 16)
  IO.FS.writeFile (outDir / "AXI4LiteCSR_kind.smt2")       (LambdaHDL.Backend.SMT2.emitKInductionStep axilMod 1)
  IO.FS.writeFile (outDir / "AXI4Mux4_bmc.smt2")           (LambdaHDL.Backend.SMT2.emitBMC mux4Mod 16)
  IO.FS.writeFile (outDir / "AXI4Mux4_kind.smt2")          (LambdaHDL.Backend.SMT2.emitKInductionStep mux4Mod 1)
  IO.FS.writeFile (outDir / "AXI4BurstDMA_bmc.smt2")       (LambdaHDL.Backend.SMT2.emitBMC burstMod 16)
  IO.FS.writeFile (outDir / "AXI4BurstDMA_kind.smt2")      (LambdaHDL.Backend.SMT2.emitKInductionStep burstMod 1)
  IO.FS.writeFile (outDir / "AsyncFIFO4_bmc.smt2")         (LambdaHDL.Backend.SMT2.emitBMC afifoMod 16)

  -- v0.14: AXIS, AXI4Crossbar2x2, UARTTx & SPIMaster Formal BMC + Unbounded k-Induction!
  let axisSkidMod  := LambdaHDL.Protocols.AXIS.axisSkid "AXISSkid32" 32
  let axisWidthMod := LambdaHDL.Protocols.AXIS.axisWidthUp32to64 "AXISWidthUp32to64"
  let xbar2x2Mod   := LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2 "AXI4Crossbar2x2" 32
  let uartMod      := LambdaHDL.Protocols.Peripherals.uartTx "UARTTx" 4
  let spiMod       := LambdaHDL.Protocols.Peripherals.spiMaster "SPIMaster" 2
  IO.FS.writeFile (outDir / "AXISSkid32_bmc.smt2")         (LambdaHDL.Backend.SMT2.emitBMC axisSkidMod 16)
  IO.FS.writeFile (outDir / "AXISSkid32_kind.smt2")        (LambdaHDL.Backend.SMT2.emitKInductionStep axisSkidMod 2)
  IO.FS.writeFile (outDir / "AXISWidthUp32to64_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC axisWidthMod 16)
  IO.FS.writeFile (outDir / "AXISWidthUp32to64_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep axisWidthMod 1)
  IO.FS.writeFile (outDir / "AXI4Crossbar2x2_bmc.smt2")    (LambdaHDL.Backend.SMT2.emitBMC xbar2x2Mod 12)
  IO.FS.writeFile (outDir / "AXI4Crossbar2x2_kind.smt2")   (LambdaHDL.Backend.SMT2.emitKInductionStep xbar2x2Mod 1)
  IO.FS.writeFile (outDir / "UARTTx_bmc.smt2")             (LambdaHDL.Backend.SMT2.emitBMC uartMod 16)
  IO.FS.writeFile (outDir / "UARTTx_kind.smt2")            (LambdaHDL.Backend.SMT2.emitKInductionStep uartMod 1)
  IO.FS.writeFile (outDir / "SPIMaster_bmc.smt2")          (LambdaHDL.Backend.SMT2.emitBMC spiMod 16)
  IO.FS.writeFile (outDir / "SPIMaster_kind.smt2")         (LambdaHDL.Backend.SMT2.emitKInductionStep spiMod 1)
  let buggyUart : HModule :=
    { uartMod with
      rules := uartMod.rules.map fun r =>
        if r.name == "rule_uart_shift" then { r with guard := .ref .bit "busy_r" } else r }
  IO.FS.writeFile (outDir / "Mutant_UARTTx_bug_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC buggyUart 12)

  -- v0.12: Hierarchical Multi-Module SMT2 + Typed SubMod Handles + Assume-Guarantee Contracts + Verified DCE
  let dualSkidTop : HModule :=
    LambdaHDL.Builder.buildModule "DualSkidTop" do
      let v0 ← LambdaHDL.Builder.inputBit "in0_valid"
      let d0 ← LambdaHDL.Builder.inputBV  "in0_data" 32
      let r0 ← LambdaHDL.Builder.inputBit "out0_ready"
      let v1 ← LambdaHDL.Builder.inputBit "in1_valid"
      let d1 ← LambdaHDL.Builder.inputBV  "in1_data" 32
      let r1 ← LambdaHDL.Builder.inputBit "out1_ready"
      -- Compile-time checked port bindings & output lookups via TypedSubMod!
      let u0 ← LambdaHDL.Builder.submodTyped "u_s0" skidMod [
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_valid" v0 (by decide),
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_data" d0 (by decide),
        LambdaHDL.Builder.SubInputWire.bind skidMod "out_ready" r0 (by decide)
      ]
      let u1 ← LambdaHDL.Builder.submodTyped "u_s1" skidMod [
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_valid" v1 (by decide),
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_data" d1 (by decide),
        LambdaHDL.Builder.SubInputWire.bind skidMod "out_ready" r1 (by decide)
      ]
      let ov0 := u0.out "out_valid" .bit (by decide)
      let ov1 := u1.out "out_valid" .bit (by decide)
      let ir0 := u0.out "in_ready" .bit (by decide)
      let ir1 := u1.out "in_ready" .bit (by decide)
      let anyV ← LambdaHDL.Builder.wire "any_valid" (ov0 ||| ov1)
      -- Joint hierarchical property: whenever either channel is backpressured (`!in_ready`), it MUST have valid data!
      LambdaHDL.Builder.assertProp "dual_skid_liveness"
        ((.bOr ir0 ov0) &&& (.bOr ir1 ov1))
        "DualSkidTop: stalled channel must hold valid output"
      LambdaHDL.Builder.output "any_valid_out" anyV
      LambdaHDL.Builder.output "out0_valid" ov0
      LambdaHDL.Builder.output "out1_valid" ov1
      LambdaHDL.Builder.output "in0_ready" ir0
      LambdaHDL.Builder.output "in1_ready" ir1
  let dualSkidDesign : HDesign := { top := "DualSkidTop", modules := [skidMod, dualSkidTop] }
  match LambdaHDL.Check.checkDesign dualSkidDesign with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for DualSkidTop: {err}"
  | .ok () => pure ()
  IO.FS.writeFile (outDir / "DualSkidTop.fir") (LambdaHDL.Backend.FIRRTL.emitDesign dualSkidDesign)
  IO.FS.writeFile (outDir / "DualSkidTop.sv")  (LambdaHDL.Backend.Verilog.emitDesign dualSkidDesign)
  IO.FS.writeFile (outDir / "DualSkidTop_hier_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitDesignBMC dualSkidDesign 8)
  IO.FS.writeFile (outDir / "DualSkidTop_hier_kind.smt2") (LambdaHDL.Backend.SMT2.emitDesignKInductionStep dualSkidDesign 2)

  -- Assume-Guarantee Contract module (`HAssume` + `HAssert`) & Compositional k-Induction
  let contractGate : HModule :=
    LambdaHDL.Builder.buildModule "ContractGate" do
      let reqV ← LambdaHDL.Builder.inputBit "req_valid"
      let reqA ← LambdaHDL.Builder.inputBV  "req_addr" 8
      let lastA ← LambdaHDL.Builder.reg (ty := .bv 8) "last_addr_r" 0#8
      let lastV ← LambdaHDL.Builder.reg (ty := .bit) "last_valid_r" false
      -- Environmental contract: caller guarantees req_addr < 16 whenever req_valid = 1!
      LambdaHDL.Builder.assumeProp "req_addr_bounded"
        ((~~~reqV) ||| (.bvUlt reqA (.litBV 16#8)))
        "Environment must issue req_addr < 16"
      LambdaHDL.Builder.whenRule "rule_latch" reqV do
        LambdaHDL.Builder.assign lastA reqA
        LambdaHDL.Builder.assign lastV (.litBit true)
      -- Guarantee: latched address is ALWAYS < 16 (unbounded t >= 0!)
      LambdaHDL.Builder.assertProp "last_addr_bounded"
        ((~~~lastV.val) ||| (.bvUlt lastA.val (.litBV 16#8)))
        "Latched address must remain < 16"
      LambdaHDL.Builder.output "out_valid" lastV.val
      LambdaHDL.Builder.output "out_addr" lastA.val
  let contractWrap : HModule :=
    LambdaHDL.Builder.buildModule "ContractWrap" do
      let en ← LambdaHDL.Builder.inputBit "en"
      let rawIdx ← LambdaHDL.Builder.inputBV "raw_idx" 8
      -- Mask input to [0..15] to discharge child `ContractGate`'s `HAssume`!
      let safeIdx ← LambdaHDL.Builder.wire "safe_idx" (rawIdx &&& .litBV 15#8)
      let uG ← LambdaHDL.Builder.submodTyped "u_gate" contractGate [
        LambdaHDL.Builder.SubInputWire.bind contractGate "req_valid" en (by decide),
        LambdaHDL.Builder.SubInputWire.bind contractGate "req_addr" safeIdx (by decide)
      ]
      LambdaHDL.Builder.output "out_valid" (uG.out "out_valid" .bit (by decide))
      LambdaHDL.Builder.output "out_addr"  (uG.out "out_addr" (.bv 8) (by decide))
  let contractDesign : HDesign := { top := "ContractWrap", modules := [contractGate, contractWrap] }
  match LambdaHDL.Check.checkDesign contractDesign with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for ContractWrap: {err}"
  | .ok () => pure ()
  IO.FS.writeFile (outDir / "ContractGate.fir") (LambdaHDL.Backend.FIRRTL.emitSingleModule contractGate)
  IO.FS.writeFile (outDir / "ContractGate.sv")  (LambdaHDL.Backend.Verilog.emitSingleModule contractGate)
  IO.FS.writeFile (outDir / "ContractGate_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC contractGate 12)
  IO.FS.writeFile (outDir / "ContractGate_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep contractGate 1)
  IO.FS.writeFile (outDir / "ContractWrap_comp_kind.smt2") (LambdaHDL.Backend.SMT2.emitCompositionalKInduction contractDesign 1)
  -- Non-vacuity mutant: dropping `HAssume` from `ContractGate` MUST fail (`sat`)!
  let noAssumeGate : HModule := { contractGate with assumes := [] }
  IO.FS.writeFile (outDir / "Mutant_ContractGate_noassume_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC noAssumeGate 4)

  -- Emit 3 Positive Z3 Combinational Equivalence Checks (CEC: ALL 2^N inputs!)
  let cseMod := LambdaHDL.DAG.cseModule (vecMACCore 4)
  match LambdaHDL.Check.checkModule cseMod with
  | .error e => throw <| IO.userError s!"[lambda-hdl-gen] DAG CSE check failed: {e}"
  | .ok () => pure ()
  IO.FS.writeFile (outDir / "CEC_VecMACCore_cse.smt2")
    (LambdaHDL.Backend.SMT2.emitModuleEquivCEC "VecMACCore_vs_DAG_CSE" (vecMACCore 4) cseMod "dot_out")
  let arbIn : List PortDecl := [{ name := "req", ty := .bv 4 }, { name := "rr", ty := .bv 2 }]
  let arbE := rrArb4Expr (.ref (.bv 4) "req") (.ref (.bv 2) "rr")
  IO.FS.writeFile (outDir / "CEC_RRArb4_opt.smt2")
    (LambdaHDL.Backend.SMT2.emitExprEquivCEC "RRArb4_vs_opt" arbIn arbE arbE.opt)
  -- Verified DCE pass test: add dead wires and confirm `dceModule` eliminates them + Z3 CEC proves equivalence!
  let deadWireMod : HModule :=
    LambdaHDL.Builder.buildModule "DeadWireDemo" do
      let x ← LambdaHDL.Builder.inputBV "x" 32
      let y ← LambdaHDL.Builder.inputBV "y" 32
      let dead1 ← LambdaHDL.Builder.wire "dead_mul" (x * y)
      let _dead2 ← LambdaHDL.Builder.wire "dead_add" (dead1 + .litBV 7#32)
      let live1 ← LambdaHDL.Builder.wire "live_xor" (x ^^^ y)
      LambdaHDL.Builder.output "out" (live1 + x)
  let dceCleaned := LambdaHDL.DCE.dceModule deadWireMod
  if dceCleaned.wires.length != 1 then
    throw <| IO.userError s!"[lambda-hdl-gen] DCE expected 1 live wire, got {dceCleaned.wires.length}"
  IO.FS.writeFile (outDir / "CEC_DeadWire_dce.smt2")
    (LambdaHDL.Backend.SMT2.emitModuleEquivCEC "DeadWireDemo_vs_DCE" deadWireMod dceCleaned "out")

  -- Emit 6 Non-Vacuity Mutant Bug-Rejection Checks (Z3 MUST return `sat`!) + Live CEX->VCD!
  let buggySkid : HModule :=
    { skidMod with
      rules := skidMod.rules.map fun r =>
        if r.name == "rule_capture_skid" then { r with guard := .litBit true } else r }
  let buggyDualDesign : HDesign := { top := "DualSkidTop", modules := [buggySkid, dualSkidTop] }
  IO.FS.writeFile (outDir / "Mutant_DualSkidTop_hier_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignBMC buggyDualDesign 4)
  IO.FS.writeFile (outDir / "Mutant_SkidBuffer32_bug_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMCWithModel buggySkid 4)
  let buggyAxi4 : HModule :=
    { axi4Mod with
      rules := axi4Mod.rules.map fun r =>
        if r.name == "rule_ar_clear" then { r with guard := .ref .bit "ar_valid_r" } else r }
  IO.FS.writeFile (outDir / "Mutant_AXI4Bridge_bug_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC buggyAxi4 4)
  let buggyBurst : HModule :=
    { burstMod with
      rules := burstMod.rules.map fun r =>
        if r.name == "rule_ar_handshake" then { r with guard := .ref .bit "ar_valid_r" } else r }
  IO.FS.writeFile (outDir / "Mutant_AXI4BurstDMA_bug_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC buggyBurst 4)
  IO.FS.writeFile (outDir / "Mutant_CEC_bug.smt2")
    (LambdaHDL.Backend.SMT2.emitExprEquivCEC "CEC_1bit_bug" arbIn arbE (arbE ^^^ .litBV 1#2))

  -- Also exercise Z3 CEX -> VCD dumper on a synthetic sat trace (and live z3 run in Makefile!)
  let sampleZ3 := "sat\n((in_valid_t0 true) (out_ready_t0 false) (skid_valid_t0 false) (skid_valid_t1 true) (_assert_no_skid_when_out_empty_t1 false))"
  IO.FS.writeFile (outDir / "SkidBuffer32_bug_cex_sample.vcd")
    (LambdaHDL.Sim.SMTVCD.z3ModelToVCD buggySkid 2 sampleZ3)

  IO.println "[lambda-hdl-gen] Generated golden_vectors.h + GuardedFIFO4.vcd + gpu_soc_csr.h + 38 SMT2 proofs (31 pos + 7 mutant)"
  IO.println (LambdaHDL.Estimate.reportPPA mux4Mod 4)
  IO.println (LambdaHDL.Schedule.reportSchedule mux4Mod)
