import LambdaHDL
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.CppSim
import LambdaHDL.Sim.VCD
import LambdaHDL.Core.Check
import LambdaHDL.StdLib
import LambdaHDL.Examples.Showcase
import LambdaHDL.Examples.CacheRefinement
import LambdaHDL.Examples.AsyncFIFORefinement
import LambdaHDL.Examples.AXIFunctional
import LambdaHDL.Examples.ULX3STop
import LambdaHDL.Examples.TinyTapeout
import LambdaHDL.Examples.WideMulPipe
import LambdaHDL.Examples.XilinxUltraScale
import LambdaHDL.Examples.Regressions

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
private def buildGoldenAndVCD (cacheTrace : List (HEnv × HEnv)) :
    String × List HEnv × List HEnv × List HEnv × List Nat :=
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

  -- 13. Cache replay generated with a transactional backing-memory model.
  let cacheEnvs := cacheTrace.map (·.1)
  let cacheLines := cacheTrace.map fun (input, output) =>
    let flag (env : HEnv) (name : String) := if env.lookup .bit name then 1 else 0
    let address (env : HEnv) (name : String) := (env.lookup (.bv 16) name).toNat
    let word (env : HEnv) (name : String) := (env.lookup (.bv 32) name).toNat
    s!"  \{{flag input "cpu_req_valid"}, {flag input "cpu_req_we"}, {address input "cpu_req_addr"}u, {word input "cpu_req_wdata"}u, {flag input "mem_resp_valid"}, {word input "mem_resp_data"}u, {flag output "cpu_req_ready"}, {flag output "cpu_resp_valid"}, {word output "cpu_resp_data"}u, {flag output "cpu_resp_hit"}, {flag output "mem_req_valid"}, {flag output "mem_req_we"}, {address output "mem_req_addr"}u, {word output "mem_req_wdata"}u},"

  -- 14. 128-bit SplitToAXI4Bridge test sequence (128-bit WideBV CppSim + compiled arcilator!)
  let axi4InputsRaw : List (Bool × Bool × Bool × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × Bool × Bool × Bool × UInt32 × UInt32) := [
    -- (reqV, reqWe, reqBurst, reqAddr, wd0, wd1, wd2, wd3, awRdy, wRdy, rV, rd0, rd3)
    (true,  true,  false, 0x0010, 0x11111111, 0x22222222, 0x33333333, 0x44444444, false, false, false, 0,          0),
    (false, false, false, 0,      0,          0,          0,          0,          true,  true,  false, 0,          0),
    (true,  false, false, 0x0020, 0,          0,          0,          0,          true,  true,  true,  0xAAAA0001, 0xDDDD0004),
    (false, false, false, 0,      0,          0,          0,          0,          true,  true,  false, 0,          0)
  ]
  let axi4Envs := axi4InputsRaw.map fun (rv, we, br, ad, w0, w1, w2, w3, awr, wr, rval, rd0, rd3) =>
    let rdata128 : BitVec 128 :=
      (BitVec.ofNat 32 rd3.toNat ++ BitVec.ofNat 32 0xCCCC0003) ++
      (BitVec.ofNat 32 0xBBBB0002 ++ BitVec.ofNat 32 rd0.toNat)
    HEnv.empty
      |>.setBit "req_valid" rv |>.setBit "req_we" we |>.setBit "req_burst" br
      |>.setBV (w := 16) "req_addr" (BitVec.ofNat 16 ad.toNat)
      |>.setBV (w := 8)  "req_tag"  (BitVec.ofNat 8 0x15)
      |>.setBV (w := 4)  "req_wmask" (BitVec.ofNat 4 0xF)
      |>.setBV (w := 32) "req_wdata0" (BitVec.ofNat 32 w0.toNat)
      |>.setBV (w := 32) "req_wdata1" (BitVec.ofNat 32 w1.toNat)
      |>.setBV (w := 32) "req_wdata2" (BitVec.ofNat 32 w2.toNat)
      |>.setBV (w := 32) "req_wdata3" (BitVec.ofNat 32 w3.toNat)
      |>.setBit "m_axi_awready" awr |>.setBit "m_axi_wready" wr
      |>.setBit "m_axi_arready" true
      |>.setBit "m_axi_rvalid" rval |>.setBV (w := 8) "m_axi_rid" (BitVec.ofNat 8 0x15)
      |>.setBV (w := 128) "m_axi_rdata" rdata128 |>.setBit "m_axi_rlast" true
  let axi4Outs := runDesign LambdaHDL.Protocols.AXI4.splitToAXI4BridgeDesign axi4Envs
  let axi4Lines := (axi4InputsRaw.zip axi4Outs).map fun ((rv, we, br, ad, w0, w1, w2, w3, awr, wr, rval, rd0, rd3), o) =>
    let awv := if o.lookup .bit "m_axi_awvalid" then 1 else 0
    let wv  := if o.lookup .bit "m_axi_wvalid"  then 1 else 0
    let w128 := (o.lookup (.bv 128) "m_axi_wdata").toNat
    let wlo := w128 &&& 0xFFFFFFFFFFFFFFFF
    let whi := (w128 >>> 64) &&& 0xFFFFFFFFFFFFFFFF
    let d0  := (o.lookup (.bv 32) "resp_d0").toNat
    let d3  := (o.lookup (.bv 32) "resp_d3").toNat
    s!"  \{{if rv then 1 else 0}, {if we then 1 else 0}, {if br then 1 else 0}, {ad.toNat}u, {w0.toNat}u, {w1.toNat}u, {w2.toNat}u, {w3.toNat}u, {if awr then 1 else 0}, {if wr then 1 else 0}, {if rval then 1 else 0}, {rd0.toNat}u, {rd3.toNat}u, {awv}, {wv}, {wlo}ULL, {whi}ULL, {d0}u, {d3}u},"

  -- 15. True Multi-Clock 3:2 Async Ratio Simulation of AsyncFIFO4DualClk (`stepModuleDomain`)!
  let dualClkMod := LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClk "AsyncFIFO4DualClk" 32
  let dualSchedule : List (Bool × Bool × UInt32 × Bool) := [
    -- (tickWr, wrValid, wrData, rdReady): interleaves wr_clk (3x) and rd_clk (2x)!
    (true,  true,  0xAA000001, true),
    (true,  true,  0xAA000002, true),
    (false, false, 0,          true),
    (true,  true,  0xAA000003, true),
    (false, false, 0,          true),
    (true,  false, 0,          true),
    (false, false, 0,          true),
    (false, false, 0,          true),
    (false, false, 0,          true),
    (true,  false, 0,          true),
    (false, false, 0,          true),
    (false, false, 0,          true)
  ]
  let (_, dualClkLinesRev, dualPoppedRev) := dualSchedule.foldl
    (fun (acc : ModState × List String × List Nat) (isWr, wv, wd, rr) =>
      let (st, lines, popped) := acc
      let inp := HEnv.empty
        |>.setBit "wr_valid" wv
        |>.setBV (w := 32) "wr_data" (BitVec.ofNat 32 wd.toNat)
        |>.setBit "rd_ready" rr
      let (st', o) := stepModuleDomain (if isWr then "wr" else "rd") dualClkMod st inp
      let wrdy := if o.lookup .bit "wr_ready" then 1 else 0
      let rv   := if o.lookup .bit "rd_valid" then 1 else 0
      let rd   := (o.lookup (.bv 32) "rd_data").toNat
      let popped' := if !isWr && rv == 1 && rr then rd :: popped else popped
      let line := s!"  \{{if isWr then 1 else 0}, {if wv then 1 else 0}, {wd.toNat}u, {if rr then 1 else 0}, {wrdy}, {rv}, {rd}u},"
      (st', line :: lines, popped')) (initModState 2 (fun _ => none) dualClkMod, [], [])
  let dualClkLines := dualClkLinesRev.reverse
  let dualPopped := dualPoppedRev.reverse

  let hdr := String.intercalate "\n" [
    "// Auto-generated by LambdaHDL v0.15 (`lambda-hdl-gen`) from Lean's exact executable semantics.",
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
    "",
    "struct CacheVec { uint8_t req_v, req_we; uint16_t req_addr; uint32_t req_wdata; uint8_t mem_v; uint32_t mem_d; uint8_t exp_rdy, exp_resp_v; uint32_t exp_resp_d; uint8_t exp_hit, exp_mem_req, exp_mem_we; uint16_t exp_mem_addr; uint32_t exp_mem_wdata; };",
    "static const CacheVec kCacheVectors[] = {",
    String.intercalate "\n" cacheLines,
    "};",
    "",
    "struct AXI4BridgeVec { uint8_t rv, we, br; uint16_t addr; uint32_t wd0, wd1, wd2, wd3; uint8_t awr, wr, rval; uint32_t rd0, rd3; uint8_t exp_awv, exp_wv; uint64_t exp_wlo, exp_whi; uint32_t exp_d0, exp_d3; };",
    "static const AXI4BridgeVec kAXI4BridgeVectors[] = {",
    String.intercalate "\n" axi4Lines,
    "};",
    "",
    "struct DualClkVec { uint8_t is_wr, wr_v; uint32_t wr_d; uint8_t rd_r; uint8_t exp_wr_r, exp_rd_v; uint32_t exp_rd_d; };",
    "static const DualClkVec kDualClkVectors[] = {",
    String.intercalate "\n" dualClkLines,
    "};",
    ""
  ]
  (hdr, fifoEnvs, cacheEnvs, bmEnvs, dualPopped)

private def writeSMT2 := LambdaHDL.Regress.writeSMT2

def main (args : List String) : IO Unit := do
  let outDir : System.FilePath := "gen"
  IO.FS.createDirAll outDir
  -- Self-test of fail-closed propagation: writing a REFUSED SMT2 script must exit nonzero.
  if args.contains "--refusal-selftest" then
    let refused := LambdaHDL.Backend.SMT2.emitBMC
      { LambdaHDL.Regress.regSubChainTop with
        asserts := [{ name := "t", cond := .litBit true, msg := "trivial" }] } 4
    writeSMT2 (outDir / "regress" / "refusal_selftest.smt2") refused
    return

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
    LambdaHDL.Protocols.Peripherals.spiMasterDesign,
    LambdaHDL.Protocols.Cache.directMappedCache16Design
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

  -- v0.15: Also emit CppSim for 128-bit SplitToAXI4Bridge (WideBV<128>!) and AsyncFIFO4DualClk (per-domain tick!)
  IO.FS.writeFile (outDir / "Sim_SplitToAXI4Bridge.hpp")
    (LambdaHDL.Backend.CppSim.emitDesign LambdaHDL.Protocols.AXI4.splitToAXI4BridgeDesign)
  IO.FS.writeFile (outDir / "Sim_AsyncFIFO4DualClk.hpp")
    (LambdaHDL.Backend.CppSim.emitDesign LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClkDesign)

  -- v0.15: External Vendor Hard-Macro BlackBox Demo (`extmodule` in FIRRTL + parameterized SV!)
  let pllWrapMod : HModule :=
    LambdaHDL.Builder.buildModule "PLLClockWrap" do
      let en ← LambdaHDL.Builder.inputBit "pll_en"
      let uPll ← LambdaHDL.Builder.blackbox "u_pll" "VendorPLL"
        [{ portName := "en", ty := .bit, expr := en }]
        [{ name := "locked", ty := .bit }, { name := "clk_div", ty := .bv 4 }]
        [("DIVCLK_DIVIDE", "1"), ("CLKFBOUT_MULT", "10")]
        true
      LambdaHDL.Builder.output "pll_locked" (uPll.out "locked" .bit)
      LambdaHDL.Builder.output "pll_div"    (uPll.out "clk_div" (.bv 4))
  let pllWrapDesign : HDesign := { top := "PLLClockWrap", modules := [pllWrapMod] }
  match LambdaHDL.Check.checkDesign pllWrapDesign with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] BlackBox check FAILED: {err}"
  | .ok () => pure ()
  IO.FS.writeFile (outDir / "PLLClockWrap.fir") (LambdaHDL.Backend.FIRRTL.emitDesign pllWrapDesign)
  IO.FS.writeFile (outDir / "PLLClockWrap.sv")  (LambdaHDL.Backend.Verilog.emitDesign pllWrapDesign)

  let cacheTrace ← match CacheRefinement.evictionRegression
      LambdaHDL.Protocols.Cache.directMappedCache16Design with
    | .ok trace => pure trace
    | .error err => throw (IO.userError err)
  let (goldenHdr, fifoEnvs, cacheEnvs, bmEnvs, dualPopped) := buildGoldenAndVCD cacheTrace
  if dualPopped != [0xAA000001, 0xAA000002, 0xAA000003] then
    throw <| IO.userError s!"[lambda-hdl-gen] AsyncFIFO4DualClk queue refinement FAILED: got {repr dualPopped}, expected [0xAA000001, 0xAA000002, 0xAA000003]"
  IO.println s!"[lambda-hdl-gen] [REFINEMENT PASS] AsyncFIFO4DualClk popped exact FIFO sequence {repr dualPopped}"
  IO.FS.writeFile (outDir / "golden_vectors.h") goldenHdr
  IO.FS.writeFile (outDir / "GuardedFIFO4.vcd") (LambdaHDL.Sim.VCD.dumpVCD guardedFIFO4Design fifoEnvs)
  -- Reachability covers: one `<base>_<cover>.smt2` per `HCover`, listed in gen/covers.list
  -- (`make bmc` requires every listed file to be `sat`).
  let coverFiles ← IO.mkRef (#[] : Array String)
  let emitCovers (m : HModule) (base : String) (depth : Nat) : IO Unit := do
    if m.covers.isEmpty then
      throw <| IO.userError s!"[lambda-hdl-gen] {base}: positive proof has no HCover reachability witness"
    for c in m.covers do
      let f := s!"{base}_{c.name}"
      writeSMT2 (outDir / s!"{f}.smt2") (LambdaHDL.Backend.SMT2.emitCoverBMC m c.name depth)
      coverFiles.modify (·.push f)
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

  -- v0.17: Parameterized microarchitectural family for multi-seed AI PPA Pareto sweeps
  let fifo8Mod   := guardedFIFO "GuardedFIFO8" 3 32
  let fifo16Mod  := guardedFIFO "GuardedFIFO16" 4 32
  let skid64Mod  := skidBuffer "SkidBuffer64" (.bv 64)
  for d in [LambdaHDL.Protocols.AXI4.splitToAXI4BridgeDesign,
            LambdaHDL.Protocols.AXI4Lite.gpuAXI4LiteCSRDesign,
            LambdaHDL.Protocols.AXI4Mux4.axi4Mux4Design,
            LambdaHDL.Protocols.AXI4Burst.axi4BurstDMADesign,
            LambdaHDL.Protocols.AXIS.axisSkid32Design,
            LambdaHDL.Protocols.AXIS.axisWidthUp32to64Design,
            LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2Design,
            LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4Design,
            LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClkDesign,
            autoPipedDesign,
            { top := "GuardedFIFO8",  modules := [fifo8Mod] },
            { top := "GuardedFIFO16", modules := [fifo16Mod] },
            { top := "SkidBuffer64",  modules := [skid64Mod] },
            LambdaHDL.Examples.ULX3STop.ulx3sDemoSoCDesign] do
    match LambdaHDL.Check.checkDesign d with
    | .error err =>
      throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for {d.top}: {err}"
    | .ok () => pure ()
    IO.FS.writeFile (outDir / s!"{d.top}.fir") (LambdaHDL.Backend.FIRRTL.emitDesign d)
    IO.FS.writeFile (outDir / s!"{d.top}.sv")  (LambdaHDL.Backend.Verilog.emitDesign d)
  writeSMT2 (outDir / "GuardedFIFO8_bmc.smt2")   (LambdaHDL.Backend.SMT2.emitBMC fifo8Mod 16)
  writeSMT2 (outDir / "GuardedFIFO8_kind.smt2")  (LambdaHDL.Backend.SMT2.emitKInductionStep fifo8Mod 2)
  writeSMT2 (outDir / "GuardedFIFO16_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC fifo16Mod 16)
  writeSMT2 (outDir / "GuardedFIFO16_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep fifo16Mod 2)
  writeSMT2 (outDir / "SkidBuffer64_bmc.smt2")   (LambdaHDL.Backend.SMT2.emitBMC skid64Mod 16)
  writeSMT2 (outDir / "SkidBuffer64_kind.smt2")  (LambdaHDL.Backend.SMT2.emitKInductionStep skid64Mod 2)
  emitCovers fifo8Mod "GuardedFIFO8" 12
  emitCovers fifo16Mod "GuardedFIFO16" 20
  emitCovers skid64Mod "SkidBuffer64" 6
  IO.println s!"[lambda-hdl-gen] AutoPipeline partitioned CombMACChain -> {autoPipedMod.name} (latency={apLat} cycles, regs={autoPipedMod.regs.length})"

  -- Auto-generate C header for AXI4-Lite GPU CSRs (zero RTL/SW address drift!)
  IO.FS.writeFile (outDir / "gpu_soc_csr.h")
    (LambdaHDL.Protocols.AXI4Lite.emitCSRHeader "GPU_SOC_CSR_H" "GPU_CSR" LambdaHDL.Protocols.AXI4Lite.gpuSoCCSRs)

  -- Emit 11 Positive Z3 Formal Proofs (16-Cycle BMC + Unbounded k-Induction for ALL t >= 0!)
  writeSMT2 (outDir / "SkidBuffer32_bmc.smt2")       (LambdaHDL.Backend.SMT2.emitBMC skidMod 16)
  writeSMT2 (outDir / "SkidBuffer32_kind.smt2")      (LambdaHDL.Backend.SMT2.emitKInductionStep skidMod 2)
  writeSMT2 (outDir / "GuardedFIFO4_bmc.smt2")       (LambdaHDL.Backend.SMT2.emitBMC guardedFIFO4 16)
  writeSMT2 (outDir / "GuardedFIFO4_kind.smt2")      (LambdaHDL.Backend.SMT2.emitKInductionStep guardedFIFO4 2)
  writeSMT2 (outDir / "SplitToAXI4Bridge_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC axi4Mod 16)
  writeSMT2 (outDir / "SplitToAXI4Bridge_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep axi4Mod 1)
  writeSMT2 (outDir / "AXI4LiteCSR_bmc.smt2")        (LambdaHDL.Backend.SMT2.emitBMC axilMod 16)
  writeSMT2 (outDir / "AXI4LiteCSR_kind.smt2")       (LambdaHDL.Backend.SMT2.emitKInductionStep axilMod 1)
  writeSMT2 (outDir / "AXI4Mux4_bmc.smt2")           (LambdaHDL.Backend.SMT2.emitBMC mux4Mod 16)
  writeSMT2 (outDir / "AXI4Mux4_kind.smt2")          (LambdaHDL.Backend.SMT2.emitKInductionStep mux4Mod 1)
  writeSMT2 (outDir / "AXI4BurstDMA_bmc.smt2")       (LambdaHDL.Backend.SMT2.emitBMC burstMod 16)
  writeSMT2 (outDir / "AXI4BurstDMA_kind.smt2")      (LambdaHDL.Backend.SMT2.emitKInductionStep burstMod 1)
  writeSMT2 (outDir / "AsyncFIFO4_bmc.smt2")         (LambdaHDL.Backend.SMT2.emitBMC afifoMod 16)
  emitCovers skidMod "SkidBuffer32" 6
  emitCovers guardedFIFO4 "GuardedFIFO4" 8
  emitCovers burstMod "AXI4BurstDMA" 12
  emitCovers afifoMod "AsyncFIFO4" 12

  -- v0.14: AXIS, AXI4Crossbar2x2, UARTTx & SPIMaster Formal BMC + Unbounded k-Induction!
  let axisSkidMod  := LambdaHDL.Protocols.AXIS.axisSkid "AXISSkid32" 32
  let axisWidthMod := LambdaHDL.Protocols.AXIS.axisWidthUp32to64 "AXISWidthUp32to64"
  let xbar2x2Mod   := LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2 "AXI4Crossbar2x2" 32
  let uartMod      := LambdaHDL.Protocols.Peripherals.uartTx "UARTTx" 4
  let spiMod       := LambdaHDL.Protocols.Peripherals.spiMaster "SPIMaster" 2
  writeSMT2 (outDir / "AXISSkid32_bmc.smt2")         (LambdaHDL.Backend.SMT2.emitBMC axisSkidMod 16)
  writeSMT2 (outDir / "AXISSkid32_kind.smt2")        (LambdaHDL.Backend.SMT2.emitKInductionStep axisSkidMod 2)
  writeSMT2 (outDir / "AXISWidthUp32to64_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC axisWidthMod 16)
  writeSMT2 (outDir / "AXISWidthUp32to64_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep axisWidthMod 1)
  writeSMT2 (outDir / "AXI4Crossbar2x2_bmc.smt2")    (LambdaHDL.Backend.SMT2.emitBMC xbar2x2Mod 12)
  writeSMT2 (outDir / "AXI4Crossbar2x2_kind.smt2")   (LambdaHDL.Backend.SMT2.emitKInductionStep xbar2x2Mod 1)
  writeSMT2 (outDir / "UARTTx_bmc.smt2")             (LambdaHDL.Backend.SMT2.emitBMC uartMod 16)
  writeSMT2 (outDir / "UARTTx_kind.smt2")            (LambdaHDL.Backend.SMT2.emitKInductionStep uartMod 1)
  writeSMT2 (outDir / "SPIMaster_bmc.smt2")          (LambdaHDL.Backend.SMT2.emitBMC spiMod 16)
  writeSMT2 (outDir / "SPIMaster_kind.smt2")         (LambdaHDL.Backend.SMT2.emitKInductionStep spiMod 1)
  emitCovers axisSkidMod "AXISSkid32" 6
  emitCovers uartMod "UARTTx" 48
  emitCovers spiMod "SPIMaster" 40
  let buggyUart : HModule :=
    { uartMod with
      rules := uartMod.rules.map fun r =>
        if r.name == "rule_uart_shift" then { r with guard := .ref .bit "busy_r" } else r }
  writeSMT2 (outDir / "Mutant_UARTTx_bug_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC buggyUart 12)

  -- v0.15: SMT2 BRAM-Array BMC + HCover Reachability + Z3 Spacer IC3/PDR CHC + Lean<->SMT2 Oracles!
  let cacheMod := LambdaHDL.Protocols.Cache.directMappedCache16 "DirectMappedCache16"
  writeSMT2 (outDir / "DirectMappedCache16_bmc.smt2")        (LambdaHDL.Backend.SMT2.emitBMC cacheMod 12)
  writeSMT2 (outDir / "DirectMappedCache16_cover_hit.smt2")  (LambdaHDL.Backend.SMT2.emitCoverBMC cacheMod "cover_cache_hit" 10)
  writeSMT2 (outDir / "DirectMappedCache16_cover_miss.smt2") (LambdaHDL.Backend.SMT2.emitCoverBMC cacheMod "cover_cache_miss_refill" 10)
  coverFiles.modify (·.append #["DirectMappedCache16_cover_hit", "DirectMappedCache16_cover_miss"])
  let (cacheProof, probes) := CacheRefinement.proofHarness cacheMod
  writeSMT2 (outDir / "DirectMappedCache16_refine_base.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC cacheProof 1 probes)
  writeSMT2 (outDir / "DirectMappedCache16_refine_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitKInductionStep cacheProof 1 probes)
  let bypassStore := { cacheMod with rules := cacheMod.rules.map fun rule =>
    if rule.name == "rule_lookup_write" then
      { rule with updates := [RegUpdate.setReg "cache_fsm" (.bv 2) (.litBV 3#2)] }
    else rule }
  let (buggyCacheProof, buggyProbes) := CacheRefinement.proofHarness bypassStore
  writeSMT2 (outDir / "Mutant_CacheStoreWithoutWrite.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC buggyCacheProof 3 buggyProbes)

  -- Z3 Spacer (IC3/PDR) Automatic Unbounded Invariant Synthesis (sat = SAFE for ALL t >= 0!)
  writeSMT2 (outDir / "Spacer_SkidBuffer32_chc.smt2")  (LambdaHDL.Backend.SMT2.emitCHC skidMod)
  writeSMT2 (outDir / "Spacer_GuardedFIFO4_chc.smt2")  (LambdaHDL.Backend.SMT2.emitCHC guardedFIFO4)
  writeSMT2 (outDir / "Spacer_UARTTx_chc.smt2")        (LambdaHDL.Backend.SMT2.emitCHC uartMod)
  let buggySkidForChc : HModule :=
    { skidMod with
      rules := skidMod.rules.map fun r =>
        if r.name == "rule_capture_skid" then { r with guard := .litBit true } else r }
  writeSMT2 (outDir / "Mutant_Spacer_SkidBuffer32_bug_chc.smt2") (LambdaHDL.Backend.SMT2.emitCHC buggySkidForChc)

  -- Lean <-> SMT2 Differential Semantics Oracles (registers, wires, rules, syncBRAM, wStrb!)
  let fifoOutsForDiff  := runModule guardedFIFO4 fifoEnvs
  let cacheOutsForDiff := runModule cacheMod cacheEnvs
  let bmOutsForDiff    := runModule byteMaskBRAM256 bmEnvs
  writeSMT2 (outDir / "DiffOracle_GuardedFIFO4.smt2")
    (LambdaHDL.Backend.SMT2.emitTraceEquivCheck guardedFIFO4 fifoEnvs fifoOutsForDiff)
  writeSMT2 (outDir / "DiffOracle_DirectMappedCache16.smt2")
    (LambdaHDL.Backend.SMT2.emitTraceEquivCheck cacheMod cacheEnvs cacheOutsForDiff)
  writeSMT2 (outDir / "DiffOracle_ByteMaskBRAM256.smt2")
    (LambdaHDL.Backend.SMT2.emitTraceEquivCheck byteMaskBRAM256 bmEnvs bmOutsForDiff)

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
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_valid" v0 (by typed_submod_check),
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_data" d0 (by typed_submod_check),
        LambdaHDL.Builder.SubInputWire.bind skidMod "out_ready" r0 (by typed_submod_check)
      ]
      let u1 ← LambdaHDL.Builder.submodTyped "u_s1" skidMod [
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_valid" v1 (by typed_submod_check),
        LambdaHDL.Builder.SubInputWire.bind skidMod "in_data" d1 (by typed_submod_check),
        LambdaHDL.Builder.SubInputWire.bind skidMod "out_ready" r1 (by typed_submod_check)
      ]
      let ov0 := u0.out "out_valid" .bit (by typed_submod_check)
      let ov1 := u1.out "out_valid" .bit (by typed_submod_check)
      let ir0 := u0.out "in_ready" .bit (by typed_submod_check)
      let ir1 := u1.out "in_ready" .bit (by typed_submod_check)
      let anyV ← LambdaHDL.Builder.wire "any_valid" (ov0 ||| ov1)
      -- Joint hierarchical property: whenever either channel is backpressured (`!in_ready`), it MUST have valid data!
      LambdaHDL.Builder.assertProp "dual_skid_liveness"
        ((.bOr ir0 ov0) &&& (.bOr ir1 ov1))
        "DualSkidTop: stalled channel must hold valid output"
      LambdaHDL.Builder.coverProp "cover_both_channels_stalled" ((~~~ir0) &&& (~~~ir1))
        "Both skid buffers full at once (antecedent of dual_skid_liveness)"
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
  writeSMT2 (outDir / "DualSkidTop_hier_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitDesignBMC dualSkidDesign 8)
  writeSMT2 (outDir / "DualSkidTop_hier_kind.smt2") (LambdaHDL.Backend.SMT2.emitDesignKInductionStep dualSkidDesign 2)
  writeSMT2 (outDir / "DualSkidTop_cover_both_channels_stalled.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignCoverBMC dualSkidDesign "cover_both_channels_stalled" 6)
  coverFiles.modify (·.push "DualSkidTop_cover_both_channels_stalled")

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
      LambdaHDL.Builder.coverProp "cover_gate_latched_max" (lastV.val &&& HExpr.bvEq lastA.val (.litBV 15#8))
        "The largest legal address is latched"
      LambdaHDL.Builder.output "out_valid" lastV.val
      LambdaHDL.Builder.output "out_addr" lastA.val
  -- `ContractGate`'s guarantee stated over its interface (outputs), so a parent can use it.
  -- `gateIface` is the contract view used by the compositional query; `gateProof` adds wires
  -- named like the outputs so the flat BMC / k-induction prove that guarantee on the child itself.
  let gateGuarantee : HAssert :=
    { name := "out_addr_bounded"
      cond := (~~~(.ref .bit "out_valid")) ||| (.bvUlt (.ref (.bv 8) "out_addr") (.litBV 16#8))
      msg := "Guarantee: out_valid -> out_addr < 16" }
  let gateIface : HModule := { contractGate with asserts := contractGate.asserts.append [gateGuarantee] }
  let gateProof : HModule :=
    { gateIface with wires := gateIface.wires.append (contractGate.outputs.map fun o =>
        ({ name := o.name, ty := o.ty, expr := o.expr, domain := o.domain } : WireDecl)) }
  let contractWrapWith (child : HModule) (masked : Bool) : HModule :=
    LambdaHDL.Builder.buildModule "ContractWrap" do
      let en ← LambdaHDL.Builder.inputBit "en"
      let rawIdx ← LambdaHDL.Builder.inputBV "raw_idx" 8
      -- Mask input to [0..15] to discharge child `ContractGate`'s `HAssume`!
      let safeIdx ← LambdaHDL.Builder.wire "safe_idx" (if masked then rawIdx &&& .litBV 15#8 else rawIdx)
      let uG ← LambdaHDL.Builder.submod "u_gate" child [
        { portName := "req_valid", ty := .bit, expr := en },
        { portName := "req_addr", ty := .bv 8, expr := safeIdx }
      ]
      let gV := uG.out "out_valid" .bit
      let gA := uG.out "out_addr" (.bv 8)
      -- Parent state: the high-water mark of the addresses the gate has reported. Its bound
      -- follows only from the child's guarantee (out_valid -> out_addr < 16) plus induction.
      let maxA ← LambdaHDL.Builder.reg (ty := .bv 8) "max_addr_r" 0#8
      LambdaHDL.Builder.whenRule "rule_track_max" (gV &&& .bvUlt maxA.val gA) do
        LambdaHDL.Builder.assign maxA gA
      LambdaHDL.Builder.assertProp "max_addr_bounded" (.bvUlt maxA.val (.litBV 16#8))
        "Parent: the largest address seen from the gate stays < 16"
      LambdaHDL.Builder.coverProp "cover_max_addr_15" (HExpr.bvEq maxA.val (.litBV 15#8))
        "The high-water mark reaches the largest legal address"
      LambdaHDL.Builder.output "out_valid" gV
      LambdaHDL.Builder.output "out_addr"  gA
      LambdaHDL.Builder.output "max_addr"  maxA.val
  let contractWrap := contractWrapWith contractGate true
  let contractDesign : HDesign := { top := "ContractWrap", modules := [contractGate, contractWrap] }
  let contractCompDesign : HDesign :=
    { top := "ContractWrap", modules := [gateIface, contractWrapWith gateIface true] }
  match LambdaHDL.Check.checkDesign contractDesign with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for ContractWrap: {err}"
  | .ok () => pure ()
  IO.FS.writeFile (outDir / "ContractGate.fir") (LambdaHDL.Backend.FIRRTL.emitSingleModule contractGate)
  IO.FS.writeFile (outDir / "ContractGate.sv")  (LambdaHDL.Backend.Verilog.emitSingleModule contractGate)
  writeSMT2 (outDir / "ContractGate_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC gateProof 12)
  writeSMT2 (outDir / "ContractGate_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep gateProof 1)
  emitCovers gateProof "ContractGate" 6
  writeSMT2 (outDir / "ContractWrap_comp_base.smt2")
    (LambdaHDL.Backend.SMT2.emitCompositionalBMC contractCompDesign 4)
  writeSMT2 (outDir / "ContractWrap_comp_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitCompositionalKInduction contractCompDesign 1)
  writeSMT2 (outDir / "ContractWrap_cover_max_addr_15.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignCoverBMC contractDesign "cover_max_addr_15" 4)
  coverFiles.modify (·.push "ContractWrap_cover_max_addr_15")
  -- Without the child's guarantee the parent property is not provable (the guarantee is used).
  writeSMT2 (outDir / "Mutant_ContractWrap_noguarantee_comp_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitCompositionalKInduction contractDesign 1)
  -- Without the mask the parent violates the child's assumption (the obligation is checked).
  writeSMT2 (outDir / "Mutant_ContractWrap_unmasked_comp_base.smt2")
    (LambdaHDL.Backend.SMT2.emitCompositionalBMC
      { top := "ContractWrap", modules := [gateIface, contractWrapWith gateIface false] } 1)
  -- The child guarantee entails its assumption and must not exclude a violating trace.
  let requiresValid := LambdaHDL.Builder.buildModule "RequiresValid" do
    let valid ← LambdaHDL.Builder.inputBit "valid"
    LambdaHDL.Builder.assumeProp "valid_in" valid "Caller must supply valid"
    LambdaHDL.Builder.assertProp "valid_guarantee" valid "Valid on legal calls"
  let validWrapper (initial next : Bool) := LambdaHDL.Builder.buildModule "ValidWrapper" do
    let valid ← LambdaHDL.Builder.reg (ty := .bit) "valid_r" initial
    LambdaHDL.Builder.whenRule "advance" (.litBit true) do
      LambdaHDL.Builder.assign valid (.litBit next)
    let _ ← LambdaHDL.Builder.submodTyped "u_required" requiresValid [
      LambdaHDL.Builder.SubInputWire.bind requiresValid "valid" valid.val (by typed_submod_check)]
    pure ()
  let wrapperDesign (initial next : Bool) : HDesign :=
    { top := "ValidWrapper", modules := [requiresValid, validWrapper initial next] }
  writeSMT2 (outDir / "Mutant_ContractBreakNext_comp_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitCompositionalKInduction (wrapperDesign true false) 1)
  writeSMT2 (outDir / "Mutant_ContractBreakAtReset_comp_base.smt2")
    (LambdaHDL.Backend.SMT2.emitCompositionalBMC (wrapperDesign false true) 2)
  -- Non-vacuity mutant: dropping `HAssume` from `ContractGate` MUST fail (`sat`)!
  let noAssumeGate : HModule := { contractGate with assumes := [] }
  writeSMT2 (outDir / "Mutant_ContractGate_noassume_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC noAssumeGate 4)

  -- Emit 3 Positive Z3 Combinational Equivalence Checks (CEC: ALL 2^N inputs!)
  -- `stepModule_cseModule_eq_of_safeB` applies to this module: fail generation if it does not.
  if !LambdaHDL.CSEModule.cseModuleSafeB (vecMACCore 4) then
    throw <| IO.userError "[lambda-hdl-gen] VecMACCore violates the cseModule theorem hypotheses"
  let cseMod := LambdaHDL.DAG.cseModule (vecMACCore 4)
  match LambdaHDL.Check.checkModule cseMod with
  | .error e => throw <| IO.userError s!"[lambda-hdl-gen] DAG CSE check failed: {e}"
  | .ok () => pure ()
  writeSMT2 (outDir / "CEC_VecMACCore_cse.smt2")
    (LambdaHDL.Backend.SMT2.emitModuleEquivCEC "VecMACCore_vs_DAG_CSE" (vecMACCore 4) cseMod "dot_out")
  let arbIn : List PortDecl := [{ name := "req", ty := .bv 4 }, { name := "rr", ty := .bv 2 }]
  let arbE := rrArb4Expr (.ref (.bv 4) "req") (.ref (.bv 2) "rr")
  -- `opt` leaves `rrArb4Expr` itself unchanged, so CEC-ing it against `arbE.opt` would compare an
  -- expression with itself. Wrap it in identities and a constant-condition mux that `opt` must
  -- rewrite, and fail generation if it does not (otherwise the CEC below would be vacuous).
  let arbFodder : HExpr (.bv 2) :=
    .mux (.litBit true) (((arbE + .litBV 0#2) ^^^ .litBV 0#2) * .litBV 1#2) (arbE + .litBV 1#2)
  if LambdaHDL.DAG.structEq arbFodder arbFodder.opt then
    throw <| IO.userError "[lambda-hdl-gen] CEC_RRArb4_opt would be vacuous: opt did not rewrite the input"
  writeSMT2 (outDir / "CEC_RRArb4_opt.smt2")
    (LambdaHDL.Backend.SMT2.emitExprEquivCEC "RRArb4_vs_opt" arbIn arbFodder arbFodder.opt)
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
  writeSMT2 (outDir / "CEC_DeadWire_dce.smt2")
    (LambdaHDL.Backend.SMT2.emitModuleEquivCEC "DeadWireDemo_vs_DCE" deadWireMod dceCleaned "out")
  -- Non-vacuity for the DCE CEC: corrupting the one live wire MUST make it `sat`.
  let dceBroken : HModule :=
    { dceCleaned with
      wires := dceCleaned.wires.map fun w =>
        if w.name == "live_xor" then
          { name := w.name, ty := .bv 32, domain := w.domain,
            expr := (.ref (.bv 32) "x" &&& .ref (.bv 32) "y") }
        else w }
  writeSMT2 (outDir / "Mutant_CEC_DeadWire_dce.smt2")
    (LambdaHDL.Backend.SMT2.emitModuleEquivCEC "DeadWireDemo_vs_brokenDCE" deadWireMod dceBroken "out")
  -- Non-vacuity for the opt CEC: a wrong "optimized" expression MUST make it `sat`.
  writeSMT2 (outDir / "Mutant_CEC_RRArb4_opt.smt2")
    (LambdaHDL.Backend.SMT2.emitExprEquivCEC "RRArb4_vs_wrong_opt" arbIn arbFodder (arbE + .litBV 1#2))

  -- Emit 6 Non-Vacuity Mutant Bug-Rejection Checks (Z3 MUST return `sat`!) + Live CEX->VCD!
  let buggySkid : HModule :=
    { skidMod with
      rules := skidMod.rules.map fun r =>
        if r.name == "rule_capture_skid" then { r with guard := .litBit true } else r }
  let buggyDualDesign : HDesign := { top := "DualSkidTop", modules := [buggySkid, dualSkidTop] }
  writeSMT2 (outDir / "Mutant_DualSkidTop_hier_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignBMC buggyDualDesign 4)
  writeSMT2 (outDir / "Mutant_SkidBuffer32_bug_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMCWithModel buggySkid 4)
  let buggyAxi4 : HModule :=
    { axi4Mod with
      rules := axi4Mod.rules.map fun r =>
        if r.name == "rule_ar_clear" then { r with guard := .ref .bit "ar_valid_r" } else r }
  writeSMT2 (outDir / "Mutant_AXI4Bridge_bug_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC buggyAxi4 4)
  let buggyBurst : HModule :=
    { burstMod with
      rules := burstMod.rules.map fun r =>
        if r.name == "rule_ar_handshake" then { r with guard := .ref .bit "ar_valid_r" } else r }
  writeSMT2 (outDir / "Mutant_AXI4BurstDMA_bug_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC buggyBurst 4)
  writeSMT2 (outDir / "Mutant_CEC_bug.smt2")
    (LambdaHDL.Backend.SMT2.emitExprEquivCEC "CEC_1bit_bug" arbIn arbE (arbE ^^^ .litBV 1#2))

  -- Also exercise Z3 CEX -> VCD dumper on a synthetic sat trace (and live z3 run in Makefile!)
  let sampleZ3 := "sat\n((in_valid_t0 true) (out_ready_t0 false) (skid_valid_t0 false) (skid_valid_t1 true) (_assert_no_skid_when_out_empty_t1 false))"
  IO.FS.writeFile (outDir / "SkidBuffer32_bug_cex_sample.vcd")
    (LambdaHDL.Sim.SMTVCD.z3ModelToVCD buggySkid 2 sampleZ3)

  -- === Mandatory Adversarial Soundness & Semantics Regressions ===
  -- 1. DAG cseModule topological wire-ordering regression (`a=false; p=!a; q=!p; r=!q` -> `r=true`)
  let cseChainMod : HModule :=
    LambdaHDL.Builder.buildModule "CSEChainProbe" do
      let a ← LambdaHDL.Builder.inputBit "a"
      let p ← LambdaHDL.Builder.wire "p" (~~~a)
      let q ← LambdaHDL.Builder.wire "q" (~~~p)
      let r ← LambdaHDL.Builder.wire "r" (~~~q)
      LambdaHDL.Builder.output "out" r
  let cseChainOpt := LambdaHDL.DAG.cseModule cseChainMod
  match LambdaHDL.Check.checkModule cseChainOpt with
  | .error e => throw <| IO.userError s!"[lambda-hdl-gen] CSEChainProbe check failed: {e}"
  | .ok () => pure ()
  let (_, cseOrigOut) := stepModule 2 (fun _ => none) cseChainMod (initModState 2 (fun _ => none) cseChainMod) (HEnv.empty.setBit "a" false)
  let (_, cseOptOut)  := stepModule 2 (fun _ => none) cseChainOpt (initModState 2 (fun _ => none) cseChainOpt) (HEnv.empty.setBit "a" false)
  if cseOrigOut.lookup .bit "out" != true || cseOptOut.lookup .bit "out" != true then
    throw <| IO.userError "[lambda-hdl-gen] DAG cseModule topological wire ordering regression FAILED!"

  -- 2. DCE preserves cover-only wires
  let dceCovMod : HModule :=
    LambdaHDL.Builder.buildModule "DCECoverProbe" do
      let x ← LambdaHDL.Builder.inputBit "x"
      let covW ← LambdaHDL.Builder.wire "cov_only" (~~~x)
      LambdaHDL.Builder.coverProp "cov_hit" covW "cover uses wire"
      LambdaHDL.Builder.output "y" x
  let dceCovCleaned := LambdaHDL.DCE.dceModule dceCovMod
  if !(dceCovCleaned.wires.any (·.name == "cov_only")) then
    throw <| IO.userError "[lambda-hdl-gen] DCE dropped cover-only wire!"

  -- 3. Check.lean rejects forward wire reference AND recursive submodule instantiation
  let fwdWireMod : HModule :=
    { name := "FwdWireBad",
      inputs := [{ name := "a", ty := .bit }],
      wires := [{ name := "p", ty := .bit, expr := .ref .bit "q" },
                { name := "q", ty := .bit, expr := .ref .bit "a" }],
      outputs := [{ name := "y", ty := .bit, expr := .ref .bit "p" }] }
  match LambdaHDL.Check.checkModule fwdWireMod with
  | .ok () => throw <| IO.userError "[lambda-hdl-gen] Check.lean failed to reject forward wire reference!"
  | .error _ => pure ()
  let recSubMod : HModule :=
    { name := "RecBad", inputs := [], outputs := [],
      submods := [{ instName := "u_self", moduleName := "RecBad", inWires := [], outPorts := [] }] }
  match LambdaHDL.Check.checkDesign { top := "RecBad", modules := [recSubMod] } with
  | .ok () => throw <| IO.userError "[lambda-hdl-gen] Check.lean failed to reject recursive submodule!"
  | .error _ => pure ()

  -- 4. SMT2 Writable-Initialized-RAM k-Induction Soundness Regression (MUST return sat!)
  let writableInitRamMod : HModule :=
    LambdaHDL.Builder.buildModule "WritableInitRAMProbe" do
      let flag ← LambdaHDL.Builder.reg (ty := .bit) "flag_r" false
      let rdata ← LambdaHDL.Builder.memBRAM "ram" 2 8 (.litBV 0#2) (.litBit true) (.litBV 0#2) (.litBV 0#8) (.litBit true)
      -- Override initData on writable RAM: mem[0] = 7, written with 0 every cycle -> flag becomes true at cycle 2!
      modify fun s =>
        { s with mems := s.mems.map fun mem =>
            if mem.name == "ram" then { mem with initData := #[7, 0, 0, 0] } else mem }
      LambdaHDL.Builder.alwaysRule "set_flag" do
        LambdaHDL.Builder.assign flag (HExpr.bvEq rdata (.litBV 0#8))
      LambdaHDL.Builder.assertProp "not_flag" (~~~flag.val) "Flag must never become true (FALSE at cycle 2!)"
      LambdaHDL.Builder.output "out" flag.val
  writeSMT2 (outDir / "Mutant_WritableInitRAM_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitKInductionStep writableInitRamMod 1)

  -- 5. SMT2 Prefix-Scoped BMC Assumption Erasure Regression (cycle-0 fail + cycle-1 impossible assume -> MUST return sat!)
  let bmcPrefixEraseMod : HModule :=
    LambdaHDL.Builder.buildModule "BMCPrefixEraseProbe" do
      let cyc1 ← LambdaHDL.Builder.reg (ty := .bit) "cyc1_r" false
      LambdaHDL.Builder.alwaysRule "adv" do
        LambdaHDL.Builder.assign cyc1 (.litBit true)
      LambdaHDL.Builder.assumeProp "impossible_at_t1" (~~~cyc1.val) "Becomes false at cycle 1"
      LambdaHDL.Builder.assertProp "false_at_t0" (.litBit false) "Immediately false at cycle 0!"
      LambdaHDL.Builder.output "out" cyc1.val
  writeSMT2 (outDir / "Mutant_BMCPrefixErase_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC bmcPrefixEraseMod 2)

  -- 6. SMT2 Hierarchical Child-Assume Circularity Regression (parent drives p=false, child assumes p -> MUST return sat!)
  let hierChildMod : HModule :=
    LambdaHDL.Builder.buildModule "HierChildReq" do
      let p ← LambdaHDL.Builder.inputBit "p"
      LambdaHDL.Builder.assumeProp "req_p" p "Caller must drive p=1"
      LambdaHDL.Builder.assertProp "guar_p" p "Guarantee p=1"
      LambdaHDL.Builder.output "q" p
  let hierParentBad : HModule :=
    LambdaHDL.Builder.buildModule "HierParentBad" do
      let u ← LambdaHDL.Builder.submodTyped "u_c" hierChildMod [
        LambdaHDL.Builder.SubInputWire.bind hierChildMod "p" (.litBit false) (by typed_submod_check)
      ]
      LambdaHDL.Builder.assertProp "always_bad" (.litBit false) "Must fail!"
      LambdaHDL.Builder.output "y" (u.out "q" .bit (by typed_submod_check))
  writeSMT2 (outDir / "Mutant_HierChildAssume_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignBMC { top := "HierParentBad", modules := [hierChildMod, hierParentBad] } 2)

  -- 7. SMT2 Bitvector Shift/Slice/VecMod Edge-Case Differential Oracle (MUST return unsat!)
  let bvVecEdgeMod : HModule :=
    LambdaHDL.Builder.buildModule "BVVecEdgeProbe" do
      let a ← LambdaHDL.Builder.inputBV "a" 2
      let sh ← LambdaHDL.Builder.inputBV "sh" 3
      let wide ← LambdaHDL.Builder.inputBV "w" 4
      let ix ← LambdaHDL.Builder.inputBV "ix" 3
      let v := HExpr.vecLit (n := 3) (el := .bv 8) fun i =>
        match i.val with | 0 => .litBV 0x11#8 | 1 => .litBV 0x22#8 | _ => .litBV 0x33#8
      LambdaHDL.Builder.output "shl_out"   (HExpr.bvShl a sh)
      LambdaHDL.Builder.output "slice_out" (HExpr.bvSlice wide 3 3)
      LambdaHDL.Builder.output "vec_out"   (HExpr.vecIdx (by omega) v ix)
  let edgeInvs : List HEnv := [
    HEnv.empty |>.setBV "a" 1#2 |>.setBV "sh" 4#3 |>.setBV "w" 0b1000#4 |>.setBV "ix" 3#3,
    HEnv.empty |>.setBV "a" 3#2 |>.setBV "sh" 1#3 |>.setBV "w" 0b1101#4 |>.setBV "ix" 5#3
  ]
  let edgeOuts := runModule bvVecEdgeMod edgeInvs
  writeSMT2 (outDir / "DiffOracle_BVVecEdge.smt2")
    (LambdaHDL.Backend.SMT2.emitTraceEquivCheck bvVecEdgeMod edgeInvs edgeOuts)

  -- 8. Stateless CHC Spacer Regression (MUST return sat with zero stderr/errors!)
  let statelessChcMod : HModule :=
    LambdaHDL.Builder.buildModule "StatelessCHCProbe" do
      let x ← LambdaHDL.Builder.inputBit "x"
      LambdaHDL.Builder.assertProp "taut" (x ||| ~~~x) "Tautology"
      LambdaHDL.Builder.output "y" x
  writeSMT2 (outDir / "Spacer_Stateless_chc.smt2")
    (LambdaHDL.Backend.SMT2.emitCHC statelessChcMod)

  -- 9. CppSim WideBV sext(65->70), wide shift, & 128-bit BRAM regression
  let wideProbeMod : HModule :=
    LambdaHDL.Builder.buildModule "WideProbe" do
      let x65 ← LambdaHDL.Builder.inputBV "x65" 65
      let sh70 ← LambdaHDL.Builder.inputBV "sh70" 70
      let wEn ← LambdaHDL.Builder.inputBit "w_en"
      let wData ← LambdaHDL.Builder.inputBV "w_data" 128
      let rd128 ← LambdaHDL.Builder.memBRAM "wide_ram" 2 128 (.litBV 0#2) wEn (.litBV 0#2) wData (.litBit true)
      LambdaHDL.Builder.output "sext70" (HExpr.bvSext x65 70)
      LambdaHDL.Builder.output "shl70"  (HExpr.bvShl (HExpr.bvZext x65 70) sh70)
      LambdaHDL.Builder.output "ram_rd" rd128
  IO.FS.writeFile (outDir / "Sim_WideProbe.hpp")
    (LambdaHDL.Backend.CppSim.emitDesign { top := "WideProbe", modules := [wideProbeMod] })

  -- 10. Formal UNBOUNDED Dual-Clock `AsyncFIFO4DualClk` Queue-Refinement under arbitrary symbolic `tick_wr`/`tick_rd` interleavings!
  let ulxOuts := runDesign LambdaHDL.Examples.ULX3STop.ulx3sDemoSoCDesign (List.replicate 20 HEnv.empty)
  let ulxLastLed := ((ulxOuts.getLastD HEnv.empty).lookup (.bv 8) "led").toNat
  -- Expect led[7:4]=0xA (low nibble of 0xCAFE005A), led[2]=1 (cache hit), led[1]=1 (BIST pass) -> (ulxLastLed & 0xF6) == 0xA6!
  if (ulxLastLed &&& 0xF6) != 0xA6 then
    throw <| IO.userError s!"[lambda-hdl-gen] ULX3SDemoSoC on-board BIST FAILED: led=0x{Nat.toDigits 16 ulxLastLed |> String.ofList}, expected (led & 0xF6) == 0xA6!"
  IO.println s!"[lambda-hdl-gen] [ULX3S BIST PASS] ULX3SDemoSoC verified DirectMappedCache16 write->hit readback 0xCAFE005A (led=0x{Nat.toDigits 16 ulxLastLed |> String.ofList})"
  -- Wide wire-DAG typed-submodule stress regression (kernel-checked `submodTyped` on a 2143-wire child)
  let mulD := LambdaHDL.Examples.WideMulPipe.mulPipeTop32Design
  match LambdaHDL.Check.checkDesign mulD with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for MulPipeTop32: {err}"
  | .ok () => pure ()
  if LambdaHDL.Examples.WideMulPipe.mulPipe32.wires.length < 2000 then
    throw <| IO.userError "[lambda-hdl-gen] MulPipe32 stress child unexpectedly small (< 2000 wires)!"
  match LambdaHDL.Examples.WideMulPipe.selfTest with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] {err}"
  | .ok () => IO.println s!"[lambda-hdl-gen] [WIDE TYPED SUBMOD PASS] MulPipeTop32 ({LambdaHDL.Examples.WideMulPipe.mulPipe32.wires.length}-wire child, kernel-checked ports) computes x*y after {LambdaHDL.Examples.WideMulPipe.mulPipeLatency 32} cycles"
  IO.FS.writeFile (outDir / "MulPipeTop32.fir") (LambdaHDL.Backend.FIRRTL.emitDesign mulD)
  IO.FS.writeFile (outDir / "MulPipeTop32.sv")  (LambdaHDL.Backend.Verilog.emitDesign mulD)
  -- Xilinx UltraScale+ primitives (URAM288 / RAMB36E2 / DSP48E2 / HBM IP) + CDC-aware XDC timing
  let xSpecs := LambdaHDL.Protocols.Xilinx.unisimSpecs ++ [LambdaHDL.Examples.XilinxUltraScale.hbmDemoSpec]
  for d in LambdaHDL.Examples.XilinxUltraScale.designs do
    match LambdaHDL.Check.checkDesign d with
    | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for {d.top}: {err}"
    | .ok () => pure ()
    for m in d.modules do
      match LambdaHDL.Protocols.Xilinx.checkPrimInstances xSpecs m with
      | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Xilinx primitive check FAILED: {err}"
      | .ok () => pure ()
    IO.FS.writeFile (outDir / s!"{d.top}.fir") (LambdaHDL.Backend.FIRRTL.emitDesign d)
    IO.FS.writeFile (outDir / s!"{d.top}.sv")  (LambdaHDL.Backend.Verilog.emitDesign d)
  -- Non-vacuity: an instance with a dropped pin / a widened pin MUST be rejected
  let uramM := LambdaHDL.Examples.XilinxUltraScale.uramScratchpad
  let mutBBs := uramM.blackboxes.map fun bb => { bb with inWires := bb.inWires.drop 1 }
  match LambdaHDL.Protocols.Xilinx.checkPrimInstances xSpecs { uramM with blackboxes := mutBBs } with
  | .ok () => throw <| IO.userError "[lambda-hdl-gen] Xilinx primitive checker FAILED to reject an undriven URAM288 pin!"
  | .error err => IO.println s!"[lambda-hdl-gen] [XILINX PRIM NEG PASS] {err}"
  for (stem, xdc) in LambdaHDL.Examples.XilinxUltraScale.xdcFiles do
    IO.FS.writeFile (outDir / s!"{stem}.xdc") xdc
  IO.FS.writeFile (outDir / "xilinx_prims.txt")
    (String.join (LambdaHDL.Protocols.Xilinx.unisimSpecs.map LambdaHDL.Protocols.Xilinx.PrimSpec.pinListText))
  IO.FS.writeFile (outDir / "hbm_0_stub.v") LambdaHDL.Examples.XilinxUltraScale.hbmDemoSpec.emitStubVerilog
  let asyncRefMod := LambdaHDL.Examples.AsyncFIFORefinement.proofHarness
    (LambdaHDL.Protocols.AsyncFIFO.asyncFIFO4DualClk "AsyncFIFO4DualClk" 32) 32
  match LambdaHDL.Check.checkModule asyncRefMod with
  | .error e => throw <| IO.userError s!"[lambda-hdl-gen] AsyncFIFO4DualClk refinement harness check failed: {e}"
  | .ok () => pure ()
  writeSMT2 (outDir / "AsyncFIFO4DualClk_queue_base.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC asyncRefMod 4)
  writeSMT2 (outDir / "AsyncFIFO4DualClk_queue_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitKInductionStep asyncRefMod 1)
  writeSMT2 (outDir / "AsyncFIFO4DualClk_cover_2pops.smt2")
    (LambdaHDL.Backend.SMT2.emitCoverBMC asyncRefMod "cover_async_two_pops" 14)
  coverFiles.modify (·.push "AsyncFIFO4DualClk_cover_2pops")
  writeSMT2 (outDir / "Mutant_AsyncFIFO_DupRead_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitBMC (LambdaHDL.Examples.AsyncFIFORefinement.dupReadBugMutant 32) 10)

  -- 11. Tiny Tapeout sky130 ASIC top (`tt_um_lambdahdl_uart_fifo`): SV + hierarchical BMC/k-ind
  --     + Lean golden trace (cycle-exact reference for the cocotb test in `tt/test`)
  let ttD := LambdaHDL.Examples.TinyTapeout.ttDesign
  match LambdaHDL.Check.checkDesign ttD with
  | .error err => throw <| IO.userError s!"[lambda-hdl-gen] Static check FAILED for {ttD.top}: {err}"
  | .ok () => pure ()
  IO.FS.writeFile (outDir / s!"{ttD.top}.sv") (LambdaHDL.Backend.Verilog.emitDesign ttD)
  writeSMT2 (outDir / s!"{ttD.top}_hier_bmc.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignBMC ttD 24)
  writeSMT2 (outDir / s!"{ttD.top}_hier_kind.smt2")
    (LambdaHDL.Backend.SMT2.emitDesignKInductionStep ttD 2)
  let ttTrace := LambdaHDL.Examples.TinyTapeout.ttGoldenTrace
  let hex2 (n : Nat) : String :=
    let s := String.ofList (Nat.toDigits 16 n)
    if s.length < 2 then "0" ++ s else s
  let ttLines := ttTrace.map fun (ui, uio, uo, uioOut, uioOe) =>
    s!"{hex2 ui} {hex2 uio} {hex2 uo} {hex2 uioOut} {hex2 uioOe}"
  IO.FS.writeFile (outDir / s!"{ttD.top}_golden.txt")
    ("# ui_in uio_in uo_out uio_out uio_oe (hex), one line per clk cycle after rst_n release\n"
      ++ String.intercalate "\n" ttLines ++ "\n")
  let ttTx := ttTrace.map fun (_, _, uo, _, _) => uo % 2 == 1
  let ttDecoded := LambdaHDL.Examples.TinyTapeout.decodeUart ttTx LambdaHDL.Examples.TinyTapeout.ttClksPerBit
  let ttLastUo := (ttTrace.getLastD (0, 0, 0, 0, 0)).2.2.1
  if ttDecoded != LambdaHDL.Examples.TinyTapeout.ttExpectedTx || ttLastUo != 0x89 then
    throw <| IO.userError s!"[lambda-hdl-gen] {ttD.top} Lean golden self-check FAILED: decoded UART bytes {ttDecoded}, final uo_out={ttLastUo} (expected {LambdaHDL.Examples.TinyTapeout.ttExpectedTx}, 0x89 = overflow|empty|tx idle high)"
  IO.println s!"[lambda-hdl-gen] [TT GOLDEN PASS] {ttD.top}: Lean UART decode {ttDecoded} over {ttTrace.length} cycles, overflow flagged"

  -- 12. Functional (transaction-level) AXI proofs: BMC + k-induction + covers + mutants
  for (base, harness, bmcDepth, coverDepth) in [
      ("SplitToAXI4Bridge", AXIFunctional.bridgeHarness, 12, 10),
      ("AXI4LiteCSR", AXIFunctional.csrHarness, 12, 8),
      ("AXI4Mux4", AXIFunctional.mux4Harness, 8, 8),
      ("AXISWidthUp32to64", AXIFunctional.widthUpHarness, 12, 8),
      ("AXI4Crossbar2x2", AXIFunctional.crossbarHarness, 6, 8)] do
    match LambdaHDL.Check.checkModule harness with
    | .error e => throw <| IO.userError s!"[lambda-hdl-gen] {base} functional harness check failed: {e}"
    | .ok () => pure ()
    writeSMT2 (outDir / s!"{base}_func_bmc.smt2")  (LambdaHDL.Backend.SMT2.emitBMC harness bmcDepth)
    writeSMT2 (outDir / s!"{base}_func_kind.smt2") (LambdaHDL.Backend.SMT2.emitKInductionStep harness 1)
    emitCovers harness s!"{base}_func" coverDepth
  for (name, mutant, depth) in [
      ("Mutant_SplitToAXI4Bridge_earlywlast_bmc", AXIFunctional.bridgeEarlyWLastMutant, 8),
      ("Mutant_AXI4LiteCSR_lostwrite_bmc", AXIFunctional.csrLostWriteMutant, 6),
      ("Mutant_AXI4Mux4_wrongid_bmc", AXIFunctional.mux4WrongIdMutant, 6),
      ("Mutant_AXISWidthUp32to64_swap_bmc", AXIFunctional.widthUpSwapMutant, 6),
      ("Mutant_AXI4Crossbar2x2_droppedresp_bmc", AXIFunctional.crossbarNoRespArbMutant, 8)] do
    writeSMT2 (outDir / s!"{name}.smt2") (LambdaHDL.Backend.SMT2.emitBMC mutant depth)
  let covers ← coverFiles.get
  IO.FS.writeFile (outDir / "covers.list") (String.intercalate "\n" covers.toList ++ "\n")
  IO.println s!"[lambda-hdl-gen] {covers.size} HCover reachability scripts listed in gen/covers.list"

  IO.println "[lambda-hdl-gen] Generated golden_vectors.h + GuardedFIFO4.vcd + gpu_soc_csr.h + fail-closed SMT2 suite."
  IO.println (LambdaHDL.Estimate.reportPPA mux4Mod 4)
  IO.println (LambdaHDL.Schedule.reportSchedule mux4Mod)

  -- Backend bug regression suite (`make regress` consumes gen/regress/)
  LambdaHDL.Regress.runRegressions outDir
