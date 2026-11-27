import LambdaHDL
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.Verilog
import LambdaHDL.Examples.Showcase

/-!
# LambdaHDL Hardware Generator & Reference Oracle (`lambda-hdl-gen`)

Emits:
1. FIRRTL 4.0 circuits (`gen/<Design>.fir`) for CIRCT `firtool`
2. Direct hierarchical SystemVerilog (`gen/<Design>.sv`)
3. Exact Lean-evaluated golden C++ test vectors (`gen/golden_vectors.h`)
   produced by `LambdaHDL.runDesign`, so Verilator verifies every cycle bit-for-bit
   against Lean's formal denotational semantics!
-/

open LambdaHDL LambdaHDL.Examples

private def mkVec4 (v0 v1 v2 v3 : Nat) : Fin 4 → BitVec 32 := fun i =>
  match i.val with
  | 0 => BitVec.ofNat 32 v0
  | 1 => BitVec.ofNat 32 v1
  | 2 => BitVec.ofNat 32 v2
  | _ => BitVec.ofNat 32 v3

/-- Generate golden reference C++ header for Verilator bit-for-bit verification. -/
private def buildGoldenHeader : String :=
  -- 1. PipelinedMAC4 test sequence (10 cycles including negative/ReLU cases)
  let macInputsRaw : List (UInt32 × UInt32 × UInt32) := [
    (3, 4, 5),            -- 3*4+5 = 17 -> ReLU 17 -> 17 + 4 = 21
    (10, 20, 30),         -- 230 -> 230 + 57 = 287
    (0xFFFFFFFE, 1, 0),   -- -2 * 1 + 0 = -2 -> ReLU 0 -> 0
    (100, 50, 0xFFFFFCE0),-- 5000 - 800 = 4200 -> 4200 + 1050 = 5250
    (7, 8, 9),            -- 65 -> 65 + 16 = 81
    (0, 0, 0xFFFFFFFF),   -- -1 -> ReLU 0 -> 0
    (123, 456, 789),      -- 56877 -> 56877 + 14219 = 71096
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

  -- 2. GuardedFIFO4 test sequence (push to full, overflow attempt, simultaneous push+pop, drain, underflow attempt)
  let fifoInputsRaw : List (Bool × UInt32 × Bool) := [
    (true,  0x11111111, false), -- push #1 (occ 0->1)
    (true,  0x22222222, false), -- push #2 (occ 1->2)
    (true,  0x33333333, false), -- push #3 (occ 2->3)
    (true,  0x44444444, false), -- push #4 (occ 3->4, now full)
    (true,  0xDEADBEEF, false), -- full: push ignored! (occ 4->4)
    (true,  0x55555555, true),  -- full: enq_ready=0 so only pop fires! (occ 4->3)
    (true,  0x55555555, true),  -- not full & not empty: simultaneous push+pop! (occ 3->3)
    (false, 0,          true),  -- pop (occ 3->2)
    (false, 0,          true),  -- pop (occ 2->1)
    (false, 0,          true),  -- pop (occ 1->0)
    (false, 0,          true),  -- empty: pop ignored! (occ 0->0)
    (true,  0xCAFEBABE, false), -- push after empty (occ 0->1)
    (false, 0,          true)   -- pop 0xCAFEBABE (occ 1->0)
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

  -- 3. SyncBRAM256 test sequence (write several addresses, then read back with 1-cycle sync latency)
  --    Note: avoid same-cycle same-address read-during-write so undefined/old match identically.
  let bramInputsRaw : List (UInt32 × Bool × UInt32 × UInt32) := [
    (0,   true,  10,  0x10101010), -- write addr 10
    (0,   true,  42,  0x42424242), -- write addr 42
    (0,   true,  255, 0xFF00AA55), -- write addr 255
    (10,  false, 0,   0),          -- issue read addr 10 -> r_data valid next cycle
    (42,  false, 0,   0),          -- r_data = 0x10101010, issue read addr 42
    (255, true,  10,  0x99887766), -- r_data = 0x42424242, issue read addr 255, overwrite addr 10
    (10,  false, 0,   0),          -- r_data = 0xFF00AA55, issue read addr 10
    (0,   false, 0,   0)           -- r_data = 0x99887766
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

  -- 4. DualCoreTop test sequence (hierarchical dual Vec4 MAC cores)
  let dualInputsRaw : List ((List Nat) × (List Nat) × (List Nat) × (List Nat) × Bool × Bool) := [
    ([1, 2, 3, 4],     [5, 6, 7, 8],   [2, 2, 2, 2],   [10, 20, 30, 40], true,  false),
    ([10, 0, 5, 1],    [3, 9, 2, 7],   [1, 1, 1, 1],   [100, 200, 300, 400], true, false),
    ([4, 4, 4, 4],     [1, 2, 3, 4],   [3, 5, 7, 9],   [2, 2, 2, 2],     false, false), -- hold
    ([9, 8, 7, 6],     [1, 1, 1, 1],   [5, 5, 5, 5],   [4, 4, 4, 4],     true,  true),  -- clear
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

  String.intercalate "\n" [
    "// Auto-generated by LambdaHDL (`lambda-hdl-gen`) from Lean's exact executable semantics (`LambdaHDL.runDesign`).",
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
    ""
  ]

def main : IO Unit := do
  let outDir : System.FilePath := "gen"
  IO.FS.createDirAll outDir

  let designs : List HDesign := [
    pipelinedMAC4Design,
    guardedFIFO4Design,
    syncBRAM256Design,
    dualCoreTopDesign
  ]

  for d in designs do
    let firPath := outDir / s!"{d.top}.fir"
    let svPath  := outDir / s!"{d.top}.sv"
    let firText := LambdaHDL.Backend.FIRRTL.emitDesign d
    let svText  := LambdaHDL.Backend.Verilog.emitDesign d
    IO.FS.writeFile firPath firText
    IO.FS.writeFile svPath svText
    IO.println s!"[lambda-hdl-gen] Generated {firPath} and {svPath} ({d.modules.length} module(s))"

  let goldenPath := outDir / "golden_vectors.h"
  IO.FS.writeFile goldenPath buildGoldenHeader
  IO.println s!"[lambda-hdl-gen] Generated Lean reference oracle vectors -> {goldenPath}"
