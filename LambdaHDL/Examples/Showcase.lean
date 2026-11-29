import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Pipeline

/-!
# LambdaHDL v0.1 Showcase Designs (`LambdaHDL.Examples.Showcase`)

Four end-to-end formally verified hardware designs demonstrating every capability of `LambdaHDL`:
1. `PipelinedMAC4` — 4-stage pipelined 32-bit MAC + ReLU + post-scale built via
   `LambdaHDL.Pipeline.buildPipe4Module` (with machine-checked `Pipe4Spec` refinement theorem!).
2. `GuardedFIFO4` — Bluespec-style Guarded Atomic Rule bounded FIFO over `Vec 4 (bv 32)`
   with `push`, `pop`, and simultaneous `push+pop` rules.
3. `SyncBRAM256` — Explicit `MemKind.syncBRAM` (256 × 32-bit) that infers real Xilinx
   `RAMB18E1` Block RAM in Yosys `synth_xilinx -family xc7`.
4. `VecMACCore` + `DualCoreTop` — Parameterized `Vec 4 (bv 32)` tile MAC engine
   instantiated hierarchically TWICE (`u_core0`, `u_core1`) in `DualCoreTop`.
-/

namespace LambdaHDL.Examples

open LambdaHDL HExpr

/-! ## 1. `PipelinedMAC4` (4-Stage Pipelined 32-bit MAC + ReLU + Scale) -/

/-- Pure 4-stage mathematical specification for `PipelinedMAC4`. -/
def pipelinedMAC4Spec :
    LambdaHDL.Pipeline.Pipe4Spec
      (BitVec 32 × BitVec 32 × BitVec 32)
      (BitVec 64)
      (BitVec 32)
      (BitVec 32)
      (BitVec 32) where
  f0    := fun (a, b, c) => c ++ (a * b)
  f1    := fun s0 => BitVec.extractLsb' 0 32 s0 + BitVec.extractLsb' 32 32 s0
  f2    := fun s1 => if BitVec.slt s1 0#32 then 0#32 else s1
  f3    := fun s2 => s2 + (s2 >>> 2)
  init0 := 0#64
  init1 := 0#32
  init2 := 0#32

/-- Machine-checked refinement theorem for `PipelinedMAC4`:
    at every cycle `t + 3`, output equals exact unpipelined MAC+ReLU+Scale of inputs at cycle `t`. -/
theorem pipelinedMAC4_refines_spec
    (xs : Nat → BitVec 32 × BitVec 32 × BitVec 32) (t : Nat) :
    (pipelinedMAC4Spec.run xs (t + 3)).2 =
      pipelinedMAC4Spec.f3 (pipelinedMAC4Spec.f2
        (pipelinedMAC4Spec.f1 (pipelinedMAC4Spec.f0 (xs t)))) :=
  LambdaHDL.Pipeline.pipe4_refines_spec pipelinedMAC4Spec xs t

/-- Synthesizable 4-stage pipelined 32-bit MAC module built with `buildPipe4Module`. -/
def pipelinedMAC4 : HModule :=
  let a  := bvRef 32 "a"
  let b  := bvRef 32 "b"
  let c  := bvRef 32 "c"
  let s0 := bvRef 64 "s0"
  let s1 := bvRef 32 "s1"
  let s2 := bvRef 32 "s2"
  LambdaHDL.Pipeline.buildPipe4Module
    "PipelinedMAC4"
    [ { name := "a", ty := .bv 32 },
      { name := "b", ty := .bv 32 },
      { name := "c", ty := .bv 32 } ]
    (.bv 64) (.bv 32) (.bv 32) (.bv 32)
    (c ++ (a * b))
    (.bvSlice s0 0 32 + .bvSlice s0 32 32)
    (.mux (.bvSlt s1 (.litBV (0#32))) (.litBV (0#32)) s1)
    (s2 + HExpr.bvShr s2 (.litBV (2#3)))

def pipelinedMAC4Design : HDesign :=
  { top := "PipelinedMAC4", modules := [pipelinedMAC4] }

/-! ## 2. `GuardedFIFO4` (Bluespec-Style Guarded Atomic Rule Bounded FIFO) -/

/-- 4-entry 32-bit FIFO built over `Vec 4 (bv 32)` and Guarded Atomic Rules (`push`, `pop`, `push_pop`). -/
def guardedFIFO4 : HModule :=
  let enqValid := bitRef "enq_valid"
  let enqData  := bvRef 32 "enq_data"
  let deqReady := bitRef "deq_ready"
  let buf      := vecRef 4 (.bv 32) "buf"
  let rptr     := bvRef 2 "rptr"
  let wptr     := bvRef 2 "wptr"
  let count    := bvRef 3 "count"
  let notFull  := bitRef "not_full"
  let notEmpty := bitRef "not_empty"
  let doEnq    := bitRef "do_enq"
  let doDeq    := bitRef "do_deq"
  { name    := "GuardedFIFO4"
    inputs  := [
      { name := "enq_valid", ty := .bit },
      { name := "enq_data",  ty := .bv 32 },
      { name := "deq_ready", ty := .bit }
    ]
    wires   := [
      { name := "not_full",  ty := .bit, expr := .bvUlt count (.litBV (4#3)) },
      { name := "not_empty", ty := .bit, expr := ~~~(count === .litBV (0#3)) },
      { name := "do_enq",    ty := .bit, expr := enqValid &&& notFull },
      { name := "do_deq",    ty := .bit, expr := deqReady &&& notEmpty }
    ]
    regs    := [
      { name := "buf",   ty := .vec 4 (.bv 32), init := (HType.vec 4 (.bv 32)).zero },
      { name := "rptr",  ty := .bv 2,           init := 0#2 },
      { name := "wptr",  ty := .bv 2,           init := 0#2 },
      { name := "count", ty := .bv 3,           init := 0#3 }
    ]
    rules   := [
      { name    := "rule_push_only"
        guard   := doEnq &&& ~~~doDeq
        updates := [
          .setVecElem "buf" 4 2 (by omega) (.bv 32) wptr enqData,
          .setReg "wptr"  (.bv 2) (wptr + .litBV (1#2)),
          .setReg "count" (.bv 3) (count + .litBV (1#3))
        ] },
      { name    := "rule_pop_only"
        guard   := ~~~doEnq &&& doDeq
        updates := [
          .setReg "rptr"  (.bv 2) (rptr + .litBV (1#2)),
          .setReg "count" (.bv 3) (count - .litBV (1#3))
        ] },
      { name    := "rule_push_and_pop"
        guard   := doEnq &&& doDeq
        updates := [
          .setVecElem "buf" 4 2 (by omega) (.bv 32) wptr enqData,
          .setReg "wptr" (.bv 2) (wptr + .litBV (1#2)),
          .setReg "rptr" (.bv 2) (rptr + .litBV (1#2))
        ] }
    ]
    asserts := [
      { name := "fifo_count_bounded"
        cond := HExpr.bvUle count (.litBV (4#3))
        msg  := "GuardedFIFO4 occupancy exceeded depth 4" }
    ]
    covers  := [
      { name := "cover_fifo_full", cond := count === .litBV (4#3)
        msg := "FIFO reaches full occupancy (boundary of fifo_count_bounded)" },
      { name := "cover_fifo_enq_and_deq", cond := doEnq &&& doDeq &&& ~~~(count === .litBV (0#3))
        msg := "Simultaneous enqueue and dequeue on a non-empty FIFO" }
    ]
    outputs := [
      { name := "enq_ready", ty := .bit,   expr := notFull },
      { name := "deq_valid", ty := .bit,   expr := notEmpty },
      { name := "deq_data",  ty := .bv 32, expr := .vecIdx (by omega) buf rptr },
      { name := "occ",       ty := .bv 3,  expr := count }
    ] }

def guardedFIFO4Design : HDesign :=
  { top := "GuardedFIFO4", modules := [guardedFIFO4] }

/-- Generic parameterized depth `2^addrW` × `dataW`-bit Guarded Atomic Rule FIFO
    (used for verified microarchitectural Pareto sweeps: `GuardedFIFO4`, `GuardedFIFO8`, `GuardedFIFO16`). -/
def guardedFIFO (modName : String) (addrW : Nat) (dataW : Nat := 32) : HModule :=
  let hDepth : 2 ^ addrW > 0 := Nat.two_pow_pos addrW
  let depth  := 2 ^ addrW
  let countW := addrW + 1
  let enqValid := bitRef "enq_valid"
  let enqData  := bvRef dataW "enq_data"
  let deqReady := bitRef "deq_ready"
  let buf      := vecRef depth (.bv dataW) "buf"
  let rptr     := bvRef addrW "rptr"
  let wptr     := bvRef addrW "wptr"
  let count    := bvRef countW "count"
  let notFull  := bitRef "not_full"
  let notEmpty := bitRef "not_empty"
  let doEnq    := bitRef "do_enq"
  let doDeq    := bitRef "do_deq"
  { name    := modName
    inputs  := [
      { name := "enq_valid", ty := .bit },
      { name := "enq_data",  ty := .bv dataW },
      { name := "deq_ready", ty := .bit }
    ]
    wires   := [
      { name := "not_full",  ty := .bit, expr := .bvUlt count (.litBV (BitVec.ofNat countW depth)) },
      { name := "not_empty", ty := .bit, expr := ~~~(count === .litBV (BitVec.ofNat countW 0)) },
      { name := "do_enq",    ty := .bit, expr := enqValid &&& notFull },
      { name := "do_deq",    ty := .bit, expr := deqReady &&& notEmpty }
    ]
    regs    := [
      { name := "buf",   ty := .vec depth (.bv dataW), init := (HType.vec depth (.bv dataW)).zero },
      { name := "rptr",  ty := .bv addrW,              init := BitVec.ofNat addrW 0 },
      { name := "wptr",  ty := .bv addrW,              init := BitVec.ofNat addrW 0 },
      { name := "count", ty := .bv countW,             init := BitVec.ofNat countW 0 }
    ]
    rules   := [
      { name    := "rule_push_only"
        guard   := doEnq &&& ~~~doDeq
        updates := [
          .setVecElem "buf" depth addrW hDepth (.bv dataW) wptr enqData,
          .setReg "wptr"  (.bv addrW)  (wptr + .litBV (BitVec.ofNat addrW 1)),
          .setReg "count" (.bv countW) (count + .litBV (BitVec.ofNat countW 1))
        ] },
      { name    := "rule_pop_only"
        guard   := ~~~doEnq &&& doDeq
        updates := [
          .setReg "rptr"  (.bv addrW)  (rptr + .litBV (BitVec.ofNat addrW 1)),
          .setReg "count" (.bv countW) (count - .litBV (BitVec.ofNat countW 1))
        ] },
      { name    := "rule_push_and_pop"
        guard   := doEnq &&& doDeq
        updates := [
          .setVecElem "buf" depth addrW hDepth (.bv dataW) wptr enqData,
          .setReg "wptr" (.bv addrW) (wptr + .litBV (BitVec.ofNat addrW 1)),
          .setReg "rptr" (.bv addrW) (rptr + .litBV (BitVec.ofNat addrW 1))
        ] }
    ]
    asserts := [
      { name := "fifo_count_bounded"
        cond := HExpr.bvUle count (.litBV (BitVec.ofNat countW depth))
        msg  := s!"{modName} occupancy exceeded depth {depth}" }
    ]
    covers  := [
      { name := "cover_fifo_full", cond := count === .litBV (BitVec.ofNat countW depth)
        msg := "FIFO reaches full occupancy (boundary of fifo_count_bounded)" },
      { name := "cover_fifo_enq_and_deq", cond := doEnq &&& doDeq &&& ~~~(count === .litBV (BitVec.ofNat countW 0))
        msg := "Simultaneous enqueue and dequeue on a non-empty FIFO" }
    ]
    outputs := [
      { name := "enq_ready", ty := .bit,      expr := notFull },
      { name := "deq_valid", ty := .bit,      expr := notEmpty },
      { name := "deq_data",  ty := .bv dataW, expr := .vecIdx hDepth buf rptr },
      { name := "occ",       ty := .bv countW, expr := count }
    ] }

/-! ## 3. `SyncBRAM256` (Explicit 256 × 32-bit `MemKind.syncBRAM`) -/

/-- Explicit 256 × 32-bit synchronous Block RAM (`MemKind.syncBRAM`),
    designed to infer Xilinx 7-series `RAMB18E1` in Yosys `synth_xilinx`. -/
def syncBRAM256 : HModule :=
  { name    := "SyncBRAM256"
    inputs  := [
      { name := "r_addr", ty := .bv 8 },
      { name := "w_en",   ty := .bit },
      { name := "w_addr", ty := .bv 8 },
      { name := "w_data", ty := .bv 32 }
    ]
    mems    := [
      { name      := "bram"
        kind      := .syncBRAM
        addrWidth := 8
        dataWidth := 32
        rAddr     := bvRef 8 "r_addr"
        wEn       := bitRef "w_en"
        wAddr     := bvRef 8 "w_addr"
        wData     := bvRef 32 "w_data" }
    ]
    outputs := [
      { name := "r_data", ty := .bv 32, expr := bvRef 32 "bram_rdata" }
    ] }

def syncBRAM256Design : HDesign :=
  { top := "SyncBRAM256", modules := [syncBRAM256] }

/-! ## 4. `VecMACCore` + `DualCoreTop` (True Hierarchical Multi-Core Tile Engine) -/

/-- Parameterized `n`-lane dot product over `Vec n (bv w)`. -/
def vecDot {n w : Nat} (a b : HExpr (.vec n (.bv w))) : HExpr (.bv w) :=
  (List.finRange n).foldl
    (fun acc i => acc + (.vecGet a i * .vecGet b i))
    (.litBV (BitVec.ofNat w 0))

/-- Parameterized `Vec 4 (bv 32)` tile MAC engine (child module). -/
def vecMACCore (lanes : Nat := 4) : HModule :=
  let a      := vecRef lanes (.bv 32) "a"
  let w      := vecRef lanes (.bv 32) "w"
  let accEn  := bitRef "acc_en"
  let accClr := bitRef "acc_clr"
  let acc    := bvRef 32 "acc"
  let dot    := bvRef 32 "dot"
  { name    := "VecMACCore"
    inputs  := [
      { name := "a",       ty := .vec lanes (.bv 32) },
      { name := "w",       ty := .vec lanes (.bv 32) },
      { name := "acc_en",  ty := .bit },
      { name := "acc_clr", ty := .bit }
    ]
    wires   := [
      { name := "dot", ty := .bv 32, expr := vecDot a w }
    ]
    regs    := [
      { name := "acc", ty := .bv 32, init := 0#32 }
    ]
    rules   := [
      { name    := "rule_accumulate"
        guard   := accEn &&& ~~~accClr
        updates := [.setReg "acc" (.bv 32) (acc + dot)] },
      { name    := "rule_clear"
        guard   := accClr
        updates := [.setReg "acc" (.bv 32) (.litBV (0#32))] }
    ]
    outputs := [
      { name := "dot_out", ty := .bv 32, expr := dot },
      { name := "acc_out", ty := .bv 32, expr := acc }
    ] }

/-- Hierarchical top-level module instantiating `VecMACCore` TWICE (`u_core0`, `u_core1`). -/
def dualCoreTop : HModule :=
  let coreOutPorts : List PortDecl := [
    { name := "dot_out", ty := .bv 32 },
    { name := "acc_out", ty := .bv 32 }
  ]
  { name    := "DualCoreTop"
    inputs  := [
      { name := "a0",      ty := .vec 4 (.bv 32) },
      { name := "w0",      ty := .vec 4 (.bv 32) },
      { name := "a1",      ty := .vec 4 (.bv 32) },
      { name := "w1",      ty := .vec 4 (.bv 32) },
      { name := "acc_en",  ty := .bit },
      { name := "acc_clr", ty := .bit }
    ]
    submods := [
      { instName   := "u_core0"
        moduleName := "VecMACCore"
        inWires    := [
          { portName := "a",       ty := .vec 4 (.bv 32), expr := vecRef 4 (.bv 32) "a0" },
          { portName := "w",       ty := .vec 4 (.bv 32), expr := vecRef 4 (.bv 32) "w0" },
          { portName := "acc_en",  ty := .bit,            expr := bitRef "acc_en" },
          { portName := "acc_clr", ty := .bit,            expr := bitRef "acc_clr" }
        ]
        outPorts   := coreOutPorts },
      { instName   := "u_core1"
        moduleName := "VecMACCore"
        inWires    := [
          { portName := "a",       ty := .vec 4 (.bv 32), expr := vecRef 4 (.bv 32) "a1" },
          { portName := "w",       ty := .vec 4 (.bv 32), expr := vecRef 4 (.bv 32) "w1" },
          { portName := "acc_en",  ty := .bit,            expr := bitRef "acc_en" },
          { portName := "acc_clr", ty := .bit,            expr := bitRef "acc_clr" }
        ]
        outPorts   := coreOutPorts }
    ]
    outputs := [
      { name := "core0_acc", ty := .bv 32, expr := bvRef 32 "u_core0_acc_out" },
      { name := "core1_acc", ty := .bv 32, expr := bvRef 32 "u_core1_acc_out" },
      { name := "total_acc", ty := .bv 32, expr := bvRef 32 "u_core0_acc_out" + bvRef 32 "u_core1_acc_out" },
      { name := "total_dot", ty := .bv 32, expr := bvRef 32 "u_core0_dot_out" + bvRef 32 "u_core1_dot_out" }
    ] }

/-- Complete hierarchical design (`VecMACCore` + `DualCoreTop`). -/
def dualCoreTopDesign : HDesign :=
  { top := "DualCoreTop", modules := [vecMACCore 4, dualCoreTop] }

/-! ## 5. `Sync2R1W256`, `ByteMaskBRAM256`, & `LookupROM64` (v0.13 Advanced Memories) -/

/-- Explicit 2-Read / 1-Write 256 × 32-bit synchronous BRAM (`memBRAM2R1W`). -/
def sync2R1W256 : HModule :=
  LambdaHDL.Builder.buildModule "Sync2R1W256" do
    let rAddr0 ← LambdaHDL.Builder.inputBV "r_addr0" 8
    let rAddr1 ← LambdaHDL.Builder.inputBV "r_addr1" 8
    let wEn    ← LambdaHDL.Builder.inputBit "w_en"
    let wAddr  ← LambdaHDL.Builder.inputBV "w_addr" 8
    let wData  ← LambdaHDL.Builder.inputBV "w_data" 32
    let (rd0, rd1) ← LambdaHDL.Builder.memBRAM2R1W "tdp" 8 32 rAddr0 rAddr1 wEn wAddr wData
    LambdaHDL.Builder.output "r_data0" rd0
    LambdaHDL.Builder.output "r_data1" rd1

def sync2R1W256Design : HDesign :=
  { top := "Sync2R1W256", modules := [sync2R1W256] }

/-- Explicit 256 × 32-bit byte-masked synchronous BRAM with 4-bit `w_strb` (`memBRAMByteMasked`). -/
def byteMaskBRAM256 : HModule :=
  LambdaHDL.Builder.buildModule "ByteMaskBRAM256" do
    let rAddr ← LambdaHDL.Builder.inputBV "r_addr" 8
    let wEn   ← LambdaHDL.Builder.inputBit "w_en"
    let wAddr ← LambdaHDL.Builder.inputBV "w_addr" 8
    let wData ← LambdaHDL.Builder.inputBV "w_data" 32
    let wStrb ← LambdaHDL.Builder.inputBV "w_strb" 4
    let rdata ← LambdaHDL.Builder.memBRAMByteMasked "bmram" 8 32 rAddr wEn wAddr wData wStrb
    LambdaHDL.Builder.output "r_data" rdata

def byteMaskBRAM256Design : HDesign :=
  { top := "ByteMaskBRAM256", modules := [byteMaskBRAM256] }

/-- Pre-initialized 64 × 32-bit synchronous Lookup ROM (`memROM`: `rom[i] = 0xA5000000 | (i * i)`). -/
def lookupROM64Table : Array Nat :=
  Array.ofFn (n := 64) fun i => 0xA5000000 + i.val * i.val

def lookupROM64 : HModule :=
  LambdaHDL.Builder.buildModule "LookupROM64" do
    let rAddr ← LambdaHDL.Builder.inputBV "r_addr" 6
    let rdata ← LambdaHDL.Builder.memROM "lutrom" 6 32 lookupROM64Table rAddr true
    LambdaHDL.Builder.output "r_data" rdata

def lookupROM64Design : HDesign :=
  { top := "LookupROM64", modules := [lookupROM64] }

end LambdaHDL.Examples
