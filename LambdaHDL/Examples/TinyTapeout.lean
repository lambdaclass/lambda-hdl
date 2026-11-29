import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.StdLib
import LambdaHDL.Protocols.Peripherals

/-!
# Tiny Tapeout (sky130) ASIC Top (`LambdaHDL.Examples.TinyTapeout`)

`tt_um_lambdahdl_uart_fifo`: a 1x1-tile Tiny Tapeout user project wrapping two existing
Z3-verified blocks:
- `guardedFIFO` (4 x 8-bit, `count_bounded` BMC + k-induction proved) as a TX byte queue,
- `uartTx` (8N1, `uart_idle_line_high` / `uart_bit_idx_bounded` / `uart_baud_bounded` proved)
  at 87 clocks/bit = 115200 baud (-0.2 %) on the 10 MHz Tiny Tapeout project clock.

Exact Tiny Tapeout port list (`ui_in`, `uo_out`, `uio_in`, `uio_out`, `uio_oe`, `ena`, `clk`,
`rst_n`), synchronous ACTIVE-LOW reset via a custom `ClockDomain` (`clk` / `rst_n`).

Pinout:
- `ui_in[7:0]`  : byte to transmit (sampled through a 2-FF synchronizer)
- `uio_in[0]`   : WR strobe; every rising edge (after 2-FF sync) pushes `ui_in` into the FIFO
- `uo_out[0]`   : UART TX (idles high)
- `uo_out[1]`   : UART busy
- `uo_out[2]`   : FIFO full
- `uo_out[3]`   : FIFO empty
- `uo_out[6:4]` : FIFO occupancy (0..4)
- `uo_out[7]`   : sticky overflow (a push was dropped because the FIFO was full)
- `uio_*`       : all bidirectional pins are inputs (`uio_oe = 0`, `uio_out = 0`)

Data path (acyclic so the Lean `stepDesign` semantics and the emitted Verilog agree exactly):
`ui_in -> 2FF -> FIFO -> hold register -> UARTTx`. The 1-entry hold register only refills from
the FIFO while it is empty, so the FIFO `deq_ready` never depends combinationally on the UART.
-/

namespace LambdaHDL.Examples.TinyTapeout

open LambdaHDL HExpr LambdaHDL.Builder LambdaHDL.StdLib LambdaHDL.Protocols.Peripherals

/-- Tiny Tapeout clock/reset convention: `clk`, synchronous active-low `rst_n`. -/
def ttDomain : ClockDomain :=
  { name := "sys", clkName := "clk", rstName := "rst_n", resetActiveHigh := false }

/-- Tiny Tapeout project clock (Hz), mirrored in `tt/info.yaml` (`clock_hz`). -/
def ttClockHz : Nat := 10000000

/-- UART divider: `10 MHz / 115200 = 86.8 -> 87` clocks per bit. -/
def ttClksPerBit : Nat := 87

def ttTopName : String := "tt_um_lambdahdl_uart_fifo"

/-- Verified 8N1 UART TX re-targeted to the TT clock/reset domain (module names are prefixed
    with the top name because every module on a TT shuttle must be globally unique). -/
def ttUart : HModule :=
  { uartTx s!"{ttTopName}_uart_tx" ttClksPerBit with domain := ttDomain }

/-- Verified 4-deep x 8-bit guarded FIFO re-targeted to the TT clock/reset domain. -/
def ttFifo : HModule :=
  { guardedFIFO s!"{ttTopName}_fifo4" 2 (dataTy := .bv 8) with domain := ttDomain }

/-- Tiny Tapeout top (`tt_um_lambdahdl_uart_fifo`). -/
def ttTop : HModule :=
  let uartMod := ttUart
  let fifoMod := ttFifo
  buildModule ttTopName do
    setDomain ttDomain
    let uiIn  ← inputBV "ui_in" 8
    let uioIn ← inputBV "uio_in" 8
    let _ena  ← inputBit "ena"

    -- 2-FF synchronizers for the asynchronous pad inputs + edge detector
    let dS1 ← reg (ty := .bv 8) "data_s1" 0#8
    let dS2 ← reg (ty := .bv 8) "data_s2" 0#8
    let wS1 ← reg (ty := .bit) "wr_s1" false
    let wS2 ← reg (ty := .bit) "wr_s2" false
    let wS3 ← reg (ty := .bit) "wr_s3" false
    -- 1-entry hold register between the FIFO and the UART
    let holdV ← reg (ty := .bit) "hold_valid_r" false
    let holdD ← reg (ty := .bv 8) "hold_data_r" 0#8
    let ovfR  ← reg (ty := .bit) "overflow_r" false

    let pushW ← wire "push_w" (wS2.val &&& ~~~wS3.val)

    let uUart ← submodTyped "u_uart" uartMod [
      SubInputWire.bind uartMod "tx_valid" holdV.val (by typed_submod_check),
      SubInputWire.bind uartMod "tx_data"  holdD.val (by typed_submod_check)
    ]
    let uartReady := uUart.out "tx_ready" .bit (by typed_submod_check)
    let uartBusy  := uUart.out "tx_busy"  .bit (by typed_submod_check)
    let uartTxO   := uUart.out "tx_out"   .bit (by typed_submod_check)

    let uFifo ← submodTyped "u_fifo" fifoMod [
      SubInputWire.bind fifoMod "enq_valid" pushW (by typed_submod_check),
      SubInputWire.bind fifoMod "enq_data"  dS2.val (by typed_submod_check),
      SubInputWire.bind fifoMod "deq_ready" (~~~holdV.val) (by typed_submod_check)
    ]
    let fifoEnqReady := uFifo.out "enq_ready" .bit     (by typed_submod_check)
    let fifoDeqValid := uFifo.out "deq_valid" .bit     (by typed_submod_check)
    let fifoDeqData  := uFifo.out "deq_data"  (.bv 8)  (by typed_submod_check)
    let fifoOcc      := uFifo.out "occ"       (.bv 3)  (by typed_submod_check)

    alwaysRule "rule_sync" do
      dS1 <== uiIn
      dS2 <== dS1.val
      wS1 <== bvBit uioIn 0
      wS2 <== wS1.val
      wS3 <== wS2.val

    -- UART accepted the held byte this cycle (`tx_valid && tx_ready`)
    whenRule "rule_hold_drain" (holdV.val &&& uartReady) do
      holdV <== .litBit false

    -- Refill the empty hold register from the FIFO head (`deq_valid && deq_ready`)
    whenRule "rule_hold_fill" (~~~holdV.val &&& fifoDeqValid) do
      holdV <== .litBit true
      holdD <== fifoDeqData

    whenRule "rule_overflow" (pushW &&& ~~~fifoEnqReady) do
      ovfR <== .litBit true

    let uoBus :=
      HExpr.bvCat (bitToBV1 ovfR.val)
        (HExpr.bvCat (HExpr.bvSlice fifoOcc 0 3)
          (HExpr.bvCat (bitToBV1 fifoDeqValid.bNot)
            (HExpr.bvCat (bitToBV1 fifoEnqReady.bNot)
              (HExpr.bvCat (bitToBV1 uartBusy) (bitToBV1 uartTxO)))))

    assertProp "tt_tx_idle_high" (uartBusy ||| uartTxO)
      "tt_um_lambdahdl_uart_fifo: UART TX pin must idle high while not busy"
    assertProp "tt_occ_bounded" (bvUle fifoOcc (.litBV 4#3))
      "tt_um_lambdahdl_uart_fifo: FIFO occupancy exceeded 4"

    output "uo_out"  uoBus
    output "uio_out" (.litBV 0#8)
    output "uio_oe"  (.litBV 0#8)

def ttDesign : HDesign :=
  { top := ttTopName, modules := [ttUart, ttFifo, ttTop] }

/-! ## Golden stimulus (Lean-evaluated reference trace consumed by the cocotb test) -/

/-- Cycle-by-cycle `(ui_in, uio_in)` stimulus applied after reset release: push 0x4C ('L'),
    0x48 ('H'), 0x44 ('D'), 0xA5, 0x5A, 0xFF, 0x00, 0x81 back-to-back (8 pushes into a 1+1+4 deep
    path, so the last two exercise full + overflow), then idle until every byte has been shifted out. -/
def ttStimulusBytes : List Nat := [0x4C, 0x48, 0x44, 0xA5, 0x5A, 0xFF, 0x00, 0x81]

/-- Bytes that must appear on the UART: UARTTx (1) + hold register (1) + FIFO (4) = 6 accepted,
    the last 2 pushes are dropped and set the sticky overflow flag. -/
def ttExpectedTx : List Nat := ttStimulusBytes.take 6

def ttStimulus : List (Nat × Nat) :=
  let bytes := ttStimulusBytes
  let push (b : Nat) : List (Nat × Nat) := [(b, 0), (b, 0), (b, 1), (b, 1), (b, 0), (b, 0)]
  let idle (n : Nat) : List (Nat × Nat) := List.replicate n (0, 0)
  List.append (idle 4) (List.append (bytes.flatMap push) (idle (6 * 10 * ttClksPerBit + 64)))

/-- Lean reference outputs `(ui_in, uio_in, uo_out, uio_out, uio_oe)` per cycle. -/
def ttGoldenTrace : List (Nat × Nat × Nat × Nat × Nat) :=
  let envs := ttStimulus.map fun (ui, uio) =>
    HEnv.empty
      |>.setBV (w := 8) "ui_in"  (BitVec.ofNat 8 ui)
      |>.setBV (w := 8) "uio_in" (BitVec.ofNat 8 uio)
      |>.setVal (t := .bit) "ena" true
  let outs := runDesign ttDesign envs
  (ttStimulus.zip outs).map fun ((ui, uio), o) =>
    (ui, uio, (o.lookup (.bv 8) "uo_out").toNat, (o.lookup (.bv 8) "uio_out").toNat,
      (o.lookup (.bv 8) "uio_oe").toNat)

/-- Decode the 8N1 bytes seen on `uo_out[0]` of a golden trace (sampling mid-bit). -/
def decodeUart (tx : List Bool) (cpb : Nat) : List Nat := Id.run do
  let arr := tx.toArray
  let mut out : Array Nat := #[]
  let mut i := 1
  while i < arr.size do
    if arr.getD (i - 1) false && !arr.getD i false then
      -- falling edge = start bit; sample data bits at their centres
      let mut b := 0
      for k in [0:8] do
        let idx := i + cpb * (k + 1) + cpb / 2
        if arr.getD idx true then b := b ||| (1 <<< k)
      out := out.push b
      i := i + cpb * 10
    else
      i := i + 1
  return out.toList

end LambdaHDL.Examples.TinyTapeout
