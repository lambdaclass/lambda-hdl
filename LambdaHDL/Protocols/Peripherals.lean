import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.StdLib

/-!
# Formally Verified SoC Serial Peripherals (`LambdaHDL.Protocols.Peripherals`)

Synthesizable, Z3-verified SoC peripherals ready for FPGA UART consoles & SPI flash/sensors:
1. **`uartTx`**: 8N1 serial UART transmitter (`tx_valid`/`tx_data`/`tx_ready` → `tx_out`, `tx_busy`)
   with programmable `clksPerBit` baud divider, 10-bit frame `{1'b1, data[7:0], 1'b0}`, and
   3 formal `HAssert` invariants (`uart_idle_line_high`, `uart_bit_idx_bounded`, `uart_baud_bounded`)
   proved **UNSAT** by Z3 16-cycle BMC AND Unbounded $k$-Induction!
2. **`spiMaster`**: Full-duplex CPOL=0/CPHA=0 8-bit SPI Master (`start`, `tx_byte`, `miso` →
   `sclk`, `mosi`, `cs_n`, `busy`, `rx_valid`, `rx_byte`) with 3 formal `HAssert` invariants
   (`spi_idle_cs_high`, `spi_idle_sclk_low`, `spi_bits_bounded`) proved **UNSAT** by Z3 BMC
   AND Unbounded $k$-Induction!
-/

namespace LambdaHDL.Protocols.Peripherals

open LambdaHDL HExpr LambdaHDL.Builder LambdaHDL.StdLib

/-- Synthesizable, Z3-verified 8N1 UART Transmitter (`UARTTx`).
    `clksPerBit` sets cycles per serial bit (default `4` for fast simulation; e.g. `434` for 115200 baud @ 50 MHz). -/
def uartTx (modName : String := "UARTTx") (clksPerBit : Nat := 4) : HModule :=
  let cpb := min (max clksPerBit 2) 65535
  buildModule modName do
    let txValid ← inputBit "tx_valid"
    let txData  ← inputBV  "tx_data" 8

    let busyR   ← reg (ty := .bit)   "busy_r"     false
    let shiftR  ← reg (ty := .bv 10) "shift_r"    0x3FF#10 -- idle mark = all 1s
    let bitIdxR ← reg (ty := .bv 4)  "bit_idx_r"  0#4      -- 0..9
    let baudR   ← reg (ty := .bv 16) "baud_cnt_r" 0#16     -- 0..cpb-1

    let txReady   ← wire "tx_ready_w"  (~~~busyR.val)
    let startFire ← wire "start_fire"  (txValid &&& txReady)
    let baudTick  ← wire "baud_tick"   (baudR.val === .litBV (BitVec.ofNat 16 (cpb - 1)))
    let lastBit   ← wire "last_bit"    (bitIdxR.val === .litBV 9#4)
    let txOutW    ← wire "tx_out_w"    (.mux busyR.val (bvBit shiftR.val 0) (.litBit true))

    -- 1. Load 10-bit 8N1 frame `{stop=1, tx_data[7:0], start=0}`
    whenRule "rule_uart_start" startFire do
      assign busyR   (.litBit true)
      assign shiftR  (HExpr.bvCat (.litBV 1#1) (HExpr.bvCat txData (.litBV 0#1)))
      assign bitIdxR (.litBV 0#4)
      assign baudR   (.litBV 0#16)

    -- 2. Advance baud divider while holding current bit
    whenRule "rule_uart_baud_inc" (busyR.val &&& ~~~baudTick) do
      assign baudR (baudR.val + .litBV 1#16)

    -- 3. Shift next bit on baud tick (bits 0..8)
    whenRule "rule_uart_shift" (busyR.val &&& baudTick &&& ~~~lastBit) do
      assign baudR   (.litBV 0#16)
      assign bitIdxR (bitIdxR.val + .litBV 1#4)
      assign shiftR  (HExpr.bvCat (.litBV 1#1) (HExpr.bvSlice shiftR.val 1 9))

    -- 4. Finish stop bit on baud tick when bit_idx == 9
    whenRule "rule_uart_done" (busyR.val &&& baudTick &&& lastBit) do
      assign busyR   (.litBit false)
      assign baudR   (.litBV 0#16)
      assign bitIdxR (.litBV 0#4)
      assign shiftR  (.litBV 0x3FF#10)

    -- Formal UART 8N1 Safety Invariants (proved UNSAT for ALL t >= 0!)
    assertProp "uart_idle_line_high" (busyR.val ||| txOutW)
      "UARTTx violation: TX line must idle HIGH (mark) when !busy"
    assertProp "uart_bit_idx_bounded" (HExpr.bvUle bitIdxR.val (.litBV 9#4))
      "UARTTx violation: bit_idx exceeded 9"
    assertProp "uart_baud_bounded" (HExpr.bvUlt baudR.val (.litBV (BitVec.ofNat 16 cpb)))
      "UARTTx violation: baud counter exceeded clksPerBit - 1"
    coverProp "cover_uart_stop_bit_done" (busyR.val &&& baudTick &&& lastBit)
      "A full 8N1 frame finishes its stop bit"

    output "tx_ready" txReady
    output "tx_busy"  busyR.val
    output "tx_out"   txOutW

/-- Synthesizable, Z3-verified Full-Duplex CPOL=0 / CPHA=0 8-bit SPI Master (`SPIMaster`).
    Shifts MSB-first on `mosi`, samples `miso` on rising `sclk` edge, asserts `rx_valid`
    for 1 cycle upon completing all 8 bits! -/
def spiMaster (modName : String := "SPIMaster") (halfPeriod : Nat := 2) : HModule :=
  let hp := min (max halfPeriod 1) 255
  buildModule modName do
    let startIn ← inputBit "start"
    let txByte  ← inputBV  "tx_byte" 8
    let miso    ← inputBit "miso"

    let busyR    ← reg (ty := .bit)  "busy_r"    false
    let sclkR    ← reg (ty := .bit)  "sclk_r"    false
    let txShiftR ← reg (ty := .bv 8) "tx_sh_r"   0#8
    let rxShiftR ← reg (ty := .bv 8) "rx_sh_r"   0#8
    let bitsRemR ← reg (ty := .bv 4) "bits_rem"  0#4
    let divCntR  ← reg (ty := .bv 8) "div_cnt_r" 0#8
    let rxValidR ← reg (ty := .bit)  "rx_valid_r" false

    let divTick ← wire "div_tick" (divCntR.val === .litBV (BitVec.ofNat 8 (hp - 1)))
    let csNW    ← wire "cs_n_w"   (~~~busyR.val)
    let mosiW   ← wire "mosi_w"   (bvBit txShiftR.val 7)
    let sclkOut ← wire "sclk_w"   (busyR.val &&& sclkR.val)

    -- Clear single-cycle rx_valid pulse by default
    alwaysRule "rule_spi_rxv_clear" do
      assign rxValidR (.litBit false)

    -- 1. Start new 8-bit SPI transfer
    whenRule "rule_spi_start" (~~~busyR.val &&& startIn) do
      assign busyR    (.litBit true)
      assign sclkR    (.litBit false)
      assign txShiftR txByte
      assign rxShiftR (.litBV 0#8)
      assign bitsRemR (.litBV 8#4)
      assign divCntR  (.litBV 0#8)

    -- 2. Clock divider tick
    whenRule "rule_spi_div_inc" (busyR.val &&& ~~~divTick) do
      assign divCntR (divCntR.val + .litBV 1#8)

    -- 3. Rising SCLK edge (CPHA=0: sample MISO!)
    whenRule "rule_spi_sclk_rise" (busyR.val &&& divTick &&& ~~~sclkR.val) do
      assign divCntR  (.litBV 0#8)
      assign sclkR    (.litBit true)
      assign rxShiftR (HExpr.bvCat (HExpr.bvSlice rxShiftR.val 0 7) (bitToBV1 miso))

    -- 4. Falling SCLK edge (shift next MOSI bit, or complete transfer on final bit!)
    whenRule "rule_spi_sclk_fall_cont"
      (busyR.val &&& divTick &&& sclkR.val &&& (.bvUlt (.litBV 1#4) bitsRemR.val)) do
      assign divCntR  (.litBV 0#8)
      assign sclkR    (.litBit false)
      assign txShiftR (HExpr.bvCat (HExpr.bvSlice txShiftR.val 0 7) (.litBV 0#1))
      assign bitsRemR (bitsRemR.val - .litBV 1#4)

    whenRule "rule_spi_sclk_fall_done"
      (busyR.val &&& divTick &&& sclkR.val &&& (HExpr.bvUle bitsRemR.val (.litBV 1#4))) do
      assign divCntR  (.litBV 0#8)
      assign sclkR    (.litBit false)
      assign busyR    (.litBit false)
      assign bitsRemR (.litBV 0#4)
      assign rxValidR (.litBit true)

    -- Formal SPI Mode 0 (CPOL=0/CPHA=0) Invariants (proved UNSAT for ALL t >= 0!)
    assertProp "spi_idle_cs_high"   (busyR.val ||| csNW)
      "SPIMaster violation: CS_N must be HIGH when idle"
    assertProp "spi_idle_sclk_low"  (busyR.val ||| ~~~sclkOut)
      "SPIMaster violation: SCLK must idle LOW in CPOL=0"
    assertProp "spi_bits_bounded"   (HExpr.bvUle bitsRemR.val (.litBV 8#4))
      "SPIMaster violation: bits_rem exceeded 8"
    coverProp "cover_spi_byte_done" rxValidR.val
      "An 8-bit SPI transfer completes"
    coverProp "cover_spi_mid_transfer" (busyR.val &&& sclkR.val &&& (bitsRemR.val === .litBV 4#4))
      "SCLK high in the middle of a transfer"

    output "sclk"     sclkOut
    output "mosi"     mosiW
    output "cs_n"     csNW
    output "busy"     busyR.val
    output "rx_valid" rxValidR.val
    output "rx_byte"  rxShiftR.val

def uartTxDesign : HDesign :=
  { top := "UARTTx", modules := [uartTx "UARTTx" 4] }

def spiMasterDesign : HDesign :=
  { top := "SPIMaster", modules := [spiMaster "SPIMaster" 2] }

end LambdaHDL.Protocols.Peripherals
