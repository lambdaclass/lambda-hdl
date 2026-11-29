import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.Protocols.Peripherals
import LambdaHDL.Protocols.Cache

/-!
# Flashable ULX3S Lattice ECP5-85F Demo SoC (`LambdaHDL.Examples.ULX3STop`)

Pure Lean 4 board-level SoC (`ULX3SDemoSoC`) targeting the **Radiona ULX3S (LFE5U-85F-6BG381C)**
at 25 MHz (`scripts/ulx3s_85f.lpf`):
- Instantiates the formally verified `DirectMappedCache16` (16-line direct-mapped cache; mapped to
  distributed `TRELLIS_DPR16X4` LUTRAM on ECP5) and `UARTTx115200` (217 clks/bit = 115200 baud
  @ 25 MHz) as true hierarchical submodules (`submodTyped`).
- Runs a deterministic on-board cache write → hit-readback self-test (`0xCAFE005A` @ non-zero tag
  address `0x1233`, verifying non-zero tag `0x123` + hit + 32-bit data match), drives the 8 board
  LEDs (`led[7:0]`), holds `wifi_gpio0` HIGH (preventing ESP32 UART contention on real ULX3S boards),
  and transmits periodic 115200-baud ASCII status bytes (`'P'` = `0x50` on pass, `'?'` = `0x3F`
  while running) over FTDI UART (`tx_out` on pin `L4`).
- Synthesizes cleanly through `yosys synth_ecp5` → `nextpnr-ecp5 --85k --package CABGA381 --lpf`
  → Project Trellis `ecppack --compress` into a **real flashable `.bit` FPGA bitstream**!
-/

namespace LambdaHDL.Examples.ULX3STop

open LambdaHDL HExpr LambdaHDL.Builder
open LambdaHDL.Protocols.Peripherals LambdaHDL.Protocols.Cache

/-- 115200-baud UART TX for 25 MHz ULX3S board clock (`25_000_000 / 115_200 ≈ 217`). -/
def uartTx115200 : HModule :=
  uartTx "UARTTx115200" 217

/-- Board-level ULX3S ECP5-85F SoC instantiating `DirectMappedCache16` + `UARTTx115200`. -/
def ulx3sDemoSoC : HModule :=
  let cacheMod := directMappedCache16 "DirectMappedCache16"
  let uartMod  := uartTx115200
  buildModule "ULX3SDemoSoC" do
    -- On-board BIST & heartbeat registers
    let hbCnt    ← reg (ty := .bv 24) "hb_cnt_r"    0#24
    let phaseR   ← reg (ty := .bv 3)  "bist_phase_r" 0#3
    let passR    ← reg (ty := .bit)   "bist_pass_r" false
    let hitSeenR ← reg (ty := .bit)   "hit_seen_r"  false
    let rdByteR  ← reg (ty := .bv 4)  "rd_nib_r"    0#4
    -- Tiny backing memory model register (1-word store buffer for BIST address 0x0003)
    let memWordR ← reg (ty := .bv 32) "bist_mem_r"  0#32
    let memAckR  ← reg (ty := .bit)   "bist_ack_r"  false

    let reqValidW ← wire "bist_req_v"  ((phaseR.val === .litBV 0#3) ||| (phaseR.val === .litBV 2#3))
    let reqWeW    ← wire "bist_req_we" (phaseR.val === .litBV 0#3)
    -- Non-zero tag (`0x123`) & non-zero index (`3`) so tag_ram write + compare is genuinely exercised!
    let reqAddrW  ← wire "bist_req_a"  (.litBV 0x1233#16)
    let reqWdataW ← wire "bist_req_wd" (.litBV 0xCAFE005A#32)

    let uCache ← submodTyped "u_cache" cacheMod [
      SubInputWire.bind cacheMod "cpu_req_valid"  reqValidW    (by typed_submod_check),
      SubInputWire.bind cacheMod "cpu_req_we"     reqWeW       (by typed_submod_check),
      SubInputWire.bind cacheMod "cpu_req_addr"   reqAddrW     (by typed_submod_check),
      SubInputWire.bind cacheMod "cpu_req_wdata"  reqWdataW    (by typed_submod_check),
      SubInputWire.bind cacheMod "mem_resp_valid" memAckR.val  (by typed_submod_check),
      SubInputWire.bind cacheMod "mem_resp_data"  memWordR.val (by typed_submod_check)
    ]

    let cacheReady  := uCache.out "cpu_req_ready"  .bit    (by typed_submod_check)
    let cacheRespV  := uCache.out "cpu_resp_valid" .bit    (by typed_submod_check)
    let cacheRespD  := uCache.out "cpu_resp_data"  (.bv 32) (by typed_submod_check)
    let cacheHit    := uCache.out "cpu_resp_hit"   .bit    (by typed_submod_check)
    let memReqV     := uCache.out "mem_req_valid"  .bit    (by typed_submod_check)
    let memReqWe    := uCache.out "mem_req_we"     .bit    (by typed_submod_check)
    let memReqWdata := uCache.out "mem_req_wdata"  (.bv 32) (by typed_submod_check)

    -- Trigger UART status byte every 2^24 cycles (~0.67s @ 25 MHz)
    let uartTrigW ← wire "uart_trig_w" (hbCnt.val === .litBV 0xFFFFFF#24)
    let uartByteW ← wire "uart_byte_w" (.mux passR.val (.litBV 0x50#8) (.litBV 0x3F#8))

    let uUart ← submodTyped "u_uart" uartMod [
      SubInputWire.bind uartMod "tx_valid" uartTrigW (by typed_submod_check),
      SubInputWire.bind uartMod "tx_data"  uartByteW (by typed_submod_check)
    ]

    let uartBusy := uUart.out "tx_busy" .bit (by typed_submod_check)
    let uartTxO  := uUart.out "tx_out"  .bit (by typed_submod_check)

    -- Always tick heartbeat & service cache backing memory requests in 1 cycle
    alwaysRule "rule_hb_and_mem" do
      assign hbCnt (hbCnt.val + .litBV 1#24)
      assign memAckR (memReqV &&& ~~~memAckR.val)

    whenRule "rule_mem_write" (memReqV &&& memReqWe &&& ~~~memAckR.val) do
      assign memWordR memReqWdata

    -- Phase 0: Issue write 0xCAFE005A -> 0x0003
    whenRule "rule_bist_p0" ((phaseR.val === .litBV 0#3) &&& cacheReady) do
      assign phaseR (.litBV 1#3)

    -- Phase 1: Wait for write commit response
    whenRule "rule_bist_p1" ((phaseR.val === .litBV 1#3) &&& cacheRespV) do
      assign phaseR (.litBV 2#3)

    -- Phase 2: Issue read from 0x0003 (must HIT with 0xCAFE005A!)
    whenRule "rule_bist_p2" ((phaseR.val === .litBV 2#3) &&& cacheReady) do
      assign phaseR (.litBV 3#3)

    -- Phase 3: Check hit & exact 32-bit readback word
    whenRule "rule_bist_p3" ((phaseR.val === .litBV 3#3) &&& cacheRespV) do
      assign phaseR   (.litBV 4#3)
      assign hitSeenR cacheHit
      assign passR    (cacheHit &&& (cacheRespD === .litBV 0xCAFE005A#32))
      assign rdByteR  (HExpr.bvSlice cacheRespD 0 4)

    let hbBit := HExpr.bvSlice hbCnt.val 23 1
    let ledBus := HExpr.bvCat rdByteR.val
      (HExpr.bvCat (HExpr.mux uartBusy (.litBV 1#1) (.litBV 0#1))
        (HExpr.bvCat (HExpr.mux hitSeenR.val (.litBV 1#1) (.litBV 0#1))
          (HExpr.bvCat (HExpr.mux passR.val (.litBV 1#1) (.litBV 0#1)) hbBit)))

    output "tx_out"     uartTxO
    output "led"        ledBus
    output "wifi_gpio0" (.litBit true)

def ulx3sDemoSoCDesign : HDesign :=
  { top := "ULX3SDemoSoC"
    modules := [directMappedCache16 "DirectMappedCache16", uartTx115200, ulx3sDemoSoC] }

end LambdaHDL.Examples.ULX3STop
