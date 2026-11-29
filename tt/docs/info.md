<!---
This file is used to generate your project datasheet.
-->

## How it works

This design is written in LambdaHDL, a Lean 4 hardware description language,
and the Verilog in `src/` is generated from `LambdaHDL/Examples/TinyTapeout.lean`. It reuses two
blocks whose safety invariants were proved with Z3 (bounded model checking and unbounded
k-induction):

- a 4-entry x 8-bit guarded FIFO (`count_bounded`),
- an 8N1 UART transmitter (`uart_idle_line_high`, `uart_bit_idx_bounded`, `uart_baud_bounded`).

The top-level invariants (`tt_tx_idle_high`, `tt_occ_bounded`) are proved the same way on the
whole hierarchy.

Data path: `ui_in` -> 2-flip-flop synchronizer -> FIFO -> 1-byte hold register -> UART TX on
`uo_out[0]`. A rising edge on `uio_in[0]` (WR, also synchronized) pushes the byte on `ui_in`
into the FIFO. Up to 6 bytes can be in flight at once: one in the UART shifter, one in the hold
register, and four in the FIFO. A push while the FIFO is full is dropped and sets the sticky
`OVERFLOW` flag (`uo_out[7]`), which clears only on reset.

The UART runs at 115200 baud (87 clocks per bit, -0.2 % error) with the 10 MHz project clock.
Other clock rates scale the baud rate: baud = f_clk / 87.

| Pin           | Function                                      |
|---------------|-----------------------------------------------|
| `ui_in[7:0]`  | Byte to transmit                              |
| `uio_in[0]`   | WR strobe: rising edge pushes `ui_in`         |
| `uo_out[0]`   | UART TX (8N1, idles high)                     |
| `uo_out[1]`   | UART busy                                     |
| `uo_out[2]`   | FIFO full                                     |
| `uo_out[3]`   | FIFO empty                                    |
| `uo_out[6:4]` | FIFO occupancy (0..4)                         |
| `uo_out[7]`   | Sticky overflow                               |

All `uio` pins are inputs (`uio_oe = 0`).

## How to test

1. Set the clock to 10 MHz and reset the design (`rst_n` low, then high).
2. Connect `uo_out[0]` to the RX pin of a 3.3 V USB-UART adapter and open a terminal at
   115200 8N1.
3. Put a byte on `ui_in[7:0]`, then drive `uio_in[0]` low then high. The byte appears in the
   terminal. Keep `ui_in` stable from before the WR rising edge until 2 clock cycles after it.
4. Push more than 6 bytes faster than the UART can send them and `uo_out[7]` (OVERFLOW) goes
   high.

The cocotb test in `test/` runs the RTL and checks it cycle by cycle against a reference trace
computed by the Lean semantics (`test/golden.txt`). It also decodes the UART bytes on its own.

## External hardware

A USB-UART adapter (3.3 V) on `uo_out[0]`, or the RP2040 on the Tiny Tapeout demo board reading
`uo_out[0]`.
