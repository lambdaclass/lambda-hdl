# SPDX-License-Identifier: Apache-2.0
#
# cocotb testbench for tt_um_lambdahdl_uart_fifo.
#
# 1. Cycle-exact lock-step check against golden.txt: the reference trace computed by the Lean
#    `runDesign` semantics (LambdaHDL/Examples/TinyTapeout.lean, written by `make tt`).
# 2. Independent UART 8N1 decode of uo_out[0], checked against the bytes pushed.
# 3. Status flags: FIFO full/empty/occupancy, sticky overflow, uio_oe == 0.
#
# Runs on RTL (`make`) and on the post-layout gate-level netlist (`make GATES=yes`).

import os

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, FallingEdge, RisingEdge

CLK_PERIOD_NS = 100  # 10 MHz, matches info.yaml clock_hz
CLKS_PER_BIT = 87  # LambdaHDL.Examples.TinyTapeout.ttClksPerBit
PUSHED = [0x4C, 0x48, 0x44, 0xA5, 0x5A, 0xFF, 0x00, 0x81]
EXPECTED_TX = PUSHED[:6]  # UART (1) + hold register (1) + FIFO (4); last 2 overflow

HERE = os.path.dirname(os.path.abspath(__file__))


def load_golden():
    rows = []
    with open(os.path.join(HERE, "golden.txt")) as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            rows.append(tuple(int(x, 16) for x in line.split()))
    assert rows, "golden.txt is empty (run `make tt` at the repo root)"
    return rows


def as_int(sig):
    v = sig.value
    if hasattr(v, "is_resolvable") and not v.is_resolvable:
        raise AssertionError(f"{sig._name} has X/Z bits: {v}")
    if hasattr(v, "to_unsigned"):
        return v.to_unsigned()
    return int(v)


def decode_uart(bits, cpb):
    out = []
    i = 1
    while i < len(bits):
        if bits[i - 1] and not bits[i]:
            b = 0
            for k in range(8):
                idx = i + cpb * (k + 1) + cpb // 2
                if idx >= len(bits) or bits[idx]:
                    b |= 1 << k
            stop = i + cpb * 9 + cpb // 2
            assert stop >= len(bits) or bits[stop], f"missing stop bit for byte 0x{b:02x}"
            out.append(b)
            i += cpb * 10
        else:
            i += 1
    return out


@cocotb.test()
async def test_project(dut):
    golden = load_golden()
    dut._log.info(f"Loaded {len(golden)} Lean golden cycles")

    cocotb.start_soon(Clock(dut.clk, CLK_PERIOD_NS, unit="ns").start())

    dut.ena.value = 1
    dut.ui_in.value = 0
    dut.uio_in.value = 0
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 10)

    tx_bits = []
    for cyc, (ui, uio, uo, uio_out, uio_oe) in enumerate(golden):
        dut.ui_in.value = ui
        dut.uio_in.value = uio
        if cyc == 0:
            dut.rst_n.value = 1
        await FallingEdge(dut.clk)
        got_uo = as_int(dut.uo_out)
        got_uio_out = as_int(dut.uio_out)
        got_uio_oe = as_int(dut.uio_oe)
        assert (got_uo, got_uio_out, got_uio_oe) == (uo, uio_out, uio_oe), (
            f"cycle {cyc}: RTL uo_out=0x{got_uo:02x} uio_out=0x{got_uio_out:02x} "
            f"uio_oe=0x{got_uio_oe:02x} != Lean golden uo_out=0x{uo:02x} "
            f"uio_out=0x{uio_out:02x} uio_oe=0x{uio_oe:02x}"
        )
        tx_bits.append(bool(got_uo & 1))
        await RisingEdge(dut.clk)

    decoded = decode_uart(tx_bits, CLKS_PER_BIT)
    dut._log.info("UART decoded: " + " ".join(f"0x{b:02x}" for b in decoded))
    assert decoded == EXPECTED_TX, f"UART bytes {decoded} != expected {EXPECTED_TX}"

    final = as_int(dut.uo_out)
    assert final & 0x01, "TX must idle high"
    assert not final & 0x02, "UART must be idle at the end"
    assert final & 0x08, "FIFO must be empty at the end"
    assert (final >> 4) & 0x7 == 0, "FIFO occupancy must be 0 at the end"
    assert final & 0x80, "two pushes into a full FIFO must set OVERFLOW"
    assert as_int(dut.uio_oe) == 0, "all uio pins must be inputs"

    # Reset clears the sticky overflow flag
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 2)
    dut.rst_n.value = 1
    await FallingEdge(dut.clk)
    assert as_int(dut.uo_out) == 0x09, f"after reset uo_out=0x{as_int(dut.uo_out):02x}"
    dut._log.info(f"PASS: {len(golden)} cycles lock-step with Lean, UART bytes {decoded}")
