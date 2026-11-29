// Behavioral SIMULATION-ONLY model of the Xilinx UltraScale+ URAM288 primitive (subset).
//
// NOT the Xilinx UNISIM model. Covers exactly the configuration LambdaHDL's
// `Protocols.Xilinx.uram288SDP` instantiates and fails ($fatal) on anything else:
//   * non-cascaded (CASCADE_ORDER_* = "NONE"), no ECC, no IREG_PRE / OREG pipeline stages
//   * non-inverted EN / RDB_WR / RST / CLK, RST_MODE = "SYNC"
//   * 4096 x 72 storage, zero-initialized, 1-cycle read latency
//   * per clock edge, port A executes before port B (UG573): a read on A observes the OLD
//     word when B writes the same address in the same cycle; a read on B observes A's write
//   * write = EN & RDB_WR (NO_CHANGE: DOUT holds during a write); RST clears the DOUT latch
//   * BWE_MODE "PARITY_INDEPENDENT": BWE[i] (i<8) gates DIN[8i+7:8i], BWE[8] gates DIN[71:64]
//     BWE_MODE "PARITY_INTERLEAVED": BWE[i] (i<8) gates DIN[8i+7:8i] and DIN[64+i]
// Port list matches yosys techlibs/xilinx/cells_xtra.v (checked by `make xilinx`).
`timescale 1ns/1ps
module URAM288 #(
  parameter integer AUTO_SLEEP_LATENCY = 8,
  parameter integer AVG_CONS_INACTIVE_CYCLES = 10,
  parameter BWE_MODE_A = "PARITY_INTERLEAVED",
  parameter BWE_MODE_B = "PARITY_INTERLEAVED",
  parameter CASCADE_ORDER_A = "NONE",
  parameter CASCADE_ORDER_B = "NONE",
  parameter EN_AUTO_SLEEP_MODE = "FALSE",
  parameter EN_ECC_RD_A = "FALSE",
  parameter EN_ECC_RD_B = "FALSE",
  parameter EN_ECC_WR_A = "FALSE",
  parameter EN_ECC_WR_B = "FALSE",
  parameter IREG_PRE_A = "FALSE",
  parameter IREG_PRE_B = "FALSE",
  parameter [0:0] IS_CLK_INVERTED = 1'b0,
  parameter [0:0] IS_EN_A_INVERTED = 1'b0,
  parameter [0:0] IS_EN_B_INVERTED = 1'b0,
  parameter [0:0] IS_RDB_WR_A_INVERTED = 1'b0,
  parameter [0:0] IS_RDB_WR_B_INVERTED = 1'b0,
  parameter [0:0] IS_RST_A_INVERTED = 1'b0,
  parameter [0:0] IS_RST_B_INVERTED = 1'b0,
  parameter MATRIX_ID = "NONE",
  parameter integer NUM_UNIQUE_SELF_ADDR_A = 1,
  parameter integer NUM_UNIQUE_SELF_ADDR_B = 1,
  parameter integer NUM_URAM_IN_MATRIX = 1,
  parameter OREG_A = "FALSE",
  parameter OREG_B = "FALSE",
  parameter OREG_ECC_A = "FALSE",
  parameter OREG_ECC_B = "FALSE",
  parameter REG_CAS_A = "FALSE",
  parameter REG_CAS_B = "FALSE",
  parameter RST_MODE_A = "SYNC",
  parameter RST_MODE_B = "SYNC",
  parameter [10:0] SELF_ADDR_A = 11'h000,
  parameter [10:0] SELF_ADDR_B = 11'h000,
  parameter [10:0] SELF_MASK_A = 11'h7FF,
  parameter [10:0] SELF_MASK_B = 11'h7FF,
  parameter USE_EXT_CE_A = "FALSE",
  parameter USE_EXT_CE_B = "FALSE"
) (
  output [22:0] CAS_OUT_ADDR_A, output [22:0] CAS_OUT_ADDR_B,
  output [8:0] CAS_OUT_BWE_A, output [8:0] CAS_OUT_BWE_B,
  output CAS_OUT_DBITERR_A, output CAS_OUT_DBITERR_B,
  output [71:0] CAS_OUT_DIN_A, output [71:0] CAS_OUT_DIN_B,
  output [71:0] CAS_OUT_DOUT_A, output [71:0] CAS_OUT_DOUT_B,
  output CAS_OUT_EN_A, output CAS_OUT_EN_B,
  output CAS_OUT_RDACCESS_A, output CAS_OUT_RDACCESS_B,
  output CAS_OUT_RDB_WR_A, output CAS_OUT_RDB_WR_B,
  output CAS_OUT_SBITERR_A, output CAS_OUT_SBITERR_B,
  output DBITERR_A, output DBITERR_B,
  output [71:0] DOUT_A, output [71:0] DOUT_B,
  output RDACCESS_A, output RDACCESS_B,
  output SBITERR_A, output SBITERR_B,
  input [22:0] ADDR_A, input [22:0] ADDR_B,
  input [8:0] BWE_A, input [8:0] BWE_B,
  input [22:0] CAS_IN_ADDR_A, input [22:0] CAS_IN_ADDR_B,
  input [8:0] CAS_IN_BWE_A, input [8:0] CAS_IN_BWE_B,
  input CAS_IN_DBITERR_A, input CAS_IN_DBITERR_B,
  input [71:0] CAS_IN_DIN_A, input [71:0] CAS_IN_DIN_B,
  input [71:0] CAS_IN_DOUT_A, input [71:0] CAS_IN_DOUT_B,
  input CAS_IN_EN_A, input CAS_IN_EN_B,
  input CAS_IN_RDACCESS_A, input CAS_IN_RDACCESS_B,
  input CAS_IN_RDB_WR_A, input CAS_IN_RDB_WR_B,
  input CAS_IN_SBITERR_A, input CAS_IN_SBITERR_B,
  input CLK,
  input [71:0] DIN_A, input [71:0] DIN_B,
  input EN_A, input EN_B,
  input INJECT_DBITERR_A, input INJECT_DBITERR_B,
  input INJECT_SBITERR_A, input INJECT_SBITERR_B,
  input OREG_CE_A, input OREG_CE_B,
  input OREG_ECC_CE_A, input OREG_ECC_CE_B,
  input RDB_WR_A, input RDB_WR_B,
  input RST_A, input RST_B,
  input SLEEP
);
  reg [71:0] mem [0:4095];
  reg [71:0] dout_a = 72'd0;
  reg [71:0] dout_b = 72'd0;
  integer i;

  initial begin
    for (i = 0; i < 4096; i = i + 1) mem[i] = 72'd0;
    if (CASCADE_ORDER_A != "NONE" || CASCADE_ORDER_B != "NONE" ||
        OREG_A != "FALSE" || OREG_B != "FALSE" || IREG_PRE_A != "FALSE" || IREG_PRE_B != "FALSE" ||
        EN_ECC_RD_A != "FALSE" || EN_ECC_RD_B != "FALSE" || EN_ECC_WR_A != "FALSE" || EN_ECC_WR_B != "FALSE" ||
        RST_MODE_A != "SYNC" || RST_MODE_B != "SYNC" ||
        IS_CLK_INVERTED || IS_EN_A_INVERTED || IS_EN_B_INVERTED || IS_RDB_WR_A_INVERTED ||
        IS_RDB_WR_B_INVERTED || IS_RST_A_INVERTED || IS_RST_B_INVERTED)
      $fatal(1, "URAM288_stub: unsupported parameter configuration");
  end

  function [71:0] merge(input [71:0] old, input [71:0] din, input [8:0] bwe, input interleaved);
    integer b;
    begin
      merge = old;
      for (b = 0; b < 8; b = b + 1) begin
        if (bwe[b]) begin
          merge[8*b +: 8] = din[8*b +: 8];
          if (interleaved) merge[64 + b] = din[64 + b];
        end
      end
      if (!interleaved && bwe[8]) merge[71:64] = din[71:64];
    end
  endfunction

  always @(posedge CLK) begin
    // ---- port A (first) ----
    if (RST_A) dout_a <= 72'd0;
    else if (EN_A) begin
      if (RDB_WR_A) mem[ADDR_A[11:0]] = merge(mem[ADDR_A[11:0]], DIN_A, BWE_A, BWE_MODE_A == "PARITY_INTERLEAVED");
      else dout_a <= mem[ADDR_A[11:0]];
    end
    // ---- port B (second) ----
    if (RST_B) dout_b <= 72'd0;
    else if (EN_B) begin
      if (RDB_WR_B) mem[ADDR_B[11:0]] = merge(mem[ADDR_B[11:0]], DIN_B, BWE_B, BWE_MODE_B == "PARITY_INTERLEAVED");
      else dout_b <= mem[ADDR_B[11:0]];
    end
  end

  assign DOUT_A = dout_a;
  assign DOUT_B = dout_b;
  assign {CAS_OUT_ADDR_A, CAS_OUT_ADDR_B, CAS_OUT_BWE_A, CAS_OUT_BWE_B} = 64'd0;
  assign {CAS_OUT_DBITERR_A, CAS_OUT_DBITERR_B, CAS_OUT_SBITERR_A, CAS_OUT_SBITERR_B} = 4'd0;
  assign {CAS_OUT_DIN_A, CAS_OUT_DIN_B, CAS_OUT_DOUT_A, CAS_OUT_DOUT_B} = 288'd0;
  assign {CAS_OUT_EN_A, CAS_OUT_EN_B, CAS_OUT_RDACCESS_A, CAS_OUT_RDACCESS_B} = 4'd0;
  assign {CAS_OUT_RDB_WR_A, CAS_OUT_RDB_WR_B} = 2'd0;
  assign {DBITERR_A, DBITERR_B, SBITERR_A, SBITERR_B} = 4'd0;
  assign RDACCESS_A = 1'b0;
  assign RDACCESS_B = 1'b0;
endmodule
