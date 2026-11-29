// Simulation model of the UltraScale+ BUFGCE (CE_TYPE = "SYNC"): CE is sampled while I is low,
// so O carries whole clock pulses only. Used only by the local harness simulation.
module BUFGCE #(parameter CE_TYPE = "SYNC", parameter [0:0] IS_CE_INVERTED = 1'b0,
                parameter [0:0] IS_I_INVERTED = 1'b0) (input wire I, input wire CE, output wire O);
  reg ce_q = 1'b0;
  always @(negedge I) ce_q <= CE;
  assign O = I & ce_q;
endmodule
