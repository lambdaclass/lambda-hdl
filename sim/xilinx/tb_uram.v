// Fail-closed co-simulation: URAMScratchpad (URAM288 blackbox + URAM288_stub.v) vs.
// URAMInferred (portable memBRAM RTL) vs. an in-testbench read-first golden model.
// Random traffic is concentrated on 16 addresses to force same-cycle read/write collisions.
// Prints "URAM COSIM PASS" only if every checked read matches; $fatal otherwise.
`timescale 1ns/1ps
module tb_uram;
  reg clock = 0, reset = 1;
  reg rd_en = 0, wr_en = 0;
  reg [11:0] rd_addr = 0, wr_addr = 0;
  reg [71:0] wr_data = 0;
  wire [71:0] q_bb, q_inf;

  URAMScratchpad dut_bb (.clock(clock), .reset(reset), .rd_en(rd_en), .rd_addr(rd_addr),
    .wr_en(wr_en), .wr_addr(wr_addr), .wr_data(wr_data), .rd_data(q_bb));
  URAMInferred dut_inf (.clock(clock), .reset(reset), .rd_en(rd_en), .rd_addr(rd_addr),
    .wr_en(wr_en), .wr_addr(wr_addr), .wr_data(wr_data), .rd_data(q_inf));

  reg [71:0] gold_mem [0:4095];
  reg        written [0:4095];
  reg [71:0] gold_q;
  reg        gold_known;
  integer i, cyc, checks, collisions;

  always #5 clock = ~clock;

  initial begin
    for (i = 0; i < 4096; i = i + 1) begin gold_mem[i] = 0; written[i] = 0; end
    gold_known = 0; checks = 0; collisions = 0;
    repeat (3) @(posedge clock);
    #1 reset = 0;
    for (cyc = 0; cyc < 40000; cyc = cyc + 1) begin
      // drive new stimulus just after the edge
      #1;
      rd_en = ($random & 3) != 0;
      wr_en = ($random & 1);
      rd_addr = (($random & 7) == 0) ? $random : ($random & 15);
      wr_addr = (($random & 7) == 0) ? $random : ($random & 15);
      wr_data = {$random, $random, $random};
      if (rd_en && wr_en && rd_addr == wr_addr) collisions = collisions + 1;
      @(posedge clock);
      // golden read-first update at this edge
      if (rd_en) begin
        gold_q = gold_mem[rd_addr];
        gold_known = written[rd_addr];
      end
      if (wr_en) begin gold_mem[wr_addr] = wr_data; written[wr_addr] = 1; end
      #1;
      if (gold_known) begin
        checks = checks + 1;
        if (q_bb !== gold_q || q_inf !== gold_q)
          $fatal(1, "URAM COSIM FAIL cyc=%0d addr=%0d bb=%h inf=%h gold=%h", cyc, rd_addr, q_bb, q_inf, gold_q);
      end
    end
    if (checks < 20000 || collisions < 300)
      $fatal(1, "URAM COSIM VACUOUS: checks=%0d collisions=%0d", checks, collisions);
    $display("URAM COSIM PASS: %0d reads checked (%0d same-address read/write collisions)", checks, collisions);
    $finish;
  end
endmodule
