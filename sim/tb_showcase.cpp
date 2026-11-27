#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <verilated.h>

#include "VPipelinedMAC4.h"
#include "VGuardedFIFO4.h"
#include "VSyncBRAM256.h"
#include "VDualCoreTop.h"

#include "../gen/golden_vectors.h"

template <typename DUT>
static void tick(DUT* dut) {
  dut->clock = 0;
  dut->eval();
  dut->clock = 1;
  dut->eval();
  dut->clock = 0;
  dut->eval();
}

static int test_pipelined_mac4() {
  VPipelinedMAC4 dut;
  dut.reset = 1;
  dut.a = 0; dut.b = 0; dut.c = 0;
  tick(&dut);
  dut.reset = 0;

  int n = sizeof(kMACVectors) / sizeof(kMACVectors[0]);
  int passed = 0;
  for (int i = 0; i < n; ++i) {
    const auto& v = kMACVectors[i];
    dut.a = v.a;
    dut.b = v.b;
    dut.c = v.c;
    dut.eval();
    if (dut.out != v.exp_out) {
      std::printf("[FAIL] PipelinedMAC4 cycle %d: got out=%u, expected %u\n",
                  i, dut.out, v.exp_out);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] PipelinedMAC4  : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

static int test_guarded_fifo4() {
  VGuardedFIFO4 dut;
  dut.reset = 1;
  dut.enq_valid = 0; dut.enq_data = 0; dut.deq_ready = 0;
  tick(&dut);
  dut.reset = 0;

  int n = sizeof(kFIFOVectors) / sizeof(kFIFOVectors[0]);
  int passed = 0;
  for (int i = 0; i < n; ++i) {
    const auto& v = kFIFOVectors[i];
    dut.enq_valid = v.enq_valid;
    dut.enq_data  = v.enq_data;
    dut.deq_ready = v.deq_ready;
    dut.eval();
    if (dut.enq_ready != v.exp_enq_ready ||
        dut.deq_valid != v.exp_deq_valid ||
        dut.deq_data  != v.exp_deq_data  ||
        dut.occ       != v.exp_occ) {
      std::printf("[FAIL] GuardedFIFO4 cycle %d: got (er=%u dv=%u dd=0x%08x occ=%u), expected (er=%u dv=%u dd=0x%08x occ=%u)\n",
                  i, dut.enq_ready, dut.deq_valid, dut.deq_data, dut.occ,
                  v.exp_enq_ready, v.exp_deq_valid, v.exp_deq_data, v.exp_occ);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] GuardedFIFO4   : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

static int test_sync_bram256() {
  VSyncBRAM256 dut;
  dut.reset = 1;
  dut.r_addr = 0; dut.w_en = 0; dut.w_addr = 0; dut.w_data = 0;
  tick(&dut);
  dut.reset = 0;

  int n = sizeof(kBRAMVectors) / sizeof(kBRAMVectors[0]);
  int passed = 0;
  for (int i = 0; i < n; ++i) {
    const auto& v = kBRAMVectors[i];
    dut.r_addr = v.r_addr;
    dut.w_en   = v.w_en;
    dut.w_addr = v.w_addr;
    dut.w_data = v.w_data;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] SyncBRAM256 cycle %d: got r_data=0x%08x, expected 0x%08x\n",
                  i, dut.r_data, v.exp_r_data);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] SyncBRAM256    : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

static int test_dual_core_top() {
  VDualCoreTop dut;
  dut.reset = 1;
  dut.acc_en = 0; dut.acc_clr = 0;
  dut.a0_0 = dut.a0_1 = dut.a0_2 = dut.a0_3 = 0;
  dut.w0_0 = dut.w0_1 = dut.w0_2 = dut.w0_3 = 0;
  dut.a1_0 = dut.a1_1 = dut.a1_2 = dut.a1_3 = 0;
  dut.w1_0 = dut.w1_1 = dut.w1_2 = dut.w1_3 = 0;
  tick(&dut);
  dut.reset = 0;

  int n = sizeof(kDualVectors) / sizeof(kDualVectors[0]);
  int passed = 0;
  for (int i = 0; i < n; ++i) {
    const auto& v = kDualVectors[i];
    dut.a0_0 = v.a0[0]; dut.a0_1 = v.a0[1]; dut.a0_2 = v.a0[2]; dut.a0_3 = v.a0[3];
    dut.w0_0 = v.w0[0]; dut.w0_1 = v.w0[1]; dut.w0_2 = v.w0[2]; dut.w0_3 = v.w0[3];
    dut.a1_0 = v.a1[0]; dut.a1_1 = v.a1[1]; dut.a1_2 = v.a1[2]; dut.a1_3 = v.a1[3];
    dut.w1_0 = v.w1[0]; dut.w1_1 = v.w1[1]; dut.w1_2 = v.w1[2]; dut.w1_3 = v.w1[3];
    dut.acc_en  = v.acc_en;
    dut.acc_clr = v.acc_clr;
    dut.eval();
    if (dut.core0_acc != v.exp_c0 ||
        dut.core1_acc != v.exp_c1 ||
        dut.total_acc != v.exp_total_acc ||
        dut.total_dot != v.exp_total_dot) {
      std::printf("[FAIL] DualCoreTop cycle %d: got (c0=%u c1=%u tot=%u dot=%u), expected (c0=%u c1=%u tot=%u dot=%u)\n",
                  i, dut.core0_acc, dut.core1_acc, dut.total_acc, dut.total_dot,
                  v.exp_c0, v.exp_c1, v.exp_total_acc, v.exp_total_dot);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] DualCoreTop    : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  int rc = 0;
  rc |= test_pipelined_mac4();
  rc |= test_guarded_fifo4();
  rc |= test_sync_bram256();
  rc |= test_dual_core_top();
  if (rc == 0) {
    std::printf("=== ALL 4 LAMBDA-HDL SHOWCASE DESIGNS PASSED BIT-FOR-BIT VERIFICATION ===\n");
  }
  return rc;
}
