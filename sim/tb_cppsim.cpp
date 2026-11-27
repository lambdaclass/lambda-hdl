#include <cstdio>
#include <cstdlib>
#include <cstdint>

#include "../gen/Sim_PipelinedMAC4.hpp"
#include "../gen/Sim_GuardedFIFO4.hpp"
#include "../gen/Sim_SyncBRAM256.hpp"
#include "../gen/Sim_DualCoreTop.hpp"
#include "../gen/Sim_SkidBuffer32.hpp"
#include "../gen/Sim_RRArbiter4.hpp"
#include "../gen/golden_vectors.h"

static int test_mac() {
  Sim_PipelinedMAC4 dut;
  dut.reset();
  int n = sizeof(kMACVectors) / sizeof(kMACVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kMACVectors[i];
    dut.a = v.a; dut.b = v.b; dut.c = v.c;
    dut.eval();
    if (dut.out != v.exp_out) {
      std::printf("[FAIL] CppSim PipelinedMAC4 cyc %d: got %llu exp %u\n", i, (unsigned long long)dut.out, v.exp_out);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim PipelinedMAC4 : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_fifo() {
  Sim_GuardedFIFO4 dut;
  dut.reset();
  int n = sizeof(kFIFOVectors) / sizeof(kFIFOVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kFIFOVectors[i];
    dut.enq_valid = v.enq_valid; dut.enq_data = v.enq_data; dut.deq_ready = v.deq_ready;
    dut.eval();
    if ((uint8_t)dut.enq_ready != v.exp_enq_ready || (uint8_t)dut.deq_valid != v.exp_deq_valid ||
        dut.deq_data != v.exp_deq_data || dut.occ != v.exp_occ) {
      std::printf("[FAIL] CppSim GuardedFIFO4 cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim GuardedFIFO4  : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_bram() {
  Sim_SyncBRAM256 dut;
  dut.reset();
  int n = sizeof(kBRAMVectors) / sizeof(kBRAMVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kBRAMVectors[i];
    dut.r_addr = v.r_addr; dut.w_en = v.w_en; dut.w_addr = v.w_addr; dut.w_data = v.w_data;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] CppSim SyncBRAM256 cyc %d: got 0x%llx exp 0x%x\n", i, (unsigned long long)dut.r_data, v.exp_r_data);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim SyncBRAM256   : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_dual() {
  Sim_DualCoreTop dut;
  dut.reset();
  int n = sizeof(kDualVectors) / sizeof(kDualVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kDualVectors[i];
    for (int k = 0; k < 4; ++k) {
      dut.a0[k] = v.a0[k]; dut.w0[k] = v.w0[k];
      dut.a1[k] = v.a1[k]; dut.w1[k] = v.w1[k];
    }
    dut.acc_en = v.acc_en; dut.acc_clr = v.acc_clr;
    dut.eval();
    if (dut.core0_acc != v.exp_c0 || dut.core1_acc != v.exp_c1 ||
        dut.total_acc != v.exp_total_acc || dut.total_dot != v.exp_total_dot) {
      std::printf("[FAIL] CppSim DualCoreTop cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim DualCoreTop   : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_skid() {
  Sim_SkidBuffer32 dut;
  dut.reset();
  int n = sizeof(kSkidVectors) / sizeof(kSkidVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kSkidVectors[i];
    dut.in_valid = v.in_valid; dut.in_data = v.in_data; dut.out_ready = v.out_ready;
    dut.eval();
    if ((uint8_t)dut.in_ready != v.exp_in_ready || (uint8_t)dut.out_valid != v.exp_out_valid ||
        dut.out_data != v.exp_out_data) {
      std::printf("[FAIL] CppSim SkidBuffer32 cyc %d: got (ir=%d ov=%d od=0x%llx) exp (ir=%u ov=%u od=0x%x)\n",
                  i, dut.in_ready, dut.out_valid, (unsigned long long)dut.out_data,
                  v.exp_in_ready, v.exp_out_valid, v.exp_out_data);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim SkidBuffer32  : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_arb() {
  Sim_RRArbiter4 dut;
  dut.reset();
  int n = sizeof(kArbVectors) / sizeof(kArbVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kArbVectors[i];
    dut.req = v.req; dut.gnt_en = v.gnt_en;
    dut.eval();
    if ((uint8_t)dut.grant_valid != v.exp_grant_valid || dut.grant_id != v.exp_grant_id) {
      std::printf("[FAIL] CppSim RRArbiter4 cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim RRArbiter4    : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

int main() {
  int rc = 0;
  rc |= test_mac();
  rc |= test_fifo();
  rc |= test_bram();
  rc |= test_dual();
  rc |= test_skid();
  rc |= test_arb();
  if (rc == 0) {
    std::printf("=== ALL 6 LAMBDA-HDL NATIVE C++17 SIMULATORS PASSED BIT-FOR-BIT ===\n");
  }
  return rc;
}
