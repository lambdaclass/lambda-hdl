#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <verilated.h>

#include "VPipelinedMAC4.h"
#include "VGuardedFIFO4.h"
#include "VSyncBRAM256.h"
#include "VDualCoreTop.h"
#include "VSkidBuffer32.h"
#include "VRRArbiter4.h"
#include "VSync2R1W256.h"
#include "VByteMaskBRAM256.h"
#include "VLookupROM64.h"
#include "VCombMACChain_ElasticPipe2.h"
#include "VUARTTx.h"
#include "VSPIMaster.h"
#include "VDirectMappedCache16.h"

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
    dut.a = v.a; dut.b = v.b; dut.c = v.c;
    dut.eval();
    if (dut.out != v.exp_out) {
      std::printf("[FAIL] PipelinedMAC4 cycle %d: got out=%u, expected %u\n", i, dut.out, v.exp_out);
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
    dut.enq_valid = v.enq_valid; dut.enq_data = v.enq_data; dut.deq_ready = v.deq_ready;
    dut.eval();
    if (dut.enq_ready != v.exp_enq_ready || dut.deq_valid != v.exp_deq_valid ||
        dut.deq_data != v.exp_deq_data || dut.occ != v.exp_occ) {
      std::printf("[FAIL] GuardedFIFO4 cycle %d\n", i);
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
    dut.r_addr = v.r_addr; dut.w_en = v.w_en; dut.w_addr = v.w_addr; dut.w_data = v.w_data;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] SyncBRAM256 cycle %d: got 0x%08x exp 0x%08x\n", i, dut.r_data, v.exp_r_data);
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
    dut.acc_en = v.acc_en; dut.acc_clr = v.acc_clr;
    dut.eval();
    if (dut.core0_acc != v.exp_c0 || dut.core1_acc != v.exp_c1 ||
        dut.total_acc != v.exp_total_acc || dut.total_dot != v.exp_total_dot) {
      std::printf("[FAIL] DualCoreTop cycle %d\n", i);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] DualCoreTop    : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

static int test_skid_buffer32() {
  VSkidBuffer32 dut;
  dut.reset = 1;
  dut.in_valid = 0; dut.in_data = 0; dut.out_ready = 0;
  tick(&dut);
  dut.reset = 0;

  int n = sizeof(kSkidVectors) / sizeof(kSkidVectors[0]);
  int passed = 0;
  for (int i = 0; i < n; ++i) {
    const auto& v = kSkidVectors[i];
    dut.in_valid = v.in_valid; dut.in_data = v.in_data; dut.out_ready = v.out_ready;
    dut.eval();
    if (dut.in_ready != v.exp_in_ready || dut.out_valid != v.exp_out_valid ||
        dut.out_data != v.exp_out_data) {
      std::printf("[FAIL] SkidBuffer32 cycle %d\n", i);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] SkidBuffer32   : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

static int test_rr_arbiter4() {
  VRRArbiter4 dut;
  dut.reset = 1;
  dut.req = 0; dut.gnt_en = 0;
  tick(&dut);
  dut.reset = 0;

  int n = sizeof(kArbVectors) / sizeof(kArbVectors[0]);
  int passed = 0;
  for (int i = 0; i < n; ++i) {
    const auto& v = kArbVectors[i];
    dut.req = v.req; dut.gnt_en = v.gnt_en;
    dut.eval();
    if (dut.grant_valid != v.exp_grant_valid || dut.grant_id != v.exp_grant_id) {
      std::printf("[FAIL] RRArbiter4 cycle %d\n", i);
      return 1;
    }
    passed++;
    tick(&dut);
  }
  std::printf("[PASS] RRArbiter4     : %d/%d cycles matched Lean semantics bit-for-bit\n", passed, n);
  return 0;
}

static int test_sync2r1w() {
  VSync2R1W256 dut;
  dut.reset = 1; dut.r_addr0 = 0; dut.r_addr1 = 0; dut.w_en = 0; dut.w_addr = 0; dut.w_data = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kTDPVectors) / sizeof(kTDPVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kTDPVectors[i];
    dut.r_addr0 = v.r_addr0; dut.r_addr1 = v.r_addr1;
    dut.w_en = v.w_en; dut.w_addr = v.w_addr; dut.w_data = v.w_data;
    dut.eval();
    if (dut.r_data0 != v.exp_r_data0 || dut.r_data1 != v.exp_r_data1) {
      std::printf("[FAIL] Sync2R1W256 cyc %d: got (0x%x,0x%x) exp (0x%x,0x%x)\n",
                  i, dut.r_data0, dut.r_data1, v.exp_r_data0, v.exp_r_data1);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] Sync2R1W256    : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_bmram() {
  VByteMaskBRAM256 dut;
  dut.reset = 1; dut.r_addr = 0; dut.w_en = 0; dut.w_addr = 0; dut.w_data = 0; dut.w_strb = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kBMVectors) / sizeof(kBMVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kBMVectors[i];
    dut.r_addr = v.r_addr; dut.w_en = v.w_en; dut.w_addr = v.w_addr;
    dut.w_data = v.w_data; dut.w_strb = v.w_strb;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] ByteMaskBRAM256 cyc %d: got 0x%x exp 0x%x\n", i, dut.r_data, v.exp_r_data);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] ByteMaskBRAM   : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_rom() {
  VLookupROM64 dut;
  dut.reset = 1; dut.r_addr = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kROMVectors) / sizeof(kROMVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kROMVectors[i];
    dut.r_addr = v.r_addr;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] LookupROM64 cyc %d: got 0x%x exp 0x%x\n", i, dut.r_data, v.exp_r_data);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] LookupROM64    : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_elastic_pipe() {
  VCombMACChain_ElasticPipe2 dut;
  dut.reset = 1; dut.a = 0; dut.b = 0; dut.c = 0; dut.in_valid = 0; dut.out_ready = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kElasticPipeVectors) / sizeof(kElasticPipeVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kElasticPipeVectors[i];
    dut.a = v.a; dut.b = v.b; dut.c = v.c;
    dut.in_valid = v.in_valid; dut.out_ready = v.out_ready;
    dut.eval();
    if (dut.in_ready != v.exp_in_ready || dut.out_valid != v.exp_out_valid || dut.out != v.exp_out) {
      std::printf("[FAIL] ElasticPipe2 cyc %d: got (ir=%u ov=%u out=%u) exp (ir=%u ov=%u out=%u)\n",
                  i, dut.in_ready, dut.out_valid, dut.out, v.exp_in_ready, v.exp_out_valid, v.exp_out);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] ElasticPipe2   : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_uart() {
  VUARTTx dut;
  dut.reset = 1; dut.tx_valid = 0; dut.tx_data = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kUARTVectors) / sizeof(kUARTVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kUARTVectors[i];
    dut.tx_valid = v.tx_valid; dut.tx_data = v.tx_data;
    dut.eval();
    if (dut.tx_ready != v.exp_tx_ready || dut.tx_busy != v.exp_tx_busy || dut.tx_out != v.exp_tx_out) {
      std::printf("[FAIL] UARTTx cyc %d\n", i);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] UARTTx         : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_spi() {
  VSPIMaster dut;
  dut.reset = 1; dut.start = 0; dut.tx_byte = 0; dut.miso = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kSPIVectors) / sizeof(kSPIVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kSPIVectors[i];
    dut.start = v.start; dut.tx_byte = v.tx_byte; dut.miso = v.miso;
    dut.eval();
    if (dut.sclk != v.exp_sclk || dut.mosi != v.exp_mosi || dut.cs_n != v.exp_cs_n ||
        dut.busy != v.exp_busy || dut.rx_valid != v.exp_rx_valid || dut.rx_byte != v.exp_rx_byte) {
      std::printf("[FAIL] SPIMaster cyc %d\n", i);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] SPIMaster      : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_cache() {
  VDirectMappedCache16 dut;
  dut.reset = 1; dut.cpu_req_valid = 0; dut.cpu_req_we = 0; dut.cpu_req_addr = 0;
  dut.cpu_req_wdata = 0; dut.mem_resp_valid = 0; dut.mem_resp_data = 0;
  tick(&dut);
  dut.reset = 0;
  int n = sizeof(kCacheVectors) / sizeof(kCacheVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kCacheVectors[i];
    dut.cpu_req_valid = v.req_v; dut.cpu_req_we = v.req_we;
    dut.cpu_req_addr = v.req_addr; dut.cpu_req_wdata = v.req_wdata;
    dut.mem_resp_valid = v.mem_v; dut.mem_resp_data = v.mem_d;
    dut.eval();
    if (dut.cpu_req_ready != v.exp_rdy || dut.cpu_resp_valid != v.exp_resp_v ||
        dut.cpu_resp_data != v.exp_resp_d || dut.cpu_resp_hit != v.exp_hit ||
        dut.mem_req_valid != v.exp_mem_req ||
        (v.exp_mem_req && (dut.mem_req_we != v.exp_mem_we ||
         dut.mem_req_addr != v.exp_mem_addr || dut.mem_req_wdata != v.exp_mem_wdata))) {
      std::printf("[FAIL] DirectMappedCache16 cyc %d\n", i);
      return 1;
    }
    tick(&dut);
  }
  std::printf("[PASS] Cache16        : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  int rc = 0;
  rc |= test_pipelined_mac4();
  rc |= test_guarded_fifo4();
  rc |= test_sync_bram256();
  rc |= test_dual_core_top();
  rc |= test_skid_buffer32();
  rc |= test_rr_arbiter4();
  rc |= test_sync2r1w();
  rc |= test_bmram();
  rc |= test_rom();
  rc |= test_elastic_pipe();
  rc |= test_uart();
  rc |= test_spi();
  rc |= test_cache();
  if (rc == 0) {
    std::printf("=== ALL 13 LAMBDA-HDL DESIGNS PASSED BIT-FOR-BIT VERIFICATION ===\n");
  }
  return rc;
}
