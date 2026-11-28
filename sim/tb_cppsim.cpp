#include <cstdio>
#include <cstdlib>
#include <cstdint>

#include "../gen/Sim_PipelinedMAC4.hpp"
#include "../gen/Sim_GuardedFIFO4.hpp"
#include "../gen/Sim_SyncBRAM256.hpp"
#include "../gen/Sim_DualCoreTop.hpp"
#include "../gen/Sim_SkidBuffer32.hpp"
#include "../gen/Sim_RRArbiter4.hpp"
#include "../gen/Sim_Sync2R1W256.hpp"
#include "../gen/Sim_ByteMaskBRAM256.hpp"
#include "../gen/Sim_LookupROM64.hpp"
#include "../gen/Sim_CombMACChain_ElasticPipe2.hpp"
#include "../gen/Sim_UARTTx.hpp"
#include "../gen/Sim_SPIMaster.hpp"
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

static int test_tdp() {
  Sim_Sync2R1W256 dut;
  dut.reset();
  int n = sizeof(kTDPVectors) / sizeof(kTDPVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kTDPVectors[i];
    dut.r_addr0 = v.r_addr0; dut.r_addr1 = v.r_addr1;
    dut.w_en = v.w_en; dut.w_addr = v.w_addr; dut.w_data = v.w_data;
    dut.eval();
    if (dut.r_data0 != v.exp_r_data0 || dut.r_data1 != v.exp_r_data1) {
      std::printf("[FAIL] CppSim Sync2R1W256 cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim Sync2R1W256   : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_bmram() {
  Sim_ByteMaskBRAM256 dut;
  dut.reset();
  int n = sizeof(kBMVectors) / sizeof(kBMVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kBMVectors[i];
    dut.r_addr = v.r_addr; dut.w_en = v.w_en; dut.w_addr = v.w_addr;
    dut.w_data = v.w_data; dut.w_strb = v.w_strb;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] CppSim ByteMaskBRAM256 cyc %d: got 0x%llx exp 0x%x\n", i, (unsigned long long)dut.r_data, v.exp_r_data);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim ByteMaskBRAM  : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_rom() {
  Sim_LookupROM64 dut;
  dut.reset();
  int n = sizeof(kROMVectors) / sizeof(kROMVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kROMVectors[i];
    dut.r_addr = v.r_addr;
    dut.eval();
    if (dut.r_data != v.exp_r_data) {
      std::printf("[FAIL] CppSim LookupROM64 cyc %d: got 0x%llx exp 0x%x\n", i, (unsigned long long)dut.r_data, v.exp_r_data);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim LookupROM64   : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_elastic_pipe() {
  Sim_CombMACChain_ElasticPipe2 dut;
  dut.reset();
  int n = sizeof(kElasticPipeVectors) / sizeof(kElasticPipeVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kElasticPipeVectors[i];
    dut.a = v.a; dut.b = v.b; dut.c = v.c;
    dut.in_valid = v.in_valid; dut.out_ready = v.out_ready;
    dut.eval();
    if ((uint8_t)dut.in_ready != v.exp_in_ready || (uint8_t)dut.out_valid != v.exp_out_valid ||
        dut.out != v.exp_out) {
      std::printf("[FAIL] CppSim ElasticPipe2 cyc %d: got (ir=%d ov=%d out=%llu) exp (ir=%u ov=%u out=%u)\n",
                  i, dut.in_ready, dut.out_valid, (unsigned long long)dut.out,
                  v.exp_in_ready, v.exp_out_valid, v.exp_out);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim ElasticPipe2  : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_uart() {
  Sim_UARTTx dut;
  dut.reset();
  int n = sizeof(kUARTVectors) / sizeof(kUARTVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kUARTVectors[i];
    dut.tx_valid = v.tx_valid; dut.tx_data = v.tx_data;
    dut.eval();
    if ((uint8_t)dut.tx_ready != v.exp_tx_ready || (uint8_t)dut.tx_busy != v.exp_tx_busy ||
        (uint8_t)dut.tx_out != v.exp_tx_out) {
      std::printf("[FAIL] CppSim UARTTx cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim UARTTx        : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_spi() {
  Sim_SPIMaster dut;
  dut.reset();
  int n = sizeof(kSPIVectors) / sizeof(kSPIVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kSPIVectors[i];
    dut.start = v.start; dut.tx_byte = v.tx_byte; dut.miso = v.miso;
    dut.eval();
    if ((uint8_t)dut.sclk != v.exp_sclk || (uint8_t)dut.mosi != v.exp_mosi ||
        (uint8_t)dut.cs_n != v.exp_cs_n || (uint8_t)dut.busy != v.exp_busy ||
        (uint8_t)dut.rx_valid != v.exp_rx_valid || dut.rx_byte != v.exp_rx_byte) {
      std::printf("[FAIL] CppSim SPIMaster cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim SPIMaster     : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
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
  rc |= test_tdp();
  rc |= test_bmram();
  rc |= test_rom();
  rc |= test_elastic_pipe();
  rc |= test_uart();
  rc |= test_spi();
  if (rc == 0) {
    std::printf("=== ALL 12 LAMBDA-HDL NATIVE C++17 SIMULATORS PASSED BIT-FOR-BIT ===\n");
  }
  return rc;
}
