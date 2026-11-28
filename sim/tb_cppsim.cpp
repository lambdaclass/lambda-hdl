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
#include "../gen/Sim_DirectMappedCache16.hpp"
#include "../gen/Sim_SplitToAXI4Bridge.hpp"
#include "../gen/Sim_AsyncFIFO4DualClk.hpp"
#include "../gen/Sim_WideProbe.hpp"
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

static int test_cache() {
  Sim_DirectMappedCache16 dut;
  dut.reset();
  int n = sizeof(kCacheVectors) / sizeof(kCacheVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kCacheVectors[i];
    dut.cpu_req_valid = v.req_v; dut.cpu_req_we = v.req_we;
    dut.cpu_req_addr = v.req_addr; dut.cpu_req_wdata = v.req_wdata;
    dut.mem_resp_valid = v.mem_v; dut.mem_resp_data = v.mem_d;
    dut.eval();
    if ((uint8_t)dut.cpu_req_ready != v.exp_rdy || (uint8_t)dut.cpu_resp_valid != v.exp_resp_v ||
        dut.cpu_resp_data != v.exp_resp_d || (uint8_t)dut.cpu_resp_hit != v.exp_hit ||
        (uint8_t)dut.mem_req_valid != v.exp_mem_req ||
        (v.exp_mem_req && (dut.mem_req_we != v.exp_mem_we ||
         dut.mem_req_addr != v.exp_mem_addr || dut.mem_req_wdata != v.exp_mem_wdata))) {
      std::printf("[FAIL] CppSim DirectMappedCache16 cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim Cache16       : %d/%d cycles matched Lean semantics bit-for-bit\n", n, n);
  return 0;
}

static int test_axi4_128b() {
  Sim_SplitToAXI4Bridge dut;
  dut.reset();
  int n = sizeof(kAXI4BridgeVectors) / sizeof(kAXI4BridgeVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kAXI4BridgeVectors[i];
    dut.req_valid = v.rv; dut.req_we = v.we; dut.req_burst = v.br;
    dut.req_addr = v.addr; dut.req_tag = 0x15; dut.req_wmask = 0xF;
    dut.req_wdata0 = v.wd0; dut.req_wdata1 = v.wd1; dut.req_wdata2 = v.wd2; dut.req_wdata3 = v.wd3;
    dut.m_axi_awready = v.awr; dut.m_axi_wready = v.wr; dut.m_axi_arready = 1;
    dut.m_axi_rvalid = v.rval; dut.m_axi_rid = 0x15; dut.m_axi_rlast = 1;
    uint64_t rlo = ((uint64_t)0xBBBB0002ULL << 32) | (uint64_t)v.rd0;
    uint64_t rhi = ((uint64_t)v.rd3 << 32) | (uint64_t)0xCCCC0003ULL;
    dut.m_axi_rdata = WideBV<128>::from_words({rlo, rhi});
    dut.eval();
    if ((uint8_t)dut.m_axi_awvalid != v.exp_awv || (uint8_t)dut.m_axi_wvalid != v.exp_wv ||
        dut.m_axi_wdata.word(0) != v.exp_wlo || dut.m_axi_wdata.word(1) != v.exp_whi ||
        dut.resp_d0 != v.exp_d0 || dut.resp_d3 != v.exp_d3) {
      std::printf("[FAIL] CppSim SplitToAXI4Bridge (128b) cyc %d\n", i);
      return 1;
    }
    dut.tick();
  }
  std::printf("[PASS] CppSim AXI4Bridge128 : %d/%d cycles (WideBV<128>) matched Lean bit-for-bit\n", n, n);
  return 0;
}

static int test_dualclk_async() {
  Sim_AsyncFIFO4DualClk dut;
  dut.reset();
  int n = sizeof(kDualClkVectors) / sizeof(kDualClkVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kDualClkVectors[i];
    dut.wr_valid = v.wr_v; dut.wr_data = v.wr_d; dut.rd_ready = v.rd_r;
    dut.eval();
    if ((uint8_t)dut.wr_ready != v.exp_wr_r || (uint8_t)dut.rd_valid != v.exp_rd_v ||
        dut.rd_data != v.exp_rd_d) {
      std::printf("[FAIL] CppSim AsyncFIFO4DualClk (3:2 async ratio) cyc %d\n", i);
      return 1;
    }
    if (v.is_wr) dut.tick_wr(); else dut.tick_rd();
  }
  std::printf("[PASS] CppSim AsyncFIFO 3:2 : %d/%d async multi-clock ticks matched Lean bit-for-bit\n", n, n);
  return 0;
}

static int test_wide_probe() {
  Sim_WideProbe dut;
  dut.reset();
  // sext 65->70 on bit 64 set (1 << 64): high limb MUST be 0x3f (sign-extended!), NOT 0x01!
  dut.x65 = WideBV<65>::from_words({0ULL, 1ULL});
  // Wide shift count with upper limb nonzero (1 << 64): MUST saturate to 0, NOT shift by 0!
  dut.sh70 = WideBV<70>::from_words({0ULL, 1ULL});
  dut.w_en = true;
  dut.w_data = WideBV<128>::from_words({0xDEADBEEFCAFEBABEULL, 0x123456789ABCDEF0ULL});
  dut.eval();
  if (dut.sext70.word(0) != 0ULL || dut.sext70.word(1) != 0x3fULL) {
    std::printf("[FAIL] WideProbe sext(65->70): got {0x%llx, 0x%llx}, expected {0, 0x3f}\n",
                (unsigned long long)dut.sext70.word(0), (unsigned long long)dut.sext70.word(1));
    return 1;
  }
  if (dut.shl70.word(0) != 0ULL || dut.shl70.word(1) != 0ULL) {
    std::printf("[FAIL] WideProbe wide shift saturation failed\n");
    return 1;
  }
  dut.tick(); // writes 128-bit word into BRAM[0], rdata gets old 0
  dut.w_en = false;
  dut.tick(); // reads 128-bit word from BRAM[0]
  if (dut.ram_rd.word(0) != 0xDEADBEEFCAFEBABEULL || dut.ram_rd.word(1) != 0x123456789ABCDEF0ULL) {
    std::printf("[FAIL] WideProbe 128-bit BRAM readback mismatch\n");
    return 1;
  }
  std::printf("[PASS] CppSim WideProbe     : WideBV sext(65->70), wide shift saturation & 128-bit BRAM passed!\n");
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
  rc |= test_cache();
  rc |= test_axi4_128b();
  rc |= test_dualclk_async();
  rc |= test_wide_probe();
  if (rc == 0) {
    std::printf("=== ALL 16 LAMBDA-HDL NATIVE C++17 SIMULATORS (INCL. 128B, WIDEBV SEXT & 3:2 ASYNC) PASSED ===\n");
  }
  return rc;
}
