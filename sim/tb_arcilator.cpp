#include <chrono>
#include <cstdio>
#include <cstdint>

#include "../gen/Arc_PipelinedMAC4.h"
#include "../gen/Arc_GuardedFIFO4.h"
#include "../gen/Arc_SkidBuffer32.h"
#include "../gen/Arc_RRArbiter4.h"
#include "../gen/Arc_UARTTx.h"
#include "../gen/Arc_SPIMaster.h"
#include "../gen/golden_vectors.h"

template <typename DUT>
static inline void arc_tick(DUT& dut) {
  dut.set_clock(0);
  dut.eval();
  dut.set_clock(1);
  dut.eval();
  dut.set_clock(0);
  dut.eval();
}

static int test_arc_mac() {
  ArcPipelinedMAC4 dut;
  dut.set_reset(1);
  arc_tick(dut);
  dut.set_reset(0);
  int n = sizeof(kMACVectors) / sizeof(kMACVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kMACVectors[i];
    dut.set_a(v.a); dut.set_b(v.b); dut.set_c(v.c);
    dut.eval();
    if (dut.get_out() != v.exp_out) {
      std::printf("[FAIL] arcilator PipelinedMAC4 cyc %d: got %u exp %u\n", i, dut.get_out(), v.exp_out);
      return 1;
    }
    arc_tick(dut);
  }
  // Measure native LLVM-compiled throughput over 1,000,000 cycles!
  const int benchCycles = 1000000;
  auto t0 = std::chrono::steady_clock::now();
  uint32_t acc = 0;
  for (int c = 0; c < benchCycles; ++c) {
    dut.set_a((uint32_t)c); dut.set_b((uint32_t)(c ^ 0x55)); dut.set_c(acc);
    arc_tick(dut);
    acc ^= dut.get_out();
  }
  auto t1 = std::chrono::steady_clock::now();
  double sec = std::chrono::duration<double>(t1 - t0).count();
  double mhz = (benchCycles / sec) / 1e6;
  std::printf("[PASS] arcilator PipelinedMAC4 : %d/%d bit-exact | %.2f MHz sim (sink=0x%08x)\n", n, n, mhz, acc);
  return 0;
}

static int test_arc_fifo() {
  ArcGuardedFIFO4 dut;
  dut.set_reset(1);
  arc_tick(dut);
  dut.set_reset(0);
  int n = sizeof(kFIFOVectors) / sizeof(kFIFOVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kFIFOVectors[i];
    dut.set_enq_valid(v.enq_valid); dut.set_enq_data(v.enq_data); dut.set_deq_ready(v.deq_ready);
    dut.eval();
    if (dut.get_enq_ready() != v.exp_enq_ready || dut.get_deq_valid() != v.exp_deq_valid ||
        dut.get_deq_data() != v.exp_deq_data || dut.get_occ() != v.exp_occ) {
      std::printf("[FAIL] arcilator GuardedFIFO4 cyc %d\n", i);
      return 1;
    }
    arc_tick(dut);
  }
  std::printf("[PASS] arcilator GuardedFIFO4  : %d/%d bit-exact\n", n, n);
  return 0;
}

static int test_arc_skid() {
  ArcSkidBuffer32 dut;
  dut.set_reset(1);
  arc_tick(dut);
  dut.set_reset(0);
  int n = sizeof(kSkidVectors) / sizeof(kSkidVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kSkidVectors[i];
    dut.set_in_valid(v.in_valid); dut.set_in_data(v.in_data); dut.set_out_ready(v.out_ready);
    dut.eval();
    if (dut.get_in_ready() != v.exp_in_ready || dut.get_out_valid() != v.exp_out_valid ||
        dut.get_out_data() != v.exp_out_data) {
      std::printf("[FAIL] arcilator SkidBuffer32 cyc %d\n", i);
      return 1;
    }
    arc_tick(dut);
  }
  std::printf("[PASS] arcilator SkidBuffer32  : %d/%d bit-exact\n", n, n);
  return 0;
}

static int test_arc_arb() {
  ArcRRArbiter4 dut;
  dut.set_reset(1);
  arc_tick(dut);
  dut.set_reset(0);
  int n = sizeof(kArbVectors) / sizeof(kArbVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kArbVectors[i];
    dut.set_req(v.req); dut.set_gnt_en(v.gnt_en);
    dut.eval();
    if (dut.get_grant_valid() != v.exp_grant_valid || dut.get_grant_id() != v.exp_grant_id) {
      std::printf("[FAIL] arcilator RRArbiter4 cyc %d\n", i);
      return 1;
    }
    arc_tick(dut);
  }
  std::printf("[PASS] arcilator RRArbiter4    : %d/%d bit-exact\n", n, n);
  return 0;
}

static int test_arc_uart() {
  ArcUARTTx dut;
  dut.set_reset(1);
  arc_tick(dut);
  dut.set_reset(0);
  int n = sizeof(kUARTVectors) / sizeof(kUARTVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kUARTVectors[i];
    dut.set_tx_valid(v.tx_valid); dut.set_tx_data(v.tx_data);
    dut.eval();
    if (dut.get_tx_ready() != v.exp_tx_ready || dut.get_tx_busy() != v.exp_tx_busy ||
        dut.get_tx_out() != v.exp_tx_out) {
      std::printf("[FAIL] arcilator UARTTx cyc %d\n", i);
      return 1;
    }
    arc_tick(dut);
  }
  std::printf("[PASS] arcilator UARTTx        : %d/%d bit-exact\n", n, n);
  return 0;
}

static int test_arc_spi() {
  ArcSPIMaster dut;
  dut.set_reset(1);
  arc_tick(dut);
  dut.set_reset(0);
  int n = sizeof(kSPIVectors) / sizeof(kSPIVectors[0]);
  for (int i = 0; i < n; ++i) {
    const auto& v = kSPIVectors[i];
    dut.set_start(v.start); dut.set_tx_byte(v.tx_byte); dut.set_miso(v.miso);
    dut.eval();
    if (dut.get_sclk() != v.exp_sclk || dut.get_mosi() != v.exp_mosi ||
        dut.get_cs_n() != v.exp_cs_n || dut.get_busy() != v.exp_busy ||
        dut.get_rx_valid() != v.exp_rx_valid || dut.get_rx_byte() != v.exp_rx_byte) {
      std::printf("[FAIL] arcilator SPIMaster cyc %d\n", i);
      return 1;
    }
    arc_tick(dut);
  }
  std::printf("[PASS] arcilator SPIMaster     : %d/%d bit-exact\n", n, n);
  return 0;
}

int main() {
  int rc = 0;
  rc |= test_arc_mac();
  rc |= test_arc_fifo();
  rc |= test_arc_skid();
  rc |= test_arc_arb();
  rc |= test_arc_uart();
  rc |= test_arc_spi();
  if (rc == 0) {
    std::printf("=== ALL 6 NATIVE COMPILED CIRCT ARCILATOR LLVM MODELS PASSED BIT-FOR-BIT ===\n");
  }
  return rc;
}
