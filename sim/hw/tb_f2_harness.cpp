// Executes an f2_replay.py command list against the Verilated F2 harness (lhw_harness).
// Same command list as on hardware, so a pass here validates the harness before an AFI build.
#include "Vlhw_harness.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <sstream>
#include <string>

static Vlhw_harness* t;
static uint64_t cyc = 0;
static void tick() { t->clk = 0; t->eval(); t->clk = 1; t->eval(); ++cyc; }

static void wr(uint32_t a, uint32_t v) {
  t->awaddr = a; t->awvalid = 1; t->wdata = v; t->wvalid = 1; t->bready = 1;
  bool aw = false, w = false;
  for (int i = 0; i < 64 && !(aw && w); ++i) {
    t->eval();
    bool awr = t->awready, wrr = t->wready;
    tick();
    if (awr && !aw) { aw = true; t->awvalid = 0; }
    if (wrr && !w) { w = true; t->wvalid = 0; }
  }
  for (int i = 0; i < 64; ++i) { t->eval(); if (t->bvalid) { tick(); break; } tick(); }
  t->bready = 0;
  for (int i = 0; i < 4; ++i) tick();  // let any STEP pulse and combinational outputs settle
}

static uint32_t rd(uint32_t a) {
  t->araddr = a; t->arvalid = 1; t->rready = 1;
  for (int i = 0; i < 64; ++i) { t->eval(); bool r = t->arready; tick(); if (r) break; }
  t->arvalid = 0;
  uint32_t v = 0;
  for (int i = 0; i < 64; ++i) { t->eval(); if (t->rvalid) { v = t->rdata; tick(); break; } tick(); }
  t->rready = 0;
  return v;
}

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  t = new Vlhw_harness;
  t->rst_n = 0; for (int i = 0; i < 8; ++i) tick(); t->rst_n = 1; tick();
  std::ifstream in(argv[argc - 1]);
  std::string line; long checked = 0, fails = 0;
  while (std::getline(in, line)) {
    std::istringstream ss(line); std::string op; ss >> op;
    if (op == "W") { std::string a, v; ss >> a >> v; wr(std::stoul(a, nullptr, 16), std::stoul(v, nullptr, 16)); }
    else if (op == "S") wr(0x10, 1);
    else if (op == "R") {
      std::string a, e, m, tag; ss >> a >> e >> m >> tag; ++checked;
      uint32_t got = rd(std::stoul(a, nullptr, 16)) & std::stoul(m, nullptr, 16);
      if (got != std::stoul(e, nullptr, 16)) {
        if (fails < 10) std::printf("  [SIM FAIL] %s expected %s got 0x%x\n", tag.c_str(), e.c_str(), got);
        ++fails;
      }
    }
  }
  std::printf("[tb_f2_harness] %ld checked reads, %ld mismatches (%llu clk cycles)\n", checked, fails,
              (unsigned long long)cyc);
  delete t;
  return fails ? 1 : 0;
}
