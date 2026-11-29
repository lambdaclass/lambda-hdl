.PHONY: all build gen firtool cppsim verilator bmc lec arcilator audit yosys pnr ai_loop bitstream difftest tt asic clean

DESIGNS := PipelinedMAC4 GuardedFIFO4 SyncBRAM256 DualCoreTop SkidBuffer32 RRArbiter4 Sync2R1W256 ByteMaskBRAM256 LookupROM64 CombMACChain_ElasticPipe2 UARTTx SPIMaster DirectMappedCache16

all: build gen firtool cppsim verilator bmc lec arcilator audit difftest

build:
	lake build

gen: build
	mkdir -p gen
	lake exe lambda-hdl-gen

firtool: gen
	set -e; for d in $(DESIGNS) CDCSync2FF SplitToAXI4Bridge AXI4LiteCSR AXI4Mux4 AXI4BurstDMA AXISSkid32 AXISWidthUp32to64 AXI4Crossbar2x2 AsyncFIFO4 AsyncFIFO4DualClk CombMACChain_Pipe2 DualSkidTop ContractGate PLLClockWrap GuardedFIFO8 GuardedFIFO16 SkidBuffer64 ULX3SDemoSoC; do \
	  firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays gen/$$d.fir -o gen/$${d}_firtool.sv; \
	done
	@echo "=== Checking true hierarchy in gen/DualCoreTop_firtool.sv ==="
	@grep -nE "^module |VecMACCore u_core" gen/DualCoreTop_firtool.sv

cppsim: gen
	@echo "=== Native C++17 Simulator Backend ==="
	mkdir -p sim/obj_cppsim
	c++ -O2 -std=c++17 sim/tb_cppsim.cpp -o sim/obj_cppsim/run_cppsim
	./sim/obj_cppsim/run_cppsim

verilator: firtool
	@echo "=== Verilator Flow A: CIRCT firtool SystemVerilog ==="
	@set -e; for d in $(DESIGNS); do \
	  verilator --cc --build -j 0 --top-module $$d --prefix V$$d \
	    --Mdir sim/obj_firtool_$$d gen/$${d}_firtool.sv -Wno-WIDTH -Wno-UNUSED; \
	done
	c++ -O2 -std=c++17 \
	  -I$$(verilator -getenv VERILATOR_ROOT)/include -I$$(verilator -getenv VERILATOR_ROOT)/include/vltstd \
	  $$(for d in $(DESIGNS); do echo -Isim/obj_firtool_$$d; done) \
	  sim/tb_showcase.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated_threads.cpp \
	  $$(for d in $(DESIGNS); do echo sim/obj_firtool_$$d/V$${d}__ALL.a; done) \
	  -pthread -o sim/obj_firtool_DualCoreTop/run_firtool
	./sim/obj_firtool_DualCoreTop/run_firtool
	@echo "=== Verilator Flow B: Direct Standalone SystemVerilog ==="
	@set -e; for d in $(DESIGNS); do \
	  verilator --cc --build -j 0 --top-module $$d --prefix V$$d \
	    --Mdir sim/obj_direct_$$d gen/$$d.sv -Wno-WIDTH -Wno-UNUSED; \
	done
	c++ -O2 -std=c++17 \
	  -I$$(verilator -getenv VERILATOR_ROOT)/include -I$$(verilator -getenv VERILATOR_ROOT)/include/vltstd \
	  $$(for d in $(DESIGNS); do echo -Isim/obj_direct_$$d; done) \
	  sim/tb_showcase.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated_threads.cpp \
	  $$(for d in $(DESIGNS); do echo sim/obj_direct_$$d/V$${d}__ALL.a; done) \
	  -pthread -o sim/obj_direct_DualCoreTop/run_direct
	./sim/obj_direct_DualCoreTop/run_direct

bmc: gen
	@echo "=== Live Fail-Closed Z3 Formal Verification: BMC/k-Ind/Hier/Comp/BRAM, CEC & Diff Oracles (ALL UNSAT, rc=0!) ==="
	@set -e; for f in SkidBuffer32_bmc SkidBuffer32_kind SkidBuffer64_bmc SkidBuffer64_kind GuardedFIFO4_bmc GuardedFIFO4_kind GuardedFIFO8_bmc GuardedFIFO8_kind GuardedFIFO16_bmc GuardedFIFO16_kind SplitToAXI4Bridge_bmc SplitToAXI4Bridge_kind AXI4LiteCSR_bmc AXI4LiteCSR_kind AXI4Mux4_bmc AXI4Mux4_kind AXI4BurstDMA_bmc AXI4BurstDMA_kind AXISSkid32_bmc AXISSkid32_kind AXISWidthUp32to64_bmc AXISWidthUp32to64_kind AXI4Crossbar2x2_bmc AXI4Crossbar2x2_kind UARTTx_bmc UARTTx_kind SPIMaster_bmc SPIMaster_kind DirectMappedCache16_bmc DirectMappedCache16_refine_base DirectMappedCache16_refine_kind AsyncFIFO4_bmc AsyncFIFO4DualClk_queue_base AsyncFIFO4DualClk_queue_kind DualSkidTop_hier_bmc DualSkidTop_hier_kind ContractGate_bmc ContractGate_kind ContractWrap_comp_base ContractWrap_comp_kind CEC_VecMACCore_cse CEC_RRArb4_opt CEC_DeadWire_dce DiffOracle_GuardedFIFO4 DiffOracle_DirectMappedCache16 DiffOracle_ByteMaskBRAM256 DiffOracle_BVVecEdge; do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  echo "  [POS] z3 gen/$$f.smt2 -> $$out (rc=$$rc)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "unsat" ]; then echo "[FAIL] $$f returned rc=$$rc out='$$out' (expected exact unsat)!"; exit 1; fi; \
	done
	@echo "=== Z3 HCover Reachability Witnesses (ALL MUST BE SAT, rc=0!) ==="
	@set -e; for f in DirectMappedCache16_cover_hit DirectMappedCache16_cover_miss AsyncFIFO4DualClk_cover_2pops; do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  echo "  [COV] z3 gen/$$f.smt2 -> $$out (rc=$$rc, reachable!)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "sat" ]; then echo "[FAIL] Cover $$f returned rc=$$rc out='$$out' (expected exact sat)!"; exit 1; fi; \
	done
	@echo "=== Z3 Spacer (IC3/PDR) Automatic Unbounded Invariant Synthesis (POS=sat, MUTANT=unsat, rc=0!) ==="
	@set -e; for f in Spacer_SkidBuffer32_chc Spacer_GuardedFIFO4_chc Spacer_UARTTx_chc Spacer_Stateless_chc; do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  echo "  [IC3] z3 Spacer gen/$$f.smt2 -> $$out (rc=$$rc, unbounded invariant synthesized!)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "sat" ]; then echo "[FAIL] Spacer $$f returned rc=$$rc out='$$out' (expected exact sat)!"; exit 1; fi; \
	done
	@out=$$(z3 gen/Mutant_Spacer_SkidBuffer32_bug_chc.smt2 2>&1); rc=$$?; \
	  echo "  [IC3-NEG] z3 Spacer gen/Mutant_Spacer_SkidBuffer32_bug_chc.smt2 -> $$out (rc=$$rc, bug caught!)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "unsat" ]; then echo "[FAIL] Spacer mutant returned rc=$$rc out='$$out' (expected exact unsat)!"; exit 1; fi
	@echo "=== Non-Vacuity & Adversarial Soundness Mutant Audit (ALL MUST BE SAT, rc=0!) ==="
	@set -e; for f in Mutant_SkidBuffer32_bug_bmc Mutant_DualSkidTop_hier_bmc Mutant_ContractGate_noassume_bmc Mutant_ContractBreakNext_comp_kind Mutant_ContractBreakAtReset_comp_base Mutant_AXI4Bridge_bug_bmc Mutant_AXI4BurstDMA_bug_bmc Mutant_UARTTx_bug_bmc Mutant_CacheStoreWithoutWrite Mutant_AsyncFIFO_DupRead_bmc Mutant_CEC_bug Mutant_WritableInitRAM_kind Mutant_BMCPrefixErase_bmc Mutant_HierChildAssume_bmc; do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  first=$$(printf '%s\n' "$$out" | head -n 1); \
	  echo "  [NEG] z3 gen/$$f.smt2 -> $$first (rc=$$rc, bug caught!)"; \
	  if [ $$rc -ne 0 ] || [ "$$first" != "sat" ]; then echo "[FAIL] Mutant $$f returned rc=$$rc out='$$out' (expected sat — soundness/vacuity risk!)"; exit 1; fi; \
	done
	@echo "=== ALL 47 UNSAT + 3 HCOVER + 4 SPACER IC3 + 15 MUTANTS/ADVERSARIAL PROBES PASSED (FAIL-CLOSED)! ==="

# Single-clock designs: unbounded Direct SV == CIRCT firtool SV equivalence (scripts/lec.py, ABC PDR).
LEC_DESIGNS := PipelinedMAC4 GuardedFIFO4 GuardedFIFO8 GuardedFIFO16 SkidBuffer32 SkidBuffer64 RRArbiter4 \
  SplitToAXI4Bridge AXI4LiteCSR AXI4Mux4 AXI4BurstDMA AXISSkid32 AXISWidthUp32to64 AXI4Crossbar2x2 UARTTx \
  SPIMaster DirectMappedCache16 AsyncFIFO4 DualSkidTop ContractGate LookupROM64 CombMACChain_Pipe2 \
  SyncBRAM256 Sync2R1W256 ByteMaskBRAM256 DualCoreTop CDCSync2FF ULX3SDemoSoC
LEC := python3 -I scripts/lec.py

lec: firtool
	@echo "=== Unbounded RTL equivalence: Direct SV == CIRCT firtool SV (PDR; reset at cycle 0, then all inputs free) ==="
	@set -e; for d in $(LEC_DESIGNS); do $(LEC) $$d gen/$$d.sv gen/$${d}_firtool.sv 2>/dev/null; done
	@set -e; for d in CombMACChain_ElasticPipe2; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; prep -top $$d; opt; rename $$d gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/$${d}_firtool.sv; prep -top $$d; opt; rename $$d gate; design -copy-from gold -as gold gold; equiv_make gold gate equiv; prep -top equiv; equiv_simple -undef; equiv_induct -undef; equiv_status -assert"; \
	  echo "  [LEC PROVED] $$d: Direct SV == firtool SV (yosys equiv_induct, unbounded)"; \
	done
	@echo "=== Cold-reset property on DirectMappedCache16 (bounded, 4 cycles, arbitrary initial BRAM) ==="
	@set -e; for sv in gen/DirectMappedCache16.sv gen/DirectMappedCache16_firtool.sv; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS $$sv; prep -top DirectMappedCache16; memory_map; flatten; sat -verify -seq 4 -set-at 1 reset 1 -set-at 2 reset 0 -set-at 3 reset 0 -set-at 4 reset 0 -set-at 2 cpu_req_valid 1 -set-at 2 cpu_req_we 0 -set mem_resp_valid 0 -prove-skip 1 -prove cpu_resp_hit 0 -prove cpu_resp_valid 0 DirectMappedCache16"; \
	  echo "  [COLD-RST PASS] $$sv: no hit on the first read after reset, for any initial BRAM contents"; \
	done
	@echo "=== LEC non-vacuity: every mutant MUST be rejected with a counterexample ==="
	@mkdir -p gen/mutants
	@sed 's/assign out_valid = /assign out_valid = ~/' gen/SkidBuffer32.sv > gen/SkidBuffer32_mutant.sv
	@sed "s/assign out_data = out_data_r;/assign out_data = 32'bx;/" gen/SkidBuffer32.sv > gen/mutants/SkidBuffer32_xout.sv
	@sed "s/out_valid_r <= 1'b0;/out_valid_r <= out_valid_r;/" gen/SkidBuffer32.sv > gen/mutants/SkidBuffer32_noreset.sv
	@sed "s/((bit_idx_r) == (4'd9))/((bit_idx_r) == (4'd8))/" gen/UARTTx.sv > gen/mutants/UARTTx_shortframe.sv
	@set -e; for m in SkidBuffer32:gen/SkidBuffer32_mutant.sv SkidBuffer32:gen/mutants/SkidBuffer32_xout.sv \
	    SkidBuffer32:gen/mutants/SkidBuffer32_noreset.sv UARTTx:gen/mutants/UARTTx_shortframe.sv; do \
	  top=$${m%%:*}; f=$${m#*:}; \
	  if cmp -s $$f gen/$$top.sv; then echo "[FAIL] mutant $$f is identical to gen/$$top.sv (sed did not apply)"; exit 1; fi; \
	  rc=0; out=$$($(LEC) $$top gen/$$top.sv $$f 2>/dev/null) || rc=$$?; \
	  if [ $$rc -ne 1 ] || ! printf '%s' "$$out" | grep -q "counterexample at cycle"; then \
	    echo "[FAIL] mutant $$f was not rejected (rc=$$rc): $$out"; exit 1; fi; \
	  echo "  [LEC NEG PASS] $$f rejected: $$(printf '%s' "$$out" | grep -o 'counterexample at cycle [0-9]*')"; \
	done

arcilator: gen
	@echo "=== Native Compiled CIRCT arcilator LLVM C++ Execution & Benchmark Flow (incl. 128-bit & BRAM Cache!) ==="
	mkdir -p sim/obj_arcilator
	@set -e; for d in PipelinedMAC4 GuardedFIFO4 SkidBuffer32 RRArbiter4 UARTTx SPIMaster DirectMappedCache16 SplitToAXI4Bridge; do \
	  firtool --format=fir --ir-hw --disable-all-randomization gen/$$d.fir -o gen/$${d}_hw.mlir; \
	  arcilator gen/$${d}_hw.mlir --state-file=gen/$${d}_arc.json --no-runtime --emit-llvm -o gen/$${d}_arc_raw.ll; \
	  sed 's/nocreateundeforpoison //g' gen/$${d}_arc_raw.ll > gen/$${d}_arc.ll; \
	  python3 scripts/gen_arc_header.py gen/$${d}_arc.json gen/Arc_$${d}.h; \
	  clang++ -O3 -Wno-override-module -c gen/$${d}_arc.ll -o sim/obj_arcilator/$${d}_arc.o; \
	  echo "  [ARC COMPILE] $$d -> FIRRTL -> HW MLIR -> arcilator LLVM IR ($$(wc -l < gen/$${d}_arc.ll) lines) -> native .o"; \
	done
	clang++ -O3 -std=c++17 sim/tb_arcilator.cpp \
	  sim/obj_arcilator/PipelinedMAC4_arc.o \
	  sim/obj_arcilator/GuardedFIFO4_arc.o \
	  sim/obj_arcilator/SkidBuffer32_arc.o \
	  sim/obj_arcilator/RRArbiter4_arc.o \
	  sim/obj_arcilator/UARTTx_arc.o \
	  sim/obj_arcilator/SPIMaster_arc.o \
	  sim/obj_arcilator/DirectMappedCache16_arc.o \
	  sim/obj_arcilator/SplitToAXI4Bridge_arc.o \
	  -o sim/obj_arcilator/run_arcilator
	./sim/obj_arcilator/run_arcilator

audit: build
	@set -e; out=$$(lake env lean LambdaHDL/Proofs/Audit.lean 2>&1); \
	printf '%s\n' "$$out"; \
	printf '%s\n' "$$out" | python3 scripts/check_axioms.py

yosys: firtool
	@set -e; for pair in SyncBRAM256:gen/SyncBRAM256.sv Sync2R1W256:gen/Sync2R1W256.sv ByteMaskBRAM256:gen/ByteMaskBRAM256.sv LookupROM64:gen/LookupROM64.sv AsyncFIFO4DualClk:gen/AsyncFIFO4DualClk.sv DualCoreTop:gen/DualCoreTop_firtool.sv SkidBuffer32:gen/SkidBuffer32.sv SplitToAXI4Bridge:gen/SplitToAXI4Bridge.sv AXI4LiteCSR:gen/AXI4LiteCSR.sv AXI4Mux4:gen/AXI4Mux4.sv AXI4BurstDMA:gen/AXI4BurstDMA.sv AXI4Crossbar2x2:gen/AXI4Crossbar2x2.sv AXISWidthUp32to64:gen/AXISWidthUp32to64.sv UARTTx:gen/UARTTx.sv SPIMaster:gen/SPIMaster.sv DirectMappedCache16:gen/DirectMappedCache16.sv; do \
	  top=$${pair%%:*}; sv=$${pair#*:}; \
	  yosys -p "read_verilog -sv -DSYNTHESIS $$sv; synth_xilinx -top $$top -family xc7; stat" > gen/$${top}_xc7.log; \
	  awk "/=== $$top ===/,/Estimated number/" gen/$${top}_xc7.log; \
	done

GATE_LEC_DESIGNS := DirectMappedCache16 UARTTx SPIMaster SkidBuffer32 AXISSkid32 GuardedFIFO4

pnr: gen
	@echo "=== Post-synthesis gate-level LEC (RTL == synth_ecp5 netlist, unbounded) & Lattice ECP5-85F P&R ==="
	@set -e; for d in $(GATE_LEC_DESIGNS); do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; synth_ecp5 -top $$d -json gen/$${d}_ecp5.json; write_verilog -noattr gen/$${d}_ecp5_gates.v"; \
	  $(LEC) $$d gen/$$d.sv gen/$${d}_ecp5_gates.v --cand-cells ecp5 2>/dev/null; \
	  nextpnr-ecp5 --85k --package CABGA381 --json gen/$${d}_ecp5.json --out-of-context --freq 100 --seed 1 > gen/$${d}_pnr.log 2>&1; \
	  grep -E "Max frequency for clock|TRELLIS_COMB|TRELLIS_FF|DP16KD" gen/$${d}_pnr.log | sed "s/^/  [$$d] /"; \
	done
	@echo "=== Gate-level LEC non-vacuity: a netlist with corrupted LUT4 INITs MUST be rejected ==="
	@mkdir -p gen/mutants
	@sed 's/INIT(16'"'"'h[0-9A-F]/INIT(16'"'"'h0/' gen/UARTTx_ecp5_gates.v > gen/mutants/UARTTx_ecp5_gates_badlut.v
	@if cmp -s gen/mutants/UARTTx_ecp5_gates_badlut.v gen/UARTTx_ecp5_gates.v; then echo "[FAIL] LUT mutant identical to netlist"; exit 1; fi
	@rc=0; out=$$($(LEC) UARTTx gen/UARTTx.sv gen/mutants/UARTTx_ecp5_gates_badlut.v --cand-cells ecp5 2>/dev/null) || rc=$$?; \
	if [ $$rc -ne 1 ] || ! printf '%s' "$$out" | grep -q "counterexample at cycle"; then echo "[FAIL] corrupted-LUT netlist not rejected (rc=$$rc): $$out"; exit 1; fi; \
	echo "  [GATE-LEC NEG PASS] corrupted-LUT UARTTx netlist rejected: $$(printf '%s' "$$out" | grep -o 'counterexample at cycle [0-9]*')"

ai_loop: firtool lec
	@python3 scripts/ppa_search.py

bitstream: gen
	@echo "=== Real Flashable Lattice ECP5-85F FPGA Bitstream (ULX3SDemoSoC: DirectMappedCache16 + UARTTx115200) ==="
	yosys -q -p "read_verilog -sv -DSYNTHESIS gen/ULX3SDemoSoC.sv; synth_ecp5 -top ULX3SDemoSoC -json gen/ULX3SDemoSoC_ecp5.json; write_verilog -noattr gen/ULX3SDemoSoC_ecp5_gates.v"
	$(LEC) ULX3SDemoSoC gen/ULX3SDemoSoC.sv gen/ULX3SDemoSoC_ecp5_gates.v --cand-cells ecp5 2>/dev/null
	nextpnr-ecp5 --85k --package CABGA381 --json gen/ULX3SDemoSoC_ecp5.json --lpf scripts/ulx3s_85f.lpf --textcfg gen/ULX3SDemoSoC.config --freq 25 --seed 1 > gen/ULX3SDemoSoC_pnr.log 2>&1
	@grep -E "Max frequency for clock|TRELLIS_COMB|TRELLIS_FF|DP16KD|TRELLIS_IO|Info: Program finished" gen/ULX3SDemoSoC_pnr.log
	ecppack --compress gen/ULX3SDemoSoC.config gen/ULX3SDemoSoC.bit
	@test -s gen/ULX3SDemoSoC.bit
	@ls -lh gen/ULX3SDemoSoC.bit
	@echo "=== BITSTREAM PASS: Flashable ULX3S ECP5-85F bitstream emitted at gen/ULX3SDemoSoC.bit ==="

# Tiny Tapeout (sky130) submission tree in tt/ + open-source ASIC hardening (fail-closed bash).
# `make tt` works in the default shell; `make asic` needs `nix develop .#asic` (LibreLane etc.).
tt asic: private SHELL := bash
tt asic: private .SHELLFLAGS := -euo pipefail -c

tt: gen
	./scripts/asic/tt_flow.sh

asic: tt
	./scripts/asic/asic_flow.sh

# Translation validation: every emitter (direct SV, FIRRTL->firtool SV, CppSim, SMT2) vs. the Lean
# `stepModule` semantics on shipped + directed + DIFFTEST_N seeded random designs.
# Known failures live in scripts/difftest_xfail.txt (new failures AND unexpected passes fail).
DIFFTEST_N ?= 40
DIFFTEST_SEED ?= 1
difftest: build
	lake build lambda-hdl-difftest
	DIFFTEST_N=$(DIFFTEST_N) DIFFTEST_SEED=$(DIFFTEST_SEED) python3 -I scripts/difftest.py

clean:
	rm -rf gen sim/obj_* build/asic tt/test/sim_build tt/test/results.xml tt/runs
