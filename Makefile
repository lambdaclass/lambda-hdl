.PHONY: all build gen firtool cppsim verilator bmc lec arcilator audit regress yosys pnr ai_loop bitstream difftest clean

DESIGNS := PipelinedMAC4 GuardedFIFO4 SyncBRAM256 DualCoreTop SkidBuffer32 RRArbiter4 Sync2R1W256 ByteMaskBRAM256 LookupROM64 CombMACChain_ElasticPipe2 UARTTx SPIMaster DirectMappedCache16

all: build gen firtool cppsim verilator bmc lec arcilator audit regress difftest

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
	c++ -O2 -std=c++17 -Wall -Wextra -Werror sim/tb_cppsim.cpp -o sim/obj_cppsim/run_cppsim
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

lec: firtool
	@echo "=== Exhaustive Non-Vacuous Backend LEC (Yosys Pure I/O Miter SAT: Direct SV === CIRCT firtool SV!) ==="
	@set -e; for d in PipelinedMAC4 GuardedFIFO4 GuardedFIFO8 GuardedFIFO16 SkidBuffer32 SkidBuffer64 RRArbiter4 SplitToAXI4Bridge AXI4LiteCSR AXI4Mux4 AXI4BurstDMA AXISSkid32 AXISWidthUp32to64 AXI4Crossbar2x2 UARTTx SPIMaster DirectMappedCache16 AsyncFIFO4 DualSkidTop ContractGate LookupROM64 ULX3SDemoSoC; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; prep -top $$d; memory_map; flatten; rename $$d gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/$${d}_firtool.sv; prep -top $$d; memory_map; flatten; rename $$d gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"; \
	  echo "  [LEC PASS] Direct gen/$$d.sv === CIRCT gen/$${d}_firtool.sv (8-cycle pure I/O miter SAT proved!)"; \
	done
	@set -e; for d in CombMACChain_Pipe2 CombMACChain_ElasticPipe2; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; prep -top $$d; opt; rename $$d gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/$${d}_firtool.sv; prep -top $$d; opt; rename $$d gate; design -copy-from gold -as gold gold; equiv_make gold gate equiv; prep -top equiv; equiv_simple -undef; equiv_induct -undef; equiv_status -assert"; \
	  echo "  [LEC PASS] Direct gen/$$d.sv === CIRCT gen/$${d}_firtool.sv (AutoPipeline LEC proved!)"; \
	done
	@yosys -q -p "read_verilog -sv -DSYNTHESIS gen/SyncBRAM256.sv; prep -top SyncBRAM256; memory_map; flatten; rename SyncBRAM256 gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/SyncBRAM256_firtool.sv; prep -top SyncBRAM256; memory_map; flatten; rename SyncBRAM256 gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -seq 3 -set-init-zero miter" && \
	  echo "  [LEC PASS] Direct gen/SyncBRAM256.sv === CIRCT gen/SyncBRAM256_firtool.sv (read-under-write collision SAT miter proved!)"
	@echo "=== Cold-Reset Uninitialized-BRAM Proof on DirectMappedCache16 (Direct SV & CIRCT firtool SV!) ==="
	@set -e; for sv in gen/DirectMappedCache16.sv gen/DirectMappedCache16_firtool.sv; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS $$sv; prep -top DirectMappedCache16; memory_map; flatten; sat -verify -seq 4 -set-at 1 reset 1 -set-at 2 reset 0 -set-at 3 reset 0 -set-at 4 reset 0 -set-at 2 cpu_req_valid 1 -set-at 2 cpu_req_we 0 -set mem_resp_valid 0 -prove-skip 1 -prove cpu_resp_hit 0 -prove cpu_resp_valid 0 DirectMappedCache16"; \
	  echo "  [COLD-RST PASS] $$sv cannot report bogus hit on first read after reset (even with arbitrary uninitialized BRAM!)"; \
	done
	@echo "=== Non-Vacuity LEC Mutant Test (1-bit inverted output MUST fail sat -verify!) ==="
	@sed 's/assign out_valid = /assign out_valid = ~/' gen/SkidBuffer32.sv > gen/SkidBuffer32_mutant.sv
	@out=$$(yosys -q -p "read_verilog -sv -DSYNTHESIS gen/SkidBuffer32_mutant.sv; prep -top SkidBuffer32; memory_map; flatten; rename SkidBuffer32 gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/SkidBuffer32_firtool.sv; prep -top SkidBuffer32; memory_map; flatten; rename SkidBuffer32 gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter" 2>&1); rc=$$?; \
	if [ $$rc -eq 0 ] || ! printf '%s\n' "$$out" | grep -q "Called with -verify and proof did fail"; then \
	  echo "[FAIL] Mutant LEC did not produce expected SAT proof failure (rc=$$rc): $$out"; exit 1; \
	else \
	  echo "  [LEC NEG PASS] Mutant SkidBuffer32_mutant.sv REJECTED by Yosys pure I/O miter SAT!"; \
	fi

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

regress: gen
	@echo "=== Backend Bug Regression Suite (Lean reference vs Verilator / firtool / CppSim / z3; fail-closed) ==="
	@test -s gen/regress/rejects.ok || { echo "[FAIL] gen/regress/rejects.ok missing (Lean-side regression checks did not run)"; exit 1; }
	@sed 's/^/  /' gen/regress/rejects.ok
	@mkdir -p sim/obj_regress
	@set -e; for d in $$(cat gen/regress/sv.list); do \
	  verilator --binary --timing -j 0 -Wall -Wno-UNUSED -Wno-DECLFILENAME -Wno-INITIALDLY -Wno-UNDRIVEN --top-module tb_$$d --Mdir sim/obj_regress/sv_$$d \
	    gen/regress/tb_$$d.sv gen/regress/$$d.sv > sim/obj_regress/sv_$$d.log 2>&1 || { cat sim/obj_regress/sv_$$d.log; echo "[FAIL] Verilator build of direct SV $$d"; exit 1; }; \
	  out=$$(./sim/obj_regress/sv_$$d/Vtb_$$d 2>&1) || { echo "$$out"; echo "[FAIL] direct SV $$d"; exit 1; }; \
	  echo "$$out" | grep -q "REGRESS PASS" || { echo "$$out"; echo "[FAIL] direct SV $$d (no PASS line)"; exit 1; }; \
	  echo "  [SV]  $$(echo "$$out" | grep 'REGRESS PASS')"; \
	done
	@set -e; for d in $$(cat gen/regress/fir.list); do \
	  firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal --lowering-options=disallowLocalVariables,disallowPackedArrays \
	    gen/regress/$$d.fir -o gen/regress/$${d}_firtool.sv || { echo "[FAIL] firtool $$d"; exit 1; }; \
	  verilator --binary --timing -j 0 -Wno-WIDTH -Wno-UNUSED -Wno-DECLFILENAME --top-module tb_$$d --Mdir sim/obj_regress/fir_$$d \
	    gen/regress/tb_$$d.sv gen/regress/$${d}_firtool.sv > sim/obj_regress/fir_$$d.log 2>&1 || { cat sim/obj_regress/fir_$$d.log; echo "[FAIL] Verilator build of firtool SV $$d"; exit 1; }; \
	  out=$$(./sim/obj_regress/fir_$$d/Vtb_$$d 2>&1) || { echo "$$out"; echo "[FAIL] firtool SV $$d"; exit 1; }; \
	  echo "$$out" | grep -q "REGRESS PASS" || { echo "$$out"; echo "[FAIL] firtool SV $$d (no PASS line)"; exit 1; }; \
	  echo "  [FIR] $$(echo "$$out" | grep 'REGRESS PASS')"; \
	done
	@set -e; for d in $$(cat gen/regress/cpp.list); do \
	  c++ -O1 -std=c++17 -Wall -Wextra -Werror -Igen/regress gen/regress/tb_$$d.cpp -o sim/obj_regress/cpp_$$d || { echo "[FAIL] C++ build $$d"; exit 1; }; \
	  out=$$(./sim/obj_regress/cpp_$$d 2>&1) || { echo "$$out"; echo "[FAIL] CppSim $$d"; exit 1; }; \
	  echo "  [CPP] $$out"; \
	done
	@set -e; for f in $$(cat gen/regress/unsat.list); do \
	  out=$$(z3 gen/regress/$$f.smt2 2>&1) || true; \
	  if [ "$$out" != "unsat" ]; then echo "[FAIL] z3 $$f -> '$$out' (expected unsat)"; exit 1; fi; \
	  echo "  [Z3]  $$f -> unsat"; \
	done
	@set -e; for f in $$(cat gen/regress/sat.list); do \
	  out=$$(z3 gen/regress/$$f.smt2 2>&1) || true; \
	  if [ "$$out" != "sat" ]; then echo "[FAIL] z3 $$f -> '$$out' (expected sat)"; exit 1; fi; \
	  echo "  [Z3]  $$f -> sat (Spacer invariant)"; \
	done
	@firtool --format=fir --disable-all-randomization --strip-debug-info gen/regress/RegBBParams.fir -o gen/regress/RegBBParams_firtool.sv
	@for p in 'WIDTH(4)' 'WIDTH(8)'; do \
	  grep -q "$$p" gen/regress/RegBBParams_firtool.sv || { echo "[FAIL] firtool SV lost blackbox parameter $$p"; exit 1; }; \
	  grep -q "$$p" gen/regress/RegBBParams.sv || { echo "[FAIL] direct SV lost blackbox parameter $$p"; exit 1; }; \
	done
	@test $$(grep -c "VendorDly" gen/regress/RegBBParams_firtool.sv) -ge 2 || { echo "[FAIL] firtool SV does not instantiate VendorDly twice"; exit 1; }
	@echo "  [BB]  firtool + direct SV instantiate VendorDly with WIDTH=4 and WIDTH=8"
	@rm -f gen/regress/refusal_selftest.smt2
	@if lake exe lambda-hdl-gen --refusal-selftest > sim/obj_regress/refusal.log 2>&1; then \
	  echo "[FAIL] generator exited 0 on a refused SMT2 script"; exit 1; fi
	@test ! -e gen/regress/refusal_selftest.smt2 || { echo "[FAIL] refused SMT2 script was written"; exit 1; }
	@echo "  [GEN] refused SMT2 emission -> nonzero exit: $$(grep -o 'SMT2 emitter refused.*' sim/obj_regress/refusal.log | head -n 1)"
	@echo "=== REGRESSION SUITE PASSED ==="

yosys: firtool
	@set -e; for pair in SyncBRAM256:gen/SyncBRAM256.sv Sync2R1W256:gen/Sync2R1W256.sv ByteMaskBRAM256:gen/ByteMaskBRAM256.sv LookupROM64:gen/LookupROM64.sv AsyncFIFO4DualClk:gen/AsyncFIFO4DualClk.sv DualCoreTop:gen/DualCoreTop_firtool.sv SkidBuffer32:gen/SkidBuffer32.sv SplitToAXI4Bridge:gen/SplitToAXI4Bridge.sv AXI4LiteCSR:gen/AXI4LiteCSR.sv AXI4Mux4:gen/AXI4Mux4.sv AXI4BurstDMA:gen/AXI4BurstDMA.sv AXI4Crossbar2x2:gen/AXI4Crossbar2x2.sv AXISWidthUp32to64:gen/AXISWidthUp32to64.sv UARTTx:gen/UARTTx.sv SPIMaster:gen/SPIMaster.sv DirectMappedCache16:gen/DirectMappedCache16.sv; do \
	  top=$${pair%%:*}; sv=$${pair#*:}; \
	  yosys -p "read_verilog -sv -DSYNTHESIS $$sv; synth_xilinx -top $$top -family xc7; stat" > gen/$${top}_xc7.log; \
	  awk "/=== $$top ===/,/Estimated number/" gen/$${top}_xc7.log; \
	done

pnr: gen
	@echo "=== Post-Synthesis Gate-Level LEC (RTL === Yosys synth_ecp5 Gate Netlist) & Real Lattice ECP5-85F P&R ==="
	@set -e; for d in DirectMappedCache16 UARTTx SPIMaster SkidBuffer32; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; synth_ecp5 -top $$d -json gen/$${d}_ecp5.json; write_verilog -noattr gen/$${d}_ecp5_gates.v"; \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; prep -top $$d; memory_map; flatten; rename $$d gold; design -stash gold; read_verilog +/ecp5/cells_sim.v; read_verilog gen/$${d}_ecp5_gates.v; hierarchy -top $$d; proc; memory_map; flatten; opt; rename $$d gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -prove-skip 1 -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"; \
	  echo "  [GATE-LEC PASS] RTL gen/$$d.sv === Post-synth_ecp5 Gate Netlist gen/$${d}_ecp5_gates.v (8-cycle SAT miter!)"; \
	  nextpnr-ecp5 --85k --package CABGA381 --json gen/$${d}_ecp5.json --out-of-context --freq 100 --seed 1 > gen/$${d}_pnr.log 2>&1; \
	  grep -E "Max frequency for clock|TRELLIS_COMB|TRELLIS_FF|DP16KD" gen/$${d}_pnr.log | sed "s/^/  [$$d] /"; \
	done

ai_loop: firtool lec
	@python3 scripts/ppa_search.py

bitstream: gen
	@echo "=== Real Flashable Lattice ECP5-85F FPGA Bitstream (ULX3SDemoSoC: DirectMappedCache16 + UARTTx115200) ==="
	yosys -q -p "read_verilog -sv -DSYNTHESIS gen/ULX3SDemoSoC.sv; synth_ecp5 -top ULX3SDemoSoC -json gen/ULX3SDemoSoC_ecp5.json; write_verilog -noattr gen/ULX3SDemoSoC_ecp5_gates.v"
	yosys -q -p "read_verilog -sv -DSYNTHESIS gen/ULX3SDemoSoC.sv; prep -top ULX3SDemoSoC; memory_map; flatten; rename ULX3SDemoSoC gold; design -stash gold; read_verilog +/ecp5/cells_sim.v; read_verilog gen/ULX3SDemoSoC_ecp5_gates.v; hierarchy -top ULX3SDemoSoC; proc; memory_map; flatten; opt; rename ULX3SDemoSoC gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -prove-skip 1 -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"
	@echo "  [GATE-LEC PASS] RTL gen/ULX3SDemoSoC.sv === Post-synth_ecp5 Gate Netlist gen/ULX3SDemoSoC_ecp5_gates.v (8-cycle SAT miter!)"
	nextpnr-ecp5 --85k --package CABGA381 --json gen/ULX3SDemoSoC_ecp5.json --lpf scripts/ulx3s_85f.lpf --textcfg gen/ULX3SDemoSoC.config --freq 25 --seed 1 > gen/ULX3SDemoSoC_pnr.log 2>&1
	@grep -E "Max frequency for clock|TRELLIS_COMB|TRELLIS_FF|DP16KD|TRELLIS_IO|Info: Program finished" gen/ULX3SDemoSoC_pnr.log
	ecppack --compress gen/ULX3SDemoSoC.config gen/ULX3SDemoSoC.bit
	@test -s gen/ULX3SDemoSoC.bit
	@ls -lh gen/ULX3SDemoSoC.bit
	@echo "=== BITSTREAM PASS: Flashable ULX3S ECP5-85F bitstream emitted at gen/ULX3SDemoSoC.bit ==="

# Translation validation: every emitter (direct SV, FIRRTL->firtool SV, CppSim, SMT2) vs. the Lean
# `stepModule` semantics on shipped + directed + DIFFTEST_N seeded random designs.
# Known failures live in scripts/difftest_xfail.txt (new failures AND unexpected passes fail).
DIFFTEST_N ?= 40
DIFFTEST_SEED ?= 1
difftest: build
	lake build lambda-hdl-difftest
	DIFFTEST_N=$(DIFFTEST_N) DIFFTEST_SEED=$(DIFFTEST_SEED) python3 -I scripts/difftest.py

clean:
	rm -rf gen sim/obj_*
