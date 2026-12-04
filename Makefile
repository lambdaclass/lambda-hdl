.PHONY: all build gen firtool cppsim verilator bmc lec arcilator audit regress yosys pnr ai_loop bitstream difftest xilinx tt asic hwtest-sim clean

DESIGNS := PipelinedMAC4 GuardedFIFO4 SyncBRAM256 DualCoreTop SkidBuffer32 RRArbiter4 Sync2R1W256 ByteMaskBRAM256 LookupROM64 CombMACChain_ElasticPipe2 UARTTx SPIMaster DirectMappedCache16

all: build gen firtool cppsim verilator bmc lec arcilator audit regress difftest xilinx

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

# Positive Z3 proofs (each must be exactly `unsat`).
BMC_POS := SkidBuffer32_bmc SkidBuffer32_kind SkidBuffer64_bmc SkidBuffer64_kind GuardedFIFO4_bmc GuardedFIFO4_kind \
  GuardedFIFO8_bmc GuardedFIFO8_kind GuardedFIFO16_bmc GuardedFIFO16_kind SplitToAXI4Bridge_bmc SplitToAXI4Bridge_kind \
  SplitToAXI4Bridge_func_bmc SplitToAXI4Bridge_func_kind AXI4LiteCSR_bmc AXI4LiteCSR_kind AXI4LiteCSR_func_bmc \
  AXI4LiteCSR_func_kind AXI4Mux4_bmc AXI4Mux4_kind AXI4Mux4_func_bmc AXI4Mux4_func_kind AXI4BurstDMA_bmc \
  AXI4BurstDMA_kind AXISSkid32_bmc AXISSkid32_kind AXISWidthUp32to64_bmc AXISWidthUp32to64_kind \
  AXISWidthUp32to64_func_bmc AXISWidthUp32to64_func_kind AXI4Crossbar2x2_bmc AXI4Crossbar2x2_kind \
  AXI4Crossbar2x2_func_bmc AXI4Crossbar2x2_func_kind UARTTx_bmc UARTTx_kind SPIMaster_bmc SPIMaster_kind \
  DirectMappedCache16_bmc DirectMappedCache16_refine_base DirectMappedCache16_refine_kind AsyncFIFO4_bmc \
  AsyncFIFO4DualClk_queue_base AsyncFIFO4DualClk_queue_kind DualSkidTop_hier_bmc DualSkidTop_hier_kind \
  ContractGate_bmc ContractGate_kind ContractWrap_comp_base ContractWrap_comp_kind CEC_VecMACCore_cse \
  CEC_RRArb4_opt CEC_DeadWire_dce DiffOracle_GuardedFIFO4 DiffOracle_DirectMappedCache16 \
  DiffOracle_ByteMaskBRAM256 DiffOracle_BVVecEdge
BMC_KIND := $(filter %_kind,$(BMC_POS))
# k-induction proofs that must need their induction hypotheses (fail if any is a one-step fact).
# The remaining legacy *_kind files are only reported by scripts/check_induction.py.
BMC_REQUIRE_INDUCTIVE := SplitToAXI4Bridge_func_kind AXI4LiteCSR_func_kind AXI4Mux4_func_kind \
  AXISWidthUp32to64_func_kind AXI4Crossbar2x2_func_kind ContractGate_kind ContractWrap_comp_kind
# Reachability covers are listed by the generator in gen/covers.list (one per HCover).
BMC_COVERS := 55
BMC_SPACER := Spacer_SkidBuffer32_chc Spacer_GuardedFIFO4_chc Spacer_UARTTx_chc Spacer_Stateless_chc
BMC_MUTANTS := Mutant_SkidBuffer32_bug_bmc Mutant_DualSkidTop_hier_bmc Mutant_ContractGate_noassume_bmc \
  Mutant_ContractBreakNext_comp_kind Mutant_ContractBreakAtReset_comp_base Mutant_ContractWrap_noguarantee_comp_kind \
  Mutant_ContractWrap_unmasked_comp_base Mutant_AXI4Bridge_bug_bmc Mutant_SplitToAXI4Bridge_earlywlast_bmc \
  Mutant_AXI4LiteCSR_lostwrite_bmc Mutant_AXI4Mux4_wrongid_bmc Mutant_AXISWidthUp32to64_swap_bmc \
  Mutant_AXI4Crossbar2x2_droppedresp_bmc Mutant_AXI4BurstDMA_bug_bmc Mutant_UARTTx_bug_bmc \
  Mutant_CacheStoreWithoutWrite Mutant_AsyncFIFO_DupRead_bmc Mutant_CEC_bug Mutant_CEC_DeadWire_dce \
  Mutant_CEC_RRArb4_opt Mutant_WritableInitRAM_kind Mutant_BMCPrefixErase_bmc Mutant_HierChildAssume_bmc

bmc: gen
	@echo "=== Live Fail-Closed Z3 Formal Verification: BMC/k-Ind/Hier/Comp/BRAM, CEC & Diff Oracles (ALL UNSAT, rc=0!) ==="
	@set -e; for f in $(BMC_POS); do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  echo "  [POS] z3 gen/$$f.smt2 -> $$out (rc=$$rc)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "unsat" ]; then echo "[FAIL] $$f returned rc=$$rc out='$$out' (expected exact unsat)!"; exit 1; fi; \
	done
	@echo "=== k-Induction strength audit: re-run each *_kind proof with its induction hypotheses removed ==="
	@python3 -I scripts/check_induction.py --require-inductive $(BMC_REQUIRE_INDUCTIVE) -- $(patsubst %,gen/%.smt2,$(BMC_KIND))
	@echo "=== Z3 HCover Reachability Witnesses (ALL MUST BE SAT, rc=0!) ==="
	@test -s gen/covers.list || { echo "[FAIL] gen/covers.list missing or empty"; exit 1; }
	@n=$$(grep -c . gen/covers.list); if [ "$$n" -ne $(BMC_COVERS) ]; then \
	  echo "[FAIL] gen/covers.list lists $$n covers, expected $(BMC_COVERS)"; exit 1; fi
	@set -e; for f in $$(cat gen/covers.list); do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  echo "  [COV] z3 gen/$$f.smt2 -> $$out (rc=$$rc, reachable!)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "sat" ]; then echo "[FAIL] Cover $$f returned rc=$$rc out='$$out' (expected exact sat)!"; exit 1; fi; \
	done
	@echo "=== Z3 Spacer (IC3/PDR) Automatic Unbounded Invariant Synthesis (POS=sat, MUTANT=unsat, rc=0!) ==="
	@set -e; for f in $(BMC_SPACER); do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  echo "  [IC3] z3 Spacer gen/$$f.smt2 -> $$out (rc=$$rc, unbounded invariant synthesized!)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "sat" ]; then echo "[FAIL] Spacer $$f returned rc=$$rc out='$$out' (expected exact sat)!"; exit 1; fi; \
	done
	@out=$$(z3 gen/Mutant_Spacer_SkidBuffer32_bug_chc.smt2 2>&1); rc=$$?; \
	  echo "  [IC3-NEG] z3 Spacer gen/Mutant_Spacer_SkidBuffer32_bug_chc.smt2 -> $$out (rc=$$rc, bug caught!)"; \
	  if [ $$rc -ne 0 ] || [ "$$out" != "unsat" ]; then echo "[FAIL] Spacer mutant returned rc=$$rc out='$$out' (expected exact unsat)!"; exit 1; fi
	@echo "=== Non-Vacuity & Adversarial Soundness Mutant Audit (ALL MUST BE SAT, rc=0!) ==="
	@set -e; for f in $(BMC_MUTANTS); do \
	  out=$$(z3 gen/$$f.smt2 2>&1); rc=$$?; \
	  first=$$(printf '%s\n' "$$out" | head -n 1); \
	  echo "  [NEG] z3 gen/$$f.smt2 -> $$first (rc=$$rc, bug caught!)"; \
	  if [ $$rc -ne 0 ] || [ "$$first" != "sat" ]; then echo "[FAIL] Mutant $$f returned rc=$$rc out='$$out' (expected sat — soundness/vacuity risk!)"; exit 1; fi; \
	done
	@echo "=== ALL $(words $(BMC_POS)) UNSAT ($(words $(BMC_REQUIRE_INDUCTIVE)) REQUIRED-INDUCTIVE) + $(BMC_COVERS) HCOVER + $(words $(BMC_SPACER)) SPACER IC3 + $(words $(BMC_MUTANTS)) MUTANTS + 1 SPACER MUTANT PASSED (FAIL-CLOSED)! ==="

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
	@echo "=== Unbounded multi-clock LEC (clocks are free inputs, arbitrary edge interleaving) ==="
	@$(LEC) AsyncFIFO4DualClk gen/AsyncFIFO4DualClk.sv gen/AsyncFIFO4DualClk_firtool.sv --multiclock 2>/dev/null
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
	@sed '0,/posedge rd_clk/s//posedge wr_clk/' gen/AsyncFIFO4DualClk.sv > gen/mutants/AsyncFIFO4DualClk_wrongclk.sv
	@if cmp -s gen/mutants/AsyncFIFO4DualClk_wrongclk.sv gen/AsyncFIFO4DualClk.sv; then echo "[FAIL] wrong-clock mutant not injected"; exit 1; fi
	@rc=0; out=$$($(LEC) AsyncFIFO4DualClk gen/AsyncFIFO4DualClk.sv gen/mutants/AsyncFIFO4DualClk_wrongclk.sv --multiclock 2>/dev/null) || rc=$$?; \
	if [ $$rc -ne 1 ] || ! printf '%s' "$$out" | grep -q "counterexample at cycle"; then echo "[FAIL] wrong-clock mutant not rejected (rc=$$rc): $$out"; exit 1; fi; \
	echo "  [LEC NEG PASS] gen/mutants/AsyncFIFO4DualClk_wrongclk.sv (read side on wr_clk) rejected: $$(printf '%s' "$$out" | grep -o 'counterexample at cycle [0-9]*')"
	@rc=0; out=$$($(LEC) AsyncFIFO4DualClk gen/AsyncFIFO4DualClk.sv gen/mutants/AsyncFIFO4DualClk_wrongclk.sv 2>/dev/null) || rc=$$?; \
	if [ $$rc -ne 2 ]; then echo "[FAIL] single-clock LEC on a 2-clock design did not refuse (rc=$$rc): $$out"; exit 1; fi; \
	echo "  [LEC NEG PASS] single-clock mode refuses a 2-clock design (must use --multiclock)"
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
	@python3 scripts/trust_scan.py --fail-on sorry,axiom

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

# Count cells of type $(2) in a yosys `stat` dump $(1) (prints 0 when absent).
cellcount = $$(awk '$$2 == "$(2)" && $$1 ~ /^[0-9]+$$/ {n += $$1} END {print n + 0}' $(1))

xilinx: gen
	@echo "=== Xilinx UltraScale+ Primitives (URAM288 / RAMB36E2 / DSP48E2 / HBM IP) + XDC Timing (FAIL-CLOSED) ==="
	@python3 scripts/check_xilinx_prims.py gen/xilinx_prims.txt $$(yosys-config --datdir)/xilinx/cells_xtra.v
	@set -e; for d in URAMScratchpad URAMInferred XilinxPrimsDemo HBMPortDemo MulPipeTop32; do \
	  firtool --format=fir --disable-all-randomization --strip-debug-info --lowering-options=disallowLocalVariables,disallowPackedArrays gen/$$d.fir -o gen/$${d}_firtool.sv; \
	  echo "  [FIRTOOL PASS] gen/$$d.fir -> gen/$${d}_firtool.sv"; \
	done
	@set -e; for sv in gen/URAMScratchpad.sv gen/URAMScratchpad_firtool.sv; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS $$sv; synth_xilinx -family xcup -top URAMScratchpad; tee -q -o gen/URAMScratchpad_xcup.stat stat"; \
	  n=$(call cellcount,gen/URAMScratchpad_xcup.stat,URAM288); \
	  if [ "$$n" != "1" ]; then echo "[FAIL] $$sv: expected exactly 1 URAM288 after synth_xilinx -family xcup, got $$n"; exit 1; fi; \
	  echo "  [XCUP PASS] $$sv -> synth_xilinx -family xcup: $$n x URAM288 (blackbox pins & params validated by yosys cells_xtra.v)"; \
	done
	@yosys -q -p "read_verilog -sv -DSYNTHESIS gen/URAMInferred.sv; synth_xilinx -family xcup -uram -top URAMInferred; tee -q -o gen/URAMInferred_xcup.stat stat"; \
	  n=$(call cellcount,gen/URAMInferred_xcup.stat,URAM288); \
	  if [ "$$n" -lt 1 ]; then echo "[FAIL] URAMInferred: memBRAM 4096x72 not mapped to URAM288 (got $$n)"; exit 1; fi; \
	  echo "  [XCUP PASS] gen/URAMInferred.sv (portable memBRAM) -> synth_xilinx -family xcup -uram: $$n x URAM288"
	@yosys -q -p "read_verilog -sv -DSYNTHESIS gen/XilinxPrimsDemo.sv; synth_xilinx -family xcup -top XilinxPrimsDemo; tee -q -o gen/XilinxPrimsDemo_xcup.stat stat"; \
	  d=$(call cellcount,gen/XilinxPrimsDemo_xcup.stat,DSP48E2); b=$(call cellcount,gen/XilinxPrimsDemo_xcup.stat,RAMB36E2); \
	  if [ "$$d" != "1" ] || [ "$$b" != "1" ]; then echo "[FAIL] XilinxPrimsDemo: DSP48E2=$$d RAMB36E2=$$b (expected 1/1)"; exit 1; fi; \
	  echo "  [XCUP PASS] gen/XilinxPrimsDemo.sv: 1 x DSP48E2 + 1 x RAMB36E2"
	@yosys -q -p "read_verilog -sv -DSYNTHESIS gen/hbm_0_stub.v gen/HBMPortDemo.sv; hierarchy -check -top HBMPortDemo; synth_xilinx -family xcup -top HBMPortDemo; tee -q -o gen/HBMPortDemo_xcup.stat stat"; \
	  n=$(call cellcount,gen/HBMPortDemo_xcup.stat,hbm_0); \
	  if [ "$$n" != "1" ]; then echo "[FAIL] HBMPortDemo: expected 1 hbm_0 blackbox, got $$n"; exit 1; fi; \
	  echo "  [XCUP PASS] gen/HBMPortDemo.sv elaborates against port-accurate gen/hbm_0_stub.v (1 x hbm_0 blackbox)"
	@echo "=== Negative: misspelled URAM288 pin / parameter MUST be rejected by yosys ==="
	@sed 's/\.DOUT_A(/.DOUT_Q(/' gen/URAMScratchpad.sv > gen/URAMScratchpad_badpin.sv
	@sed 's/\.OREG_A(/.OREG_Q(/' gen/URAMScratchpad.sv > gen/URAMScratchpad_badparam.sv
	@set -e; for m in badpin badparam; do \
	  if yosys -q -p "read_verilog -sv -DSYNTHESIS gen/URAMScratchpad_$$m.sv; synth_xilinx -family xcup -top URAMScratchpad" > gen/URAMScratchpad_$$m.log 2>&1; then \
	    echo "[FAIL] yosys accepted mutant gen/URAMScratchpad_$$m.sv"; exit 1; fi; \
	  echo "  [NEG PASS] $$(grep -m1 ERROR gen/URAMScratchpad_$$m.log)"; \
	done
	@echo "=== URAM288 co-simulation: blackbox+stub === portable memBRAM === read-first golden (iverilog) ==="
	@mkdir -p sim/obj_xilinx
	@iverilog -g2012 -DSYNTHESIS -o sim/obj_xilinx/tb_uram sim/xilinx/tb_uram.v sim/xilinx/URAM288_stub.v gen/URAMScratchpad.sv gen/URAMInferred.sv
	@out=$$(vvp -n sim/obj_xilinx/tb_uram 2>&1); rc=$$?; \
	  if [ $$rc -ne 0 ] || ! printf '%s\n' "$$out" | grep -q "URAM COSIM PASS"; then printf '%s\n' "$$out"; echo "[FAIL] URAM co-simulation (rc=$$rc)"; exit 1; fi; \
	  echo "  [COSIM PASS] $$(printf '%s\n' "$$out" | grep 'URAM COSIM PASS')"
	@iverilog -g2012 -DSYNTHESIS -o sim/obj_xilinx/tb_uram_fir sim/xilinx/tb_uram.v sim/xilinx/URAM288_stub.v gen/URAMScratchpad_firtool.sv gen/URAMInferred_firtool.sv
	@out=$$(vvp -n sim/obj_xilinx/tb_uram_fir 2>&1); rc=$$?; \
	  if [ $$rc -ne 0 ] || ! printf '%s\n' "$$out" | grep -q "URAM COSIM PASS"; then printf '%s\n' "$$out"; echo "[FAIL] URAM co-simulation of CIRCT firtool SV (rc=$$rc)"; exit 1; fi; \
	  echo "  [COSIM PASS] CIRCT firtool SV: $$(printf '%s\n' "$$out" | grep 'URAM COSIM PASS')"
	@sed "s/\.RDB_WR_A(1'b0)/.RDB_WR_A(1'b1)/" gen/URAMScratchpad.sv > gen/URAMScratchpad_mut.sv
	@if cmp -s gen/URAMScratchpad.sv gen/URAMScratchpad_mut.sv; then echo "[FAIL] RDB_WR_A mutant was not injected"; exit 1; fi
	@iverilog -g2012 -DSYNTHESIS -o sim/obj_xilinx/tb_uram_mut sim/xilinx/tb_uram.v sim/xilinx/URAM288_stub.v gen/URAMScratchpad_mut.sv gen/URAMInferred.sv
	@if vvp -n sim/obj_xilinx/tb_uram_mut > gen/URAMScratchpad_mut.log 2>&1; then echo "[FAIL] co-simulation accepted RDB_WR_A mutant"; exit 1; fi; \
	  echo "  [COSIM NEG PASS] $$(grep -m1 'COSIM FAIL' gen/URAMScratchpad_mut.log)"
	@echo "=== XDC timing-constraint lint (clocks / CDC / IO delays vs. generated SV ports) ==="
	@set -e; \
	python3 scripts/check_xdc.py gen/URAMScratchpad.xdc gen/URAMScratchpad.sv URAMScratchpad --expect create_clock=1 --expect set_input_delay=10 --expect set_output_delay=2; \
	python3 scripts/check_xdc.py gen/XilinxPrimsDemo.xdc gen/XilinxPrimsDemo.sv XilinxPrimsDemo --expect create_clock=1; \
	python3 scripts/check_xdc.py gen/HBMPortDemo.xdc gen/HBMPortDemo.sv HBMPortDemo --expect create_clock=3 --expect set_clock_groups=3; \
	python3 scripts/check_xdc.py gen/AsyncFIFO4DualClk_timing.xdc gen/AsyncFIFO4DualClk.sv AsyncFIFO4DualClk --expect create_clock=2 --expect set_max_delay=3 --expect set_bus_skew=3 --expect set_clock_groups=0 --expect set_property=5; \
	python3 scripts/check_xdc.py gen/AsyncFIFO4DualClk_groups.xdc gen/AsyncFIFO4DualClk.sv AsyncFIFO4DualClk --expect create_clock=2 --expect set_clock_groups=1 --expect set_false_path=3 --expect set_max_delay=0
	@sed 's/get_clocks {wr_clk}/get_clocks {wr_clkx}/' gen/AsyncFIFO4DualClk_timing.xdc > gen/AsyncFIFO4DualClk_badclk.xdc
	@if python3 scripts/check_xdc.py gen/AsyncFIFO4DualClk_badclk.xdc gen/AsyncFIFO4DualClk.sv AsyncFIFO4DualClk > gen/xdc_neg.log 2>&1; then \
	  echo "[FAIL] XDC lint accepted undefined clock"; exit 1; fi; echo "  [XDC NEG PASS] $$(cat gen/xdc_neg.log)"
	@sed 's/^set_bus_skew -from \[get_cells[^]]*\]/set_bus_skew -from [get_clocks {wr_clk}]/' gen/AsyncFIFO4DualClk_timing.xdc > gen/AsyncFIFO4DualClk_badskew.xdc
	@if python3 scripts/check_xdc.py gen/AsyncFIFO4DualClk_badskew.xdc gen/AsyncFIFO4DualClk.sv AsyncFIFO4DualClk > gen/xdc_neg_skew.log 2>&1; then \
	  echo "[FAIL] XDC lint accepted clock object in set_bus_skew"; exit 1; fi; echo "  [XDC NEG PASS] $$(cat gen/xdc_neg_skew.log)"
	@echo "=== XILINX PASS: primitives pin-exact, URAM288 mapped & co-simulated, XDC constraints linted (FAIL-CLOSED) ==="

# Hardware-in-the-loop harness (scripts/hw/): every single-clock difftest case wrapped in an AXI4-Lite
# register harness that the host steps one clock-enabled cycle at a time. `hwtest-sim` runs the exact
# command list the FPGA host uses against a Verilator model of the harness (no hardware, no cloud
# credentials). The AWS F2 build and run are manual: see scripts/hw/README.md.
hwtest-sim: difftest
	@mkdir -p gen/hw
	@python3 scripts/hw/f2_harness.py gen/hw $$(python3 scripts/hw/f2_harness.py --list-cases gen/difftest)
	@python3 scripts/hw/f2_replay.py script gen/hw/cases.json gen/hw/cmds.txt
	@verilator --cc --exe --build -j 0 -O2 -DSYNTHESIS -Wno-fatal -Wno-lint -Wno-style --top-module lhw_harness \
	  --Mdir gen/hw/obj gen/hw/lhw_harness.sv sim/hw/tb_f2_harness.cpp > gen/hw/verilator.log 2>&1 || { tail -20 gen/hw/verilator.log; exit 1; }
	@./gen/hw/obj/Vlhw_harness gen/hw/cmds.txt
	@echo "=== Non-vacuity: a stuck-high clock enable MUST produce mismatches ==="
	@sed 's/\.lhw_ce(step)/.lhw_ce(1'"'"'b1)/' gen/hw/lhw_harness.sv > gen/hw/lhw_harness_cestuck.sv
	@verilator --cc --exe --build -j 0 -O2 -DSYNTHESIS -Wno-fatal -Wno-lint -Wno-style --top-module lhw_harness \
	  --Mdir gen/hw/obj_stuck gen/hw/lhw_harness_cestuck.sv sim/hw/tb_f2_harness.cpp > gen/hw/verilator_stuck.log 2>&1
	@if ./gen/hw/obj_stuck/Vlhw_harness gen/hw/cmds.txt > gen/hw/stuck.log; then echo "[FAIL] stuck clock enable was not detected"; exit 1; fi; \
	  echo "  [NEG PASS] $$(tail -1 gen/hw/stuck.log)"

clean:
	rm -rf gen sim/obj_* build/asic tt/test/sim_build tt/test/results.xml tt/runs

.PHONY: explore
explore: build
	python3 scripts/explore.py examples/explore/Mux.lean
