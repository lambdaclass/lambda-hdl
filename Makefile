.PHONY: all build gen firtool cppsim verilator bmc lec arcilator audit yosys clean

DESIGNS := PipelinedMAC4 GuardedFIFO4 SyncBRAM256 DualCoreTop SkidBuffer32 RRArbiter4 Sync2R1W256 ByteMaskBRAM256 LookupROM64 CombMACChain_ElasticPipe2 UARTTx SPIMaster

all: build gen firtool cppsim verilator bmc lec arcilator audit

build:
	lake build

gen: build
	mkdir -p gen
	lake exe lambda-hdl-gen

firtool: gen
	set -e; for d in $(DESIGNS) CDCSync2FF SplitToAXI4Bridge AXI4LiteCSR AXI4Mux4 AXI4BurstDMA AXISSkid32 AXISWidthUp32to64 AXI4Crossbar2x2 AsyncFIFO4 AsyncFIFO4DualClk CombMACChain_Pipe2 DualSkidTop ContractGate; do \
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
	@for d in $(DESIGNS); do \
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
	@for d in $(DESIGNS); do \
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
	@echo "=== Live Z3 Formal Verification: 28 BMC/k-Induction/Hierarchical/Compositional + 3 CEC (ALL MUST BE UNSAT) ==="
	@set -e; for f in SkidBuffer32_bmc SkidBuffer32_kind GuardedFIFO4_bmc GuardedFIFO4_kind SplitToAXI4Bridge_bmc SplitToAXI4Bridge_kind AXI4LiteCSR_bmc AXI4LiteCSR_kind AXI4Mux4_bmc AXI4Mux4_kind AXI4BurstDMA_bmc AXI4BurstDMA_kind AXISSkid32_bmc AXISSkid32_kind AXISWidthUp32to64_bmc AXISWidthUp32to64_kind AXI4Crossbar2x2_bmc AXI4Crossbar2x2_kind UARTTx_bmc UARTTx_kind SPIMaster_bmc SPIMaster_kind AsyncFIFO4_bmc DualSkidTop_hier_bmc DualSkidTop_hier_kind ContractGate_bmc ContractGate_kind ContractWrap_comp_kind CEC_VecMACCore_cse CEC_RRArb4_opt CEC_DeadWire_dce; do \
	  res=$$(z3 gen/$$f.smt2 | head -n 1); \
	  echo "  [POS] z3 gen/$$f.smt2 -> $$res"; \
	  if [ "$$res" != "unsat" ]; then echo "[FAIL] $$f returned $$res (expected unsat)!"; exit 1; fi; \
	done
	@echo "=== Non-Vacuity Mutant Bug-Injection Audit (7 Buggy Circuits — ALL MUST BE SAT!) ==="
	@set -e; for f in Mutant_SkidBuffer32_bug_bmc Mutant_DualSkidTop_hier_bmc Mutant_ContractGate_noassume_bmc Mutant_AXI4Bridge_bug_bmc Mutant_AXI4BurstDMA_bug_bmc Mutant_UARTTx_bug_bmc Mutant_CEC_bug; do \
	  res=$$(z3 gen/$$f.smt2 | head -n 1); \
	  echo "  [NEG] z3 gen/$$f.smt2 -> $$res (bug caught!)"; \
	  if [ "$$res" != "sat" ]; then echo "[FAIL] Mutant $$f returned $$res (expected sat — vacuous proof risk!)"; exit 1; fi; \
	done
	@echo "=== ALL 31 POSITIVE PROOFS UNSAT + ALL 7 BUGGY MUTANTS CAUGHT AS SAT! ==="

lec: firtool
	@echo "=== Exhaustive Non-Vacuous Backend LEC (Yosys Pure I/O Miter SAT: Direct SV === CIRCT firtool SV!) ==="
	@set -e; for d in PipelinedMAC4 GuardedFIFO4 SkidBuffer32 RRArbiter4 SplitToAXI4Bridge AXI4LiteCSR AXI4Mux4 AXI4BurstDMA AXISSkid32 AXISWidthUp32to64 AXI4Crossbar2x2 UARTTx SPIMaster AsyncFIFO4 DualSkidTop ContractGate LookupROM64; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; prep -top $$d; memory_map; flatten; rename $$d gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/$${d}_firtool.sv; prep -top $$d; memory_map; flatten; rename $$d gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter"; \
	  echo "  [LEC PASS] Direct gen/$$d.sv === CIRCT gen/$${d}_firtool.sv (8-cycle pure I/O miter SAT proved!)"; \
	done
	@set -e; for d in CombMACChain_Pipe2 CombMACChain_ElasticPipe2; do \
	  yosys -q -p "read_verilog -sv -DSYNTHESIS gen/$$d.sv; prep -top $$d; opt; rename $$d gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/$${d}_firtool.sv; prep -top $$d; opt; rename $$d gate; design -copy-from gold -as gold gold; equiv_make gold gate equiv; prep -top equiv; equiv_simple -undef; equiv_induct -undef; equiv_status -assert"; \
	  echo "  [LEC PASS] Direct gen/$$d.sv === CIRCT gen/$${d}_firtool.sv (AutoPipeline LEC proved!)"; \
	done
	@echo "=== Non-Vacuity LEC Mutant Test (1-bit inverted output MUST fail sat -verify!) ==="
	@sed 's/assign out_valid = /assign out_valid = ~/' gen/SkidBuffer32.sv > gen/SkidBuffer32_mutant.sv
	@if yosys -q -p "read_verilog -sv -DSYNTHESIS gen/SkidBuffer32_mutant.sv; prep -top SkidBuffer32; memory_map; flatten; rename SkidBuffer32 gold; design -stash gold; read_verilog -sv -DSYNTHESIS gen/SkidBuffer32_firtool.sv; prep -top SkidBuffer32; memory_map; flatten; rename SkidBuffer32 gate; design -copy-from gold -as gold gold; miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -seq 8 -set-init-zero -set-at 1 in_reset 1 -set-at 2 in_reset 0 miter" 2>/dev/null; then \
	  echo "[FAIL] Mutant LEC unexpectedly passed!"; exit 1; \
	else \
	  echo "  [LEC NEG PASS] Mutant SkidBuffer32_mutant.sv REJECTED by Yosys pure I/O miter SAT!"; \
	fi

arcilator: gen
	@echo "=== Native Compiled CIRCT arcilator LLVM C++ Execution & Benchmark Flow ==="
	mkdir -p sim/obj_arcilator
	@set -e; for d in PipelinedMAC4 GuardedFIFO4 SkidBuffer32 RRArbiter4 UARTTx SPIMaster; do \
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
	  -o sim/obj_arcilator/run_arcilator
	./sim/obj_arcilator/run_arcilator

audit: build
	lake env lean LambdaHDL/Proofs/Audit.lean

yosys: firtool
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SyncBRAM256.sv; synth_xilinx -top SyncBRAM256 -family xc7; stat" | awk '/=== SyncBRAM256 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/Sync2R1W256.sv; synth_xilinx -top Sync2R1W256 -family xc7; stat" | awk '/=== Sync2R1W256 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/ByteMaskBRAM256.sv; synth_xilinx -top ByteMaskBRAM256 -family xc7; stat" | awk '/=== ByteMaskBRAM256 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/LookupROM64.sv; synth_xilinx -top LookupROM64 -family xc7; stat" | awk '/=== LookupROM64 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/AsyncFIFO4DualClk.sv; synth_xilinx -top AsyncFIFO4DualClk -family xc7; stat" | awk '/=== AsyncFIFO4DualClk ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/DualCoreTop_firtool.sv; synth_xilinx -top DualCoreTop -family xc7; stat" | awk '/=== DualCoreTop ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SkidBuffer32.sv; synth_xilinx -top SkidBuffer32 -family xc7; stat" | awk '/=== SkidBuffer32 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SplitToAXI4Bridge.sv; synth_xilinx -top SplitToAXI4Bridge -family xc7; stat" | awk '/=== SplitToAXI4Bridge ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/AXI4LiteCSR.sv; synth_xilinx -top AXI4LiteCSR -family xc7; stat" | awk '/=== AXI4LiteCSR ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/AXI4Mux4.sv; synth_xilinx -top AXI4Mux4 -family xc7; stat" | awk '/=== AXI4Mux4 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/AXI4BurstDMA.sv; synth_xilinx -top AXI4BurstDMA -family xc7; stat" | awk '/=== AXI4BurstDMA ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/AXI4Crossbar2x2.sv; synth_xilinx -top AXI4Crossbar2x2 -family xc7; stat" | awk '/=== AXI4Crossbar2x2 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/AXISWidthUp32to64.sv; synth_xilinx -top AXISWidthUp32to64 -family xc7; stat" | awk '/=== AXISWidthUp32to64 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/UARTTx.sv; synth_xilinx -top UARTTx -family xc7; stat" | awk '/=== UARTTx ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SPIMaster.sv; synth_xilinx -top SPIMaster -family xc7; stat" | awk '/=== SPIMaster ===/,/Estimated number/'

clean:
	rm -rf gen sim/obj_*
