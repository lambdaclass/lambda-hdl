.PHONY: all build gen firtool cppsim verilator bmc audit yosys clean

DESIGNS := PipelinedMAC4 GuardedFIFO4 SyncBRAM256 DualCoreTop SkidBuffer32 RRArbiter4

all: build gen firtool cppsim verilator bmc audit

build:
	lake build

gen: build
	mkdir -p gen
	lake exe lambda-hdl-gen

firtool: gen
	set -e; for d in $(DESIGNS) CDCSync2FF SplitToAXI4Bridge; do \
	  firtool --format=fir --disable-all-randomization --strip-debug-info --verification-flavor=if-else-fatal gen/$$d.fir -o gen/$${d}_firtool.sv; \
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
	  -Isim/obj_firtool_PipelinedMAC4 -Isim/obj_firtool_GuardedFIFO4 -Isim/obj_firtool_SyncBRAM256 \
	  -Isim/obj_firtool_DualCoreTop -Isim/obj_firtool_SkidBuffer32 -Isim/obj_firtool_RRArbiter4 \
	  sim/tb_showcase.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated_threads.cpp \
	  sim/obj_firtool_PipelinedMAC4/VPipelinedMAC4__ALL.a \
	  sim/obj_firtool_GuardedFIFO4/VGuardedFIFO4__ALL.a \
	  sim/obj_firtool_SyncBRAM256/VSyncBRAM256__ALL.a \
	  sim/obj_firtool_DualCoreTop/VDualCoreTop__ALL.a \
	  sim/obj_firtool_SkidBuffer32/VSkidBuffer32__ALL.a \
	  sim/obj_firtool_RRArbiter4/VRRArbiter4__ALL.a \
	  -pthread -o sim/obj_firtool_DualCoreTop/run_firtool
	./sim/obj_firtool_DualCoreTop/run_firtool
	@echo "=== Verilator Flow B: Direct Standalone SystemVerilog ==="
	@for d in $(DESIGNS); do \
	  verilator --cc --build -j 0 --top-module $$d --prefix V$$d \
	    --Mdir sim/obj_direct_$$d gen/$$d.sv -Wno-WIDTH -Wno-UNUSED; \
	done
	c++ -O2 -std=c++17 \
	  -I$$(verilator -getenv VERILATOR_ROOT)/include -I$$(verilator -getenv VERILATOR_ROOT)/include/vltstd \
	  -Isim/obj_direct_PipelinedMAC4 -Isim/obj_direct_GuardedFIFO4 -Isim/obj_direct_SyncBRAM256 \
	  -Isim/obj_direct_DualCoreTop -Isim/obj_direct_SkidBuffer32 -Isim/obj_direct_RRArbiter4 \
	  sim/tb_showcase.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated_threads.cpp \
	  sim/obj_direct_PipelinedMAC4/VPipelinedMAC4__ALL.a \
	  sim/obj_direct_GuardedFIFO4/VGuardedFIFO4__ALL.a \
	  sim/obj_direct_SyncBRAM256/VSyncBRAM256__ALL.a \
	  sim/obj_direct_DualCoreTop/VDualCoreTop__ALL.a \
	  sim/obj_direct_SkidBuffer32/VSkidBuffer32__ALL.a \
	  sim/obj_direct_RRArbiter4/VRRArbiter4__ALL.a \
	  -pthread -o sim/obj_direct_DualCoreTop/run_direct
	./sim/obj_direct_DualCoreTop/run_direct

bmc: gen
	@echo "=== Live Z3 Formal Verification: 16-Cycle BMC + Unbounded k-Induction (ALL t >= 0!) ==="
	@set -e; for f in SkidBuffer32_bmc SkidBuffer32_kind GuardedFIFO4_bmc GuardedFIFO4_kind SplitToAXI4Bridge_bmc SplitToAXI4Bridge_kind; do \
	  res=$$(z3 gen/$$f.smt2); \
	  echo "  z3 gen/$$f.smt2 -> $$res"; \
	  if [ "$$res" != "unsat" ]; then echo "[FAIL] $$f returned $$res (expected unsat)!"; exit 1; fi; \
	done
	@echo "=== ALL 6 FORMAL SMT-LIB2 PROOFS (BMC + UNBOUNDED k-INDUCTION) RETURNED UNSAT! ==="

audit: build
	lake env lean LambdaHDL/Proofs/Audit.lean

yosys: firtool
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SyncBRAM256.sv; synth_xilinx -top SyncBRAM256 -family xc7; stat" | awk '/=== SyncBRAM256 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/DualCoreTop_firtool.sv; synth_xilinx -top DualCoreTop -family xc7; stat" | awk '/=== DualCoreTop ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SkidBuffer32.sv; synth_xilinx -top SkidBuffer32 -family xc7; stat" | awk '/=== SkidBuffer32 ===/,/Estimated number/'
	yosys -p "read_verilog -sv -DSYNTHESIS gen/SplitToAXI4Bridge.sv; synth_xilinx -top SplitToAXI4Bridge -family xc7; stat" | awk '/=== SplitToAXI4Bridge ===/,/Estimated number/'

clean:
	rm -rf gen sim/obj_*
