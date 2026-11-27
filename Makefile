.PHONY: all build gen firtool verilator audit yosys clean

DESIGNS := PipelinedMAC4 GuardedFIFO4 SyncBRAM256 DualCoreTop

all: build gen firtool verilator audit

build:
	lake build

gen: build
	mkdir -p gen
	lake exe lambda-hdl-gen

firtool: gen
	for d in $(DESIGNS); do \
	  firtool --format=fir --disable-all-randomization --strip-debug-info gen/$$d.fir -o gen/$${d}_firtool.sv; \
	done
	@echo "=== Checking true hierarchy in gen/DualCoreTop_firtool.sv ==="
	@grep -nE "^module |VecMACCore u_core" gen/DualCoreTop_firtool.sv

verilator: firtool
	@echo "=== Verilator Flow A: CIRCT firtool SystemVerilog ==="
	@for d in $(DESIGNS); do \
	  verilator --cc --build -j 0 --top-module $$d --prefix V$$d \
	    --Mdir sim/obj_firtool_$$d gen/$${d}_firtool.sv -Wno-WIDTH -Wno-UNUSED; \
	done
	c++ -O2 -std=c++17 \
	  -I$$(verilator -getenv VERILATOR_ROOT)/include -I$$(verilator -getenv VERILATOR_ROOT)/include/vltstd \
	  -Isim/obj_firtool_PipelinedMAC4 -Isim/obj_firtool_GuardedFIFO4 -Isim/obj_firtool_SyncBRAM256 -Isim/obj_firtool_DualCoreTop \
	  sim/tb_showcase.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated_threads.cpp \
	  sim/obj_firtool_PipelinedMAC4/VPipelinedMAC4__ALL.a \
	  sim/obj_firtool_GuardedFIFO4/VGuardedFIFO4__ALL.a \
	  sim/obj_firtool_SyncBRAM256/VSyncBRAM256__ALL.a \
	  sim/obj_firtool_DualCoreTop/VDualCoreTop__ALL.a \
	  -pthread -o sim/obj_firtool_DualCoreTop/run_firtool
	./sim/obj_firtool_DualCoreTop/run_firtool
	@echo "=== Verilator Flow B: Direct Standalone SystemVerilog ==="
	@for d in $(DESIGNS); do \
	  verilator --cc --build -j 0 --top-module $$d --prefix V$$d \
	    --Mdir sim/obj_direct_$$d gen/$$d.sv -Wno-WIDTH -Wno-UNUSED; \
	done
	c++ -O2 -std=c++17 \
	  -I$$(verilator -getenv VERILATOR_ROOT)/include -I$$(verilator -getenv VERILATOR_ROOT)/include/vltstd \
	  -Isim/obj_direct_PipelinedMAC4 -Isim/obj_direct_GuardedFIFO4 -Isim/obj_direct_SyncBRAM256 -Isim/obj_direct_DualCoreTop \
	  sim/tb_showcase.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated.cpp \
	  $$(verilator -getenv VERILATOR_ROOT)/include/verilated_threads.cpp \
	  sim/obj_direct_PipelinedMAC4/VPipelinedMAC4__ALL.a \
	  sim/obj_direct_GuardedFIFO4/VGuardedFIFO4__ALL.a \
	  sim/obj_direct_SyncBRAM256/VSyncBRAM256__ALL.a \
	  sim/obj_direct_DualCoreTop/VDualCoreTop__ALL.a \
	  -pthread -o sim/obj_direct_DualCoreTop/run_direct
	./sim/obj_direct_DualCoreTop/run_direct

audit: build
	lake env lean LambdaHDL/Proofs/Audit.lean

yosys: firtool
	yosys -p "read_verilog -sv gen/SyncBRAM256.sv; synth_xilinx -top SyncBRAM256 -family xc7; stat" | awk '/=== SyncBRAM256 ===/,/Estimated number/'
	yosys -p "read_verilog -sv gen/DualCoreTop_firtool.sv; synth_xilinx -top DualCoreTop -family xc7; stat" | awk '/=== DualCoreTop ===/,/Estimated number/'

clean:
	rm -rf gen sim/obj_*
