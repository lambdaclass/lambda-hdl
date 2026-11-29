# `lambda-hdl` (λ-HDL) v0.17

**A clean-sheet, formally verified, deeply-embedded Hardware Description Language in Lean 4, Verified AI Hardware Synthesis Loop, and End-to-End Flashable FPGA Bitstream Toolchain — combining Bluespec/Koika Guarded Atomic Rules with a proved full-$N$-rule ORAAT Maximal Scheduler, Fail-Closed SMT2 Verification (`QF_ABV` BRAM Arrays, Prefix-Scoped BMC, Unbounded $k$-Induction, Unbounded Dual-Clock `AsyncFIFO4DualClk` Queue Refinement, `HCover`, Z3 Spacer IC3/PDR, Non-Circular Assume-Guarantee, & Lean↔SMT2 Diff Oracles), Stuttering Trace Refinement (`Refinement.run_refines`), Whole-Module Soundness Proofs (`stepModule_opt_eq`, memory-aware `stepModule_dce_eq`, `stepModule_autoSchedule_perm_eq`, `stepModule_cseOutputs_eq`), True Multi-Clock CDC + `stepModuleDomain` + `.sdc`/`.xdc`, Elastic Backpressured `AutoPipeline`, Arbitrary-Width (`>64b`) C++17 & Compiled CIRCT `arcilator` Simulation (336+ MHz), Exhaustive Non-Vacuous Yosys RTL + Post-Synthesis ECP5 Gate-Level LEC, Parameterized Multi-Seed Lattice ECP5 PPA Search (`make ai_loop`), and Real Flashable ULX3S Lattice ECP5-85F Bitstream Generation (`make bitstream` via Project Trellis `ecppack`).**

Built completely from scratch in pure Lean 4 (**zero Sparkle code, zero external Lean dependencies, zero `MetaM` `Lean.Expr` scraping, zero `sorry`, zero `bv_decide`/compiler axioms, zero `panic!`**).

---

## Why `lambda-hdl` v0.17 Supersedes Shallow Stream HDLs (e.g. Sparkle / Clash)

See [docs/COMPARISON_AND_ROADMAP.md](docs/COMPARISON_AND_ROADMAP.md) for a deep engineering comparison.

| Capability | Shallow Stream HDLs (Sparkle) | **`lambda-hdl` v0.17** |
|---|---|---|
| **Embedding & Typing** | Shallow `Nat → α` scraped via fragile `MetaM` macros | **Strongly-typed Deep GADT (`HExpr`, `HRule`, `HModule`, `HDesign`)** + compile-time-verified **`TypedSubMod` / `SubInputWire.bind` / `Sig`** + **Typed `FSM` DSL** + **`BlackBoxInst` (`extmodule`)** |
| **Concurrency & Scheduling** | Giant flat state tuples | **Guarded Atomic Rules (`HRule`)** + **Automatic Maximal Scheduler** proved **whole-module order-independent over ALL $N!$ permutations (`stepModule_autoSchedule_perm_eq`)** + **`EHR2`/`EHR3`** |
| **Pipelining** | Manual register wiring | **Timing-Driven `AutoPipeline`** (free-running & **Elastic Backpressured `autoPipelineElastic`**) with sequential retiming proofs across arbitrary stall schedules |
| **Multi-Clock & CDC** | Single-clock / phantom types only | **True Multi-Clock `HModule`** (`wr_clk`/`rd_clk` → **`2 × BUFG`**) + **Unbounded Dual-Clock Queue Refinement (`AsyncFIFO4DualClk` $\forall t \ge 0$)** + **Per-Domain `stepModuleDomain` / `tick_<dom>()`** + **Static `checkCDC`** + **Stage-1-Scoped `.sdc`/`.xdc`** |
| **Verified Compiler Passes** | Partial / unverified | **Whole-Module `stepModule_opt_eq` / `runModule_opt_eq`**, **Memory-Aware `stepModule_dce_eq`**, **Whole-Module Output DAG CSE `stepModule_cseOutputs_eq`**, & **`cseWireDecl_sound` / `cseOutList_sound`** — **70 theorems, strict pure-kernel allowlist ONLY!** |
| **Formal Model Checking & Refinement** | Manual theorem proving only | **69 Fail-Closed Z3 SMT2 Runs (`rc=0`)**: **`QF_ABV` BRAM Arrays**, **Prefix-Scoped BMC**, **Unbounded $k$-Induction**, **Z3 Spacer IC3/PDR**, **`HCover` Reachability**, **Non-Circular Compositional Assume-Guarantee**, **Lean↔SMT2 Diff Oracles**, and **`Refinement.run_refines`** |
| **Memories & Hierarchy** | Single-port LUTRAM; flattened `.sv` | Explicit **read-first `syncBRAM`** across ALL 5 backends (1R1W, **2R1W `2 × RAMB18E1`**, **Byte-Masked `1 × RAMB18E1`**, **Init ROM**) + **True Hierarchical `SubModInst`** preserved through **CIRCT `firtool 1.163.0`** |
| **Verified SoC IP Library** | Manual bus logic | **Refinement-Verified `DirectMappedCache16`** (write-through + resettable valid bits), **Unbounded-Verified `AsyncFIFO4DualClk`**, **ARM AXI4** (`SplitToAXI4Bridge` w/ 12 monitors, `AXI4BurstDMA`, `AXI4Mux4`, `AXI4Crossbar2x2`), **AXI4-Lite CSR**, **AXI4-Stream**, **`UARTTx`**, **`SPIMaster`**, **`ULX3SDemoSoC`** |
| **Backend Trust, AI PPA Loop & FPGA Bitstream** | Unverified SV emitter; no P&R or bitstream | **5-Way Verified Execution** (incl. **`WideBV<W>` >64b** & **336+ MHz `arcilator`**) + **25/25 RTL LEC + 10/10 Post-Synth ECP5 Gate-Level LEC** + **Multi-Seed Parameterized AI PPA Loop (`make ai_loop`)** + **Flashable 278 KB ULX3S ECP5-85F `.bit` Bitstream (`make bitstream`)** |

---

## Architecture

- **`LambdaHDL/Core/`**:
  - `Type.lean`, `Expr.lean`, `Module.lean` — `HType` (`bit`, `bv w`, `vec n el`), `HExpr` GADT + verified `HExpr.opt`, Guarded Atomic Rules (`HRule`), multi-clock `ClockDomain` + `stepModuleDomain`, `HAssert`, `HAssume`, `HCover`, `BlackBoxInst`, 1R1W/2R1W/Byte-Masked/ROM `MemDecl`, hierarchical `SubModInst`, total executable semantics (`stepModule`, `runDesign`).
  - `Builder.lean`, `Bundle.lean`, `FSM.lean`, `Struct.lean`, `Domain.lean`, `Refinement.lean` — `ModuleM`/`RuleM` DSL, compile-time-checked `TypedSubMod`, typed `FSM` DSL, `submodAutoConnectBundle`, `PackedStruct`, `DSig dom t` (`cdcCross2FF`), and `Refinement.run_refines` + `cacheMemories_eq`.
  - `Check.lean` — Decidable static well-formedness, topological wire-order, `combLUT` acyclicity, recursive-submodule, byte-strobe, and multi-clock `checkCDC` checker.
  - `Schedule.lean`, `AutoSchedule.lean`, `EHR.lean`, `Pipeline.lean`, `AutoPipeline.lean`, `Estimate.lean`, `DAG.lean`, `DCE.lean`.
- **`LambdaHDL/Protocols/` & `LambdaHDL/Examples/`**:
  - `Cache.lean` & `CacheRefinement.lean` — 16-line 32-bit write-through `DirectMappedCache16` with resettable `valid_bits_r`, architectural-memory refinement (`DirectMappedCache16_refine_base/kind`), eviction regression, and cold-reset Yosys proof.
  - `AsyncFIFO.lean` & `AsyncFIFORefinement.lean` — Dual-clock Gray-code `AsyncFIFO4DualClk` with unbounded ($\forall t \ge 0$) 32-bit queue-refinement proof under arbitrary symbolic `tick_wr`/`tick_rd` interleavings + duplicate-read mutant check.
  - `ULX3STop.lean` — Pure Lean 4 board-level `ULX3SDemoSoC` (`DirectMappedCache16` + 115200-baud `UARTTx115200` + non-zero-tag BIST) targeting Radiona ULX3S Lattice ECP5-85F (`scripts/ulx3s_85f.lpf`).
  - `AXI4.lean`, `AXI4Lite.lean`, `AXI4Mux4.lean`, `AXI4Burst.lean`, `AXI4Crossbar.lean`, `AXIS.lean`, `Peripherals.lean`, `Showcase.lean`.
- **`LambdaHDL/Backend/`, `LambdaHDL/Sim/` & `scripts/`**:
  - `FIRRTL.lean`, `Verilog.lean`, `CppSim.lean`, `SMT2.lean`, `VCD.lean`, `SMTVCD.lean`.
  - `scripts/eval_design.py`, `scripts/ppa_search.py`, `scripts/check_axioms.py`, `scripts/gen_arc_header.py`, `scripts/ulx3s_85f.lpf`.

---

## Verified End-to-End Results (v0.17)

### 1. Machine-Checked Lean 4 Proofs (`make audit`)
- **70 zero-`sorry` Lean 4 theorems** verified by the strict allowlist gate (`scripts/check_axioms.py`: ONLY `{propext, Classical.choice, Quot.sound}` permitted — zero `sorryAx`, zero `_native.bv_decide`, zero `ofReduceBool`, zero custom axioms, zero compiler warnings), including `stepModule_opt_eq`, memory-aware `stepModule_dce_eq`, `stepModule_autoSchedule_perm_eq`, `stepModule_cseOutputs_eq`, `cseWireDecl_sound`, and `cseOutList_sound`.

### 2. Live Fail-Closed Z3 Formal Proofs & Adversarial Audit (`make bmc`)
- **69 Fail-Closed Z3 Runs (all checked for exact output + `rc=0`)**:
  - **47/47 Positive Proofs `unsat`**: BMC + Unbounded $k$-Induction across `SkidBuffer32/64`, `GuardedFIFO4/8/16`, `SplitToAXI4Bridge` (**12 ARM AXI4 monitors**), `AXI4LiteCSR`, `AXI4Mux4`, `AXI4BurstDMA`, `AXISSkid32`, `AXISWidthUp32to64`, `AXI4Crossbar2x2`, `UARTTx`, `SPIMaster`, `DirectMappedCache16` (BMC + architectural-memory refinement base/inductive step), `AsyncFIFO4`, **`AsyncFIFO4DualClk` unbounded 32-bit queue refinement (`queue_base` 11ms + `queue_kind` 125ms)**, `DualSkidTop` (hierarchical), `ContractGate`, `ContractWrap` (compositional base/inductive step), 3× CEC (`CSE`, `opt`, `DCE`), and 4× Lean↔SMT2 Differential Trace Oracles.
  - **3/3 `HCover` Reachability Witnesses `sat`**: `cover_cache_hit`, `cover_cache_miss_refill`, and **`AsyncFIFO4DualClk_cover_2pops`** ($\ge 2$ consecutive accepted pops).
  - **4/4 Z3 Spacer (IC3/PDR) Unbounded Invariants `sat`** (`SkidBuffer32`, `GuardedFIFO4`, `UARTTx`, `Stateless`) + **1/1 Spacer Mutant `unsat`**.
  - **14/14 Bug-Injection & Adversarial Soundness Mutants Caught as `sat`** (incl. **`Mutant_AsyncFIFO_DupRead_bmc`**, writable-init-RAM $k$-induction, BMC prefix assumption erasure, hierarchical child-assume circularity, compositional contract break at reset/next, and cache store-without-write).

### 3. Exhaustive Non-Vacuous RTL + Post-Synthesis Gate-Level LEC & Cold-Reset Proofs (`make lec pnr`)
- **25/25 Designs Proved RTL-Equivalent (`Direct SV ≡ CIRCT firtool SV`)**: 22× 8-cycle pure-I/O miter SAT (incl. `GuardedFIFO8/16`, `SkidBuffer64`, and `ULX3SDemoSoC`) + 2× AutoPipeline `equiv_induct` + **`SyncBRAM256` read-under-write collision SAT miter**.
- **10/10 Designs Proved Post-Synthesis Gate-Level Equivalent (`RTL ≡ Yosys synth_ecp5 Gate Netlist`)** over Lattice ECP5 `LUT4`/`TRELLIS_FF`/`TRELLIS_DPR16X4`/`CCU2C` simulation cells (`SkidBuffer32/64`, `AXISSkid32`, `GuardedFIFO4/8/16`, `UARTTx`, `SPIMaster`, `DirectMappedCache16`, `ULX3SDemoSoC`).
- **2/2 Cold-Reset Uninitialized-BRAM Proofs PASS** (`DirectMappedCache16.sv` & `DirectMappedCache16_firtool.sv`) + **1/1 Non-Vacuity LEC Mutant Rejected** (verified exact SAT proof-failure output).

### 4. Parameterized Multi-Seed Verified AI Chip Synthesis Loop (`make ai_loop`)
- **`scripts/eval_design.py`** & **`scripts/ppa_search.py`**: Records exact toolchain versions (`Yosys 0.71`, `nextpnr-ecp5 0.11.1`, `CIRCT firtool-1.163.0`, `Z3 5.4.1`, `ecppack`), enforces fail-closed Z3 + RTL-LEC + Gate-Level LEC, runs 3-seed (`--seed 1,2,3`) Lattice ECP5-85F P&R, maps critical-path FFs back to Lean signals, and emits `gen/ai_loop_pareto.json`:
  - **FIFO Depth Family**: `GuardedFIFO4` (**326.26 MHz** med [312.60..326.26], 190 LUTs, 137 FFs) → `GuardedFIFO8` (**222.77 MHz** med [206.14..239.35], 225 LUTs, 269 FFs) → `GuardedFIFO16` (**211.24 MHz** med [205.42..221.43], 738 LUTs, 529 FFs).
  - **SkidBuffer Width Family**: `SkidBuffer32` (**373.97 MHz** med [338.07..393.08], 70 LUTs, 66 FFs) → `SkidBuffer64` (**331.02 MHz** med [329.92..359.07], 134 LUTs, 130 FFs); `AXISSkid32` (**311.53 MHz** med, 83 LUTs, 76 FFs).
  - **Peripherals & Cache**: `UARTTx` (**184.67 MHz** med, 68 LUTs, 30 FFs), `SPIMaster` (**178.06 MHz** med, 67 LUTs, 31 FFs), `DirectMappedCache16` (**159.87 MHz** med, 219 LUTs, 150 FFs).
  - **Verification Gate Non-Vacuity**: **1/1 Injected Buggy Mutant (`SkidBuffer32_mutant.sv`) Automatically REJECTED** by RTL-LEC before ranking (without clobbering verified netlists on disk).

### 5. Real Flashable ULX3S Lattice ECP5-85F FPGA Bitstream (`make bitstream`)
- **`ULX3SDemoSoC`** (`DirectMappedCache16` + `UARTTx115200` + non-zero-tag `0x1233` write→hit-readback BIST, pure Lean 4):
  - Verified by Lean BIST (`led=0xa6`), Yosys RTL LEC, and Post-Synthesis ECP5 Gate-Level LEC.
  - Pin-constrained Lattice ECP5-85F (`CABGA381`, `scripts/ulx3s_85f.lpf`): **183.96 MHz post-route Fmax** (PASS @ 25 MHz, 293 `TRELLIS_COMB`, 152 `TRELLIS_FF`, 12 `TRELLIS_IO`) → **`ecppack --compress` packs real flashable 278 KB `gen/ULX3SDemoSoC.bit`**!

### 6. 5-Way Simulation Equivalence & Compiled CIRCT `arcilator` Speed (`make cppsim verilator arcilator`)
- **16/16 Native C++17 `CppSim` Simulators PASS** (incl. 128-bit `WideBV<128>` `SplitToAXI4Bridge`, `WideProbe` `sext(65→70)` + 128-bit BRAM, and 3:2 async dual-clock `AsyncFIFO4DualClk`).
- **13/13 Designs Bit-Exact in Verilator (BOTH CIRCT `firtool` SV & Direct SV)** (incl. 22/22 `DirectMappedCache16` eviction/write-through/refill regression).
- **8/8 Native Compiled CIRCT `arcilator` LLVM C++ Models Bit-Exact** (`PipelinedMAC4` **336+ MHz sim**, `GuardedFIFO4`, `SkidBuffer32`, `RRArbiter4`, `UARTTx`, `SPIMaster`, `DirectMappedCache16` 22/22, 128-bit `SplitToAXI4Bridge` 4/4).

### 7. Real FPGA Synthesis (Xilinx XC7 `make yosys`) & Multi-Seed Post-Route P&R (Lattice ECP5-85F `make pnr ai_loop bitstream`)
| Module | XC7 LUTs (LCs) | XC7 FFs / Hard Blocks | ECP5-85F Post-Route Fmax (`nextpnr-ecp5`) | Latches |
|---|---:|---|---:|---:|
| `SyncBRAM256` (1R1W) | 0 | **`1 × RAMB18E1`**, `1 × BUFG` | — | 0 |
| `Sync2R1W256` (2R1W) | 0 | **`2 × RAMB18E1`**, `1 × BUFG` | — | 0 |
| `ByteMaskBRAM256` (`wStrb`) | 2 | **`1 × RAMB18E1`**, `1 × BUFG` | — | 0 |
| `LookupROM64` (Init ROM) | 9 | 12 `FDRE`, `1 × BUFG` | — | 0 |
| `AsyncFIFO4DualClk` (CDC) | 105 | **`2 × BUFG`** (`wr_clk`, `rd_clk`) | — | 0 |
| `DualCoreTop` (Hierarchical) | 228 | 64 `FDRE`, **`24 × DSP48E1`** | — | 0 |
| `ULX3SDemoSoC` (Flashable `.bit`) | — | `DirectMappedCache16` + `UARTTx115200` | **183.96 MHz** (293 LUTs, 152 FFs, 12 IO, **278 KB `.bit`**) | 0 |
| `DirectMappedCache16` (Write-Through) | 111 | 150 `FDRE`, 8 `RAM32M` | **159.87 MHz** med (150 FFs, 219 LUTs) | 0 |
| `SkidBuffer32` / `SkidBuffer64` | 35 / — | 66 `FDRE` / — | **373.97 / 331.02 MHz** med (70 / 134 LUTs) | 0 |
| `GuardedFIFO4` / `8` / `16` | — | — | **326.26 / 222.77 / 211.24 MHz** med (190 / 225 / 738 LUTs) | 0 |
| `UARTTx` / `SPIMaster` | 36 / 34 | 30 / 31 `FDRE` | **184.67 / 178.06 MHz** med (68 / 67 LUTs) | 0 |
| `SplitToAXI4Bridge` (12 monitors) | 18 | `1 × BUFG`, 128b burst R+W | — | 0 |
| `AXI4BurstDMA` / `AXI4LiteCSR` | 6 / 155 | 61 / 145 FFs | — | 0 |
| `AXI4Mux4` / `AXI4Crossbar2x2` | 260 / 405 | 243 / 280 FFs | — | 0 |

---

## Quick Start

```bash
nix develop
make all            # Build Lean + 70 pure-kernel proofs + static/CDC check + FIRRTL/SV/CppSim/VCD/SDC/XDC/SMT2 + firtool + 16 CppSim + 13x2 Verilator + 69 fail-closed Z3 checks + 25 Yosys RTL LEC + 2 cold-reset proofs + 8 arcilator + strict Axiom Allowlist Audit
make yosys pnr      # Xilinx 7-Series synthesis + 4x Post-Synthesis ECP5 Gate-Level LEC + real Lattice ECP5-85F nextpnr-ecp5 post-route place & route
make ai_loop        # Run parameterized 3-seed verified AI chip synthesis & ECP5 PPA Pareto search -> gen/ai_loop_pareto.json
make bitstream      # Synthesize, gate-LEC, place & route, and pack real flashable ULX3S Lattice ECP5-85F bitstream -> gen/ULX3SDemoSoC.bit
```
