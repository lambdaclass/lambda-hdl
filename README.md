# `lambda-hdl` (λ-HDL) v0.14

**A clean-sheet, formally verified, deeply-embedded Hardware Description Language in Lean 4 — combining Bluespec/Koika Guarded Atomic Rules with a proved full-$N$-rule ORAAT Maximal Scheduler, Assume-Guarantee Compositional & Hierarchical SMT2 Verification, True Multi-Clock CDC + Static Checker + `.sdc`/`.xdc` Constraints, Elastic Backpressured `AutoPipeline` with Proved Sequential Retiming, Verified DAG CSE & DCE Compiler Passes, 2R1W / Byte-Masked / ROM FPGA Block RAMs, Native Compiled CIRCT `arcilator` LLVM C++ Execution (340+ MHz sim), Exhaustive Non-Vacuous Yosys Pure-I/O Miter Backend LEC, and Formally Verified SoC Bus & Peripheral IP (AXI4 Full-Burst Bridge/Mux4/DMA/2×2 Crossbar, AXI4-Lite CSR, AXI4-Stream, Dual-Clock AsyncFIFO, UART, SPI).**

Built completely from scratch in pure Lean 4 (**zero Sparkle code, zero external Lean dependencies, zero `MetaM` `Lean.Expr` scraping, zero `sorry`, zero custom axioms, zero `panic!`**).

---

## Why `lambda-hdl` v0.14 Supersedes Shallow Stream HDLs (e.g. Sparkle / Clash)

See [docs/COMPARISON_AND_ROADMAP.md](docs/COMPARISON_AND_ROADMAP.md) for a deep engineering comparison.

| Capability | Shallow Stream HDLs (Sparkle) | **`lambda-hdl` v0.14** |
|---|---|---|
| **Embedding & Typing** | Shallow `Nat → α` scraped via fragile `MetaM` macros | **Strongly-typed Deep GADT (`HExpr`, `HRule`, `HModule`, `HDesign`)** + compile-time-verified **`TypedSubMod` / `SubInputWire.bind` / `Sig`** (port typos rejected by Lean `decide`!) |
| **Concurrency & Scheduling** | Giant flat state tuples | **Guarded Atomic Rules (`HRule`)** + **Bluespec/Koika Automatic Maximal Scheduler** proved **order-independent over ALL $N!$ rule permutations (`autoSchedule_perm_sound`)** + **`EHR2`/`EHR3`** (`ehr2_oraat_sound`, `ehr3_oraat_sound`) |
| **Pipelining** | Manual register wiring | **Timing-Driven `AutoPipeline`** (both free-running & **Elastic Backpressured `autoPipelineElastic`**) with machine-checked sequential retiming proofs across **arbitrary stall schedules (`autoPipeElastic_retiming_sound`)** |
| **Multi-Clock & CDC** | Single-clock / phantom types only | **True Multi-Clock / Multi-Reset `HModule`** (`wr_clk`/`rd_clk` → **`2 × BUFG`** in Xilinx XC7) + **Static `checkCDC` Violation Rejection** + `ASYNC_REG` + **`.sdc`/`.xdc` False-Path Emitters** + `DSig dom t` |
| **Verified Compiler Passes** | Partial / unverified | **Unconditional `HExpr.opt`** (`eval_opt`), **Collision-Free Structural DAG CSE** (`cseExpr_sound`), and **Verified Backward-Liveness DCE** (`dceWires_sound`) — all zero `sorry`! |
| **Formal Model Checking** | Manual theorem proving only | **Live Z3 SMT-LIB2 BMC + Unbounded $k$-Induction ($\forall t \ge 0$) + Hierarchical Multi-Module SMT2 (`emitDesignBMC`/`emitDesignKInductionStep`) + Compositional Assume-Guarantee (`HAssume`, `emitCompositionalKInduction`) + CEC + Counterexample `.vcd` Dumper** |
| **Memories & Hierarchy** | Single-port LUTRAM; flattened `.sv` | Explicit stallable **`syncBRAM`** (1R1W, **2R1W `2 × RAMB18E1`**, **Byte-Masked `wStrb` `1 × RAMB18E1`**, **Pre-Initialized `memROM`**) + **True Hierarchical `SubModInst`** preserved through **CIRCT `firtool 1.163.0`** |
| **Verified SoC IP Library** | Manual bus logic | **ARM AMBA AXI4** (Full 4-beat Read+Write Burst `SplitToAXI4Bridge`, `AXI4BurstDMA`, `AXI4Mux4`, **`AXI4Crossbar2x2`**), **AXI4-Lite CSR + Auto C Header**, **AXI4-Stream (`AXISSkid`, `AXISWidthUp32to64`)**, **Dual-Clock `AsyncFIFO`**, **`UARTTx`**, **`SPIMaster`** |
| **Backend Trust & Sim Speed** | Unverified SV emitter; single sim | **5-Way Verified Execution**: Pure Lean `runDesign` ≡ Pure Lean `.vcd` ≡ Native C++17 Sim ≡ Verilator (CIRCT `firtool` + Direct SV) ≡ **Compiled CIRCT `arcilator` LLVM C++ (340.44 MHz sim)** + **19/19 Non-Vacuous Yosys Pure-I/O Miter LEC** |

---

## Architecture

- **`LambdaHDL/Core/`**:
  - `Type.lean`, `Expr.lean`, `Module.lean` — `HType` (`bit`, `bv w`, `vec n el`), `HExpr` GADT + verified `HExpr.opt`, Guarded Atomic Rules (`HRule`), multi-clock `ClockDomain`, `HAssert`, `HAssume`, 1R1W/2R1W/Byte-Masked/ROM `MemDecl`, hierarchical `SubModInst`, total executable semantics (`stepModule`, `runDesign`).
  - `Builder.lean`, `Bundle.lean`, `Struct.lean`, `Domain.lean` — `ModuleM`/`RuleM` DSL, compile-time-checked `TypedSubMod` & `SubInputWire.bind`, `Sig`/`MemRef`, `inDomain`/`cdcSyncReg`/`cdcSyncRule`, bidirectional `BundleSpec`, `PackedStruct`, phantom `DSig dom t`.
  - `Check.lean` — Decidable static well-formedness, type-safety, port-ABI, combinational-acyclicity, and multi-clock **`checkCDC`** checker.
  - `Schedule.lean`, `AutoSchedule.lean`, `EHR.lean` — Conflict matrix analyzer, automatic maximal rule scheduler with **full $N$-rule ORAAT permutation soundness (`autoSchedule_perm_sound`)**, and `EHR2`/`EHR3`.
  - `Pipeline.lean`, `AutoPipeline.lean`, `Estimate.lean` — Latency-matched pipelining, timing-driven `autoPipelineModule` & stallable **`autoPipelineElastic`**, and static PPA/depth estimator.
  - `DAG.lean`, `DCE.lean` — Verified structural DAG CSE (`cseExpr_sound`) and verified dead-code elimination (`dceWires_sound`).
- **`LambdaHDL/Protocols/`**:
  - `AXI4.lean` — Full 4-beat Read+Write Burst (`ARLEN=3`/`AWLEN=3`/`WLAST`) 128-bit `SplitToAXI4Bridge` (10 live 1-inductive ARM IHI 0022E `HAssert`s).
  - `AXI4Lite.lean` — Declarative 32-bit AXI4-Lite CSR slave + auto C header generator (`gpu_soc_csr.h`).
  - `AXI4Mux4.lean` — 4-to-1 128-bit AXI4 interconnect with lossless `8b → 10b` ID widening & round-robin arbitration.
  - `AXI4Burst.lean` — 4-beat 64-byte `AXI4BurstDMA` reader.
  - `AXI4Crossbar.lean` — Address-mapped 2×2 full-burst AXI4 Crossbar (`AXI4Crossbar2x2`, 12 live `HAssert`s).
  - `AXIS.lean` — ARM AMBA AXI4-Stream (`AXISSkid32`, `AXISWidthUp32to64`).
  - `AsyncFIFO.lean` — Single-clock Z3-verified `AsyncFIFO4` & true dual-clock `AsyncFIFO4DualClk` (`wr_clk`/`rd_clk` + `.sdc`/`.xdc`).
  - `Peripherals.lean` — Verified 8N1 `UARTTx` & full-duplex Mode-0 `SPIMaster`.
- **`LambdaHDL/Backend/` & `LambdaHDL/Sim/`**:
  - `FIRRTL.lean`, `Verilog.lean` (incl. `emitSDCConstraints`/`emitXDCConstraints`), `CppSim.lean`, `SMT2.lean` (BMC, Unbounded $k$-Induction, Hierarchical `HDesign` BMC/$k$-Induction, Compositional Assume-Guarantee $k$-Induction, CEC), `VCD.lean`, `SMTVCD.lean`.
- **`scripts/gen_arc_header.py` & `sim/tb_arcilator.cpp`** — Built-in native compiled CIRCT `arcilator` LLVM C++ driver.

---

## Verified End-to-End Results (v0.14)

### 1. Machine-Checked Lean 4 Proofs (`make audit`)
- **57 zero-`sorry` Lean 4 theorems** verified via `#print axioms` (`LambdaHDL/Proofs/Audit.lean`), zero custom axioms, zero compiler warnings.

### 2. Live Z3 Formal Proofs & Non-Vacuity Mutant Audit (`make bmc`)
- **31/31 Positive Z3 Proofs `unsat`** (16-cycle BMC, Unbounded $k$-Induction $\forall t \in [0,\infty)$, Hierarchical `DualSkidTop`, Compositional Assume-Guarantee `ContractWrap`, and exhaustive CEC for `HExpr.opt`, `DAG.cseModule`, `DCE.dceModule`):
  - `SkidBuffer32`, `GuardedFIFO4`, `SplitToAXI4Bridge` (**10 ARM AXI4 monitors**), `AXI4LiteCSR`, `AXI4Mux4`, `AXI4BurstDMA`, `AXISSkid32`, `AXISWidthUp32to64`, `AXI4Crossbar2x2` (**12 ARM AXI4 monitors**), `UARTTx`, `SPIMaster`, `AsyncFIFO4`, `DualSkidTop` (hierarchical), `ContractGate` (`HAssume`), `ContractWrap` (compositional), `CEC_VecMACCore_cse`, `CEC_RRArb4_opt`, `CEC_DeadWire_dce`.
- **7/7 Non-Vacuity Buggy Mutants Caught as `sat`** + **1/1 Static CDC Violation (`BuggyCDCCross`) Rejected**!

### 3. Exhaustive Non-Vacuous Backend LEC (`make lec`)
- **19/19 Designs Proved Equivalent (`Direct SV ≡ CIRCT firtool SV`)** via Yosys pure-I/O `miter -equiv` + `sat -verify -prove-asserts -seq 8` / `equiv_induct`:
  `PipelinedMAC4`, `GuardedFIFO4`, `SkidBuffer32`, `RRArbiter4`, `SplitToAXI4Bridge`, `AXI4LiteCSR`, `AXI4Mux4`, `AXI4BurstDMA`, `AXISSkid32`, `AXISWidthUp32to64`, `AXI4Crossbar2x2`, `UARTTx`, `SPIMaster`, `AsyncFIFO4`, `DualSkidTop`, `ContractGate`, `LookupROM64`, `CombMACChain_Pipe2`, `CombMACChain_ElasticPipe2`.
- **1/1 Non-Vacuity LEC Mutant Rejected** (`SkidBuffer32_mutant.sv`).

### 4. 5-Way Simulation Equivalence & Compiled CIRCT `arcilator` Speed (`make cppsim verilator arcilator`)
- **12/12 Designs 4-Way Bit-for-Bit Identical** across Pure Lean ≡ Native C++17 Sim ≡ CIRCT `firtool` Verilator ≡ Direct SV Verilator (`PipelinedMAC4`, `GuardedFIFO4`, `SyncBRAM256`, `DualCoreTop`, `SkidBuffer32`, `RRArbiter4`, `Sync2R1W256`, `ByteMaskBRAM256`, `LookupROM64`, `CombMACChain_ElasticPipe2`, `UARTTx`, `SPIMaster`).
- **6/6 Native Compiled CIRCT `arcilator` LLVM C++ Models Bit-Exact** (`PipelinedMAC4` **340.44 MHz sim**, `GuardedFIFO4`, `SkidBuffer32`, `RRArbiter4`, `UARTTx`, `SPIMaster`).

### 5. Real Yosys Xilinx 7-Series FPGA Synthesis (`make yosys`)
| Module | LUTs (LCs) | Flip-Flops | Hard Blocks / Clocks | Latches |
|---|---:|---:|---|---:|
| `SyncBRAM256` (1R1W) | 0 | 0 | **`1 × RAMB18E1`**, `1 × BUFG` | 0 |
| `Sync2R1W256` (2R1W) | 0 | 0 | **`2 × RAMB18E1`**, `1 × BUFG` | 0 |
| `ByteMaskBRAM256` (`wStrb`) | 2 | 0 | **`1 × RAMB18E1`**, `1 × BUFG` | 0 |
| `LookupROM64` (Init ROM) | 9 | 12 `FDRE` | `1 × BUFG` | 0 |
| `AsyncFIFO4DualClk` (CDC) | 73 | 182 `FDRE` | **`2 × BUFG`** (`wr_clk`, `rd_clk`) | 0 |
| `DualCoreTop` (Hierarchical) | 228 | 64 `FDRE` | **`24 × DSP48E1`** (`2 × VecMACCore`) | 0 |
| `SplitToAXI4Bridge` (4-beat R+W) | 13 | 198 FFs | 10 live ARM AXI4 monitors | 0 |
| `AXI4BurstDMA` | 6 | 61 `FDRE` | 8 `CARRY4` | 0 |
| `AXI4LiteCSR` | 155 | 145 FFs | Auto C header | 0 |
| `AXI4Mux4` (4→1 128b) | 260 | 243 `FDRE` | 8 live ARM AXI4 monitors | 0 |
| `AXI4Crossbar2x2` (2×2 Full-Burst) | 405 | 280 FFs | 12 live ARM AXI4 monitors | 0 |
| `AXISWidthUp32to64` | 79 | 111 `FDRE` | 3 live AXIS monitors | 0 |
| `UARTTx` / `SPIMaster` | 36 / 34 | 30 / 31 FFs | 6 live peripheral monitors | 0 |

---

## Quick Start

```bash
nix develop
make all          # Build Lean + proofs + static/CDC check + emit FIRRTL/SV/CppSim/VCD/SDC/XDC/SMT2 + firtool + CppSim + Verilator + 38 Z3 checks + 20 Yosys LECs + compiled arcilator + Axiom Audit
make yosys        # Run Xilinx 7-Series Yosys synthesis across all BRAM, CDC, Bus, & Peripheral IP
```
