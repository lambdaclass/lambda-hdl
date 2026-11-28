# `lambda-hdl` (λ-HDL) v0.15

**A clean-sheet, formally verified, deeply-embedded Hardware Description Language in Lean 4 — combining Bluespec/Koika Guarded Atomic Rules with a proved full-$N$-rule ORAAT Maximal Scheduler, Fail-Closed SMT2 Verification (`QF_ABV` BRAM Arrays, Prefix-Scoped BMC, Unbounded $k$-Induction, `HCover`, Z3 Spacer IC3/PDR, Non-Circular Assume-Guarantee, & Lean↔SMT2 Diff Oracles), Stuttering Trace Refinement (`Refinement.run_refines`), Whole-Module Soundness Proofs (`stepModule_opt_eq`, `stepModule_dce_eq`, `stepModule_autoSchedule_perm_eq`), True Multi-Clock CDC + `stepModuleDomain` + `.sdc`/`.xdc`, Elastic Backpressured `AutoPipeline`, Arbitrary-Width (`>64b`) C++17 & Compiled CIRCT `arcilator` Simulation (336+ MHz), Exhaustive Non-Vacuous Yosys Backend LEC (incl. Read-Under-Write BRAM & Cold-Reset Uninitialized-BRAM Proofs), Real Lattice ECP5 Post-Route P&R (`nextpnr-ecp5`), and Formally Verified SoC IP (Direct-Mapped Write-Through Cache, AXI4 Full-Burst Bridge/Mux4/DMA/2×2 Crossbar, AXI4-Lite CSR, AXI4-Stream, Dual-Clock AsyncFIFO, UART, SPI, BlackBox).**

Built completely from scratch in pure Lean 4 (**zero Sparkle code, zero external Lean dependencies, zero `MetaM` `Lean.Expr` scraping, zero `sorry`, zero `bv_decide`/compiler axioms, zero `panic!`**).

---

## Why `lambda-hdl` v0.15 Supersedes Shallow Stream HDLs (e.g. Sparkle / Clash)

See [docs/COMPARISON_AND_ROADMAP.md](docs/COMPARISON_AND_ROADMAP.md) for a deep engineering comparison.

| Capability | Shallow Stream HDLs (Sparkle) | **`lambda-hdl` v0.15** |
|---|---|---|
| **Embedding & Typing** | Shallow `Nat → α` scraped via fragile `MetaM` macros | **Strongly-typed Deep GADT (`HExpr`, `HRule`, `HModule`, `HDesign`)** + compile-time-verified **`TypedSubMod` / `SubInputWire.bind` / `Sig`** + **Typed `FSM` DSL** + **`BlackBoxInst` (`extmodule`)** |
| **Concurrency & Scheduling** | Giant flat state tuples | **Guarded Atomic Rules (`HRule`)** + **Automatic Maximal Scheduler** proved **whole-module order-independent over ALL $N!$ permutations (`stepModule_autoSchedule_perm_eq`)** + **`EHR2`/`EHR3`** |
| **Pipelining** | Manual register wiring | **Timing-Driven `AutoPipeline`** (free-running & **Elastic Backpressured `autoPipelineElastic`**) with sequential retiming proofs across arbitrary stall schedules |
| **Multi-Clock & CDC** | Single-clock / phantom types only | **True Multi-Clock `HModule`** (`wr_clk`/`rd_clk` → **`2 × BUFG`**) + **Per-Domain `stepModuleDomain` / `tick_<dom>()`** + **Static `checkCDC`** + `ASYNC_REG` + **Stage-1-Scoped `.sdc`/`.xdc`** |
| **Verified Compiler Passes** | Partial / unverified | **Whole-Module `stepModule_opt_eq` / `runModule_opt_eq`**, **Structural DAG CSE** (`cseExpr_sound`), and **Whole-Module DCE (`stepModule_dce_eq`)** — **67 theorems, PURE Lean kernel axioms ONLY!** |
| **Formal Model Checking & Refinement** | Manual theorem proving only | **Fail-Closed Z3 SMT2 (`rc=0`)**: **`QF_ABV` BRAM Arrays**, **Prefix-Scoped BMC**, **Unbounded $k$-Induction**, **Z3 Spacer IC3/PDR**, **`HCover` Reachability**, **Non-Circular Compositional Assume-Guarantee**, **Lean↔SMT2 Diff Oracles**, and **`Refinement.run_refines`** |
| **Memories & Hierarchy** | Single-port LUTRAM; flattened `.sv` | Explicit **read-first `syncBRAM`** across ALL 5 backends (1R1W, **2R1W `2 × RAMB18E1`**, **Byte-Masked `1 × RAMB18E1`**, **Init ROM**) + **True Hierarchical `SubModInst`** preserved through **CIRCT `firtool 1.163.0`** |
| **Verified SoC IP Library** | Manual bus logic | **Refinement-Verified `DirectMappedCache16`** (write-through + resettable valid bits), **ARM AXI4** (`SplitToAXI4Bridge` w/ 12 monitors, `AXI4BurstDMA`, `AXI4Mux4`, `AXI4Crossbar2x2`), **AXI4-Lite CSR**, **AXI4-Stream**, **Dual-Clock `AsyncFIFO`**, **`UARTTx`**, **`SPIMaster`** |
| **Backend Trust, Sim & P&R** | Unverified SV emitter; single sim | **5-Way Verified Execution** (incl. **`WideBV<W>` >64b** & **336.25 MHz compiled `arcilator`**) + **21/21 Yosys LEC + 2/2 Cold-Reset Uninitialized-BRAM Proofs** + **Real Lattice ECP5 Post-Route Fmax (`nextpnr-ecp5`)** |

---

## Architecture

- **`LambdaHDL/Core/`**:
  - `Type.lean`, `Expr.lean`, `Module.lean` — `HType` (`bit`, `bv w`, `vec n el`), `HExpr` GADT + verified `HExpr.opt`, Guarded Atomic Rules (`HRule`), multi-clock `ClockDomain` + `stepModuleDomain`, `HAssert`, `HAssume`, `HCover`, `BlackBoxInst`, 1R1W/2R1W/Byte-Masked/ROM `MemDecl`, hierarchical `SubModInst`, total executable semantics (`stepModule`, `runDesign`).
  - `Builder.lean`, `Bundle.lean`, `FSM.lean`, `Struct.lean`, `Domain.lean`, `Refinement.lean` — `ModuleM`/`RuleM` DSL, compile-time-checked `TypedSubMod`, typed `FSM` DSL, `submodAutoConnectBundle`, `PackedStruct`, `DSig dom t` (`cdcCross2FF`), and `Refinement.run_refines` + `cacheMemories_eq`.
  - `Check.lean` — Decidable static well-formedness, topological wire-order, `combLUT` acyclicity, recursive-submodule, byte-strobe, and multi-clock `checkCDC` checker.
  - `Schedule.lean`, `AutoSchedule.lean`, `EHR.lean`, `Pipeline.lean`, `AutoPipeline.lean`, `Estimate.lean`, `DAG.lean`, `DCE.lean`.
- **`LambdaHDL/Protocols/` & `LambdaHDL/Examples/`**:
  - `Cache.lean` & `CacheRefinement.lean` — 16-line 32-bit write-through `DirectMappedCache16` with resettable `valid_bits_r`, architectural-memory refinement (`DirectMappedCache16_refine_base/kind`), eviction regression, and cold-reset Yosys proof.
  - `AXI4.lean`, `AXI4Lite.lean`, `AXI4Mux4.lean`, `AXI4Burst.lean`, `AXI4Crossbar.lean`, `AXIS.lean`, `AsyncFIFO.lean`, `Peripherals.lean`.
- **`LambdaHDL/Backend/` & `LambdaHDL/Sim/`**:
  - `FIRRTL.lean` (read-first `.syncBRAM`, `extmodule`, active-low reset), `Verilog.lean` (`emitSDCConstraints`/`emitXDCConstraints`, `#(.PARAM(VAL))`, active-low reset), `CppSim.lean` (`WideBV<W>`, >64b BRAMs, `tick_<dom>()`), `SMT2.lean` (BRAM `Array`, prefix-scoped BMC, $k$-Ind, `HCover`, Z3 Spacer CHC, `emitTraceEquivCheck`, non-circular compositional & hierarchical checks, CEC), `VCD.lean`, `SMTVCD.lean`.
- **`scripts/gen_arc_header.py` & `sim/tb_arcilator.cpp`** — Native compiled CIRCT `arcilator` LLVM C++ driver (incl. `>64b` multi-word port accessors).

---

## Verified End-to-End Results (v0.15)

### 1. Machine-Checked Lean 4 Proofs (`make audit`)
- **67 zero-`sorry` Lean 4 theorems** verified by the strict `make audit` allowlist gate with **PURE Lean kernel axioms ONLY** (`propext`, `Classical.choice`, `Quot.sound` — zero `sorryAx`, zero `_native.bv_decide`, zero `ofReduceBool`, zero compiler warnings).

### 2. Live Fail-Closed Z3 Formal Proofs & Adversarial Audit (`make bmc`)
- **59 Fail-Closed Z3 Runs (all checked for exact output + `rc=0`)**:
  - **39/39 Positive Proofs `unsat`**: BMC + Unbounded $k$-Induction across `SkidBuffer32`, `GuardedFIFO4`, `SplitToAXI4Bridge` (**12 ARM AXI4 monitors**), `AXI4LiteCSR`, `AXI4Mux4`, `AXI4BurstDMA`, `AXISSkid32`, `AXISWidthUp32to64`, `AXI4Crossbar2x2`, `UARTTx`, `SPIMaster`, `DirectMappedCache16` (BMC + architectural-memory refinement base/inductive step!), `AsyncFIFO4`, `DualSkidTop` (hierarchical), `ContractGate`, `ContractWrap` (compositional base/inductive step), 3× CEC (`CSE`, `opt`, `DCE`), and 4× Lean↔SMT2 Differential Trace Oracles (`GuardedFIFO4`, `DirectMappedCache16`, `ByteMaskBRAM256`, `BVVecEdge`).
  - **2/2 `HCover` Reachability Witnesses `sat`** (`cover_cache_hit`, `cover_cache_miss_refill`).
  - **4/4 Z3 Spacer (IC3/PDR) Unbounded Invariants `sat`** (`SkidBuffer32`, `GuardedFIFO4`, `UARTTx`, `Stateless`) + **1/1 Spacer Mutant `unsat`**.
  - **13/13 Bug-Injection & Adversarial Soundness Mutants Caught as `sat`** (incl. writable-init-RAM $k$-induction, BMC prefix assumption erasure, hierarchical child-assume circularity, compositional contract break at reset/next, and cache store-without-write!).

### 3. Exhaustive Non-Vacuous Backend LEC & Cold-Reset Proofs (`make lec`)
- **21/21 Designs Proved Equivalent (`Direct SV ≡ CIRCT firtool SV`)**: 18× 8-cycle pure-I/O miter SAT + 2× AutoPipeline `equiv_induct` + **`SyncBRAM256` read-under-write collision SAT miter**!
- **2/2 Cold-Reset Uninitialized-BRAM Proofs PASS**: proves neither `DirectMappedCache16.sv` nor `DirectMappedCache16_firtool.sv` can report a bogus hit on the first read after reset even with completely unconstrained initial BRAM contents!
- **1/1 Non-Vacuity LEC Mutant Rejected** (`SkidBuffer32_mutant.sv`).

### 4. 5-Way Simulation Equivalence & Compiled CIRCT `arcilator` Speed (`make cppsim verilator arcilator`)
- **16/16 Native C++17 `CppSim` Simulators PASS** (incl. 128-bit `WideBV<128>` `SplitToAXI4Bridge`, `WideProbe` `sext(65→70)` + wide shift saturation + 128-bit BRAM, and 3:2 async dual-clock `AsyncFIFO4DualClk` popping exact `[0xAA000001, 0xAA000002, 0xAA000003]`).
- **13/13 Designs Bit-Exact in Verilator (BOTH CIRCT `firtool` SV & Direct SV)** (incl. 22/22 `DirectMappedCache16` eviction/write-through/refill regression).
- **8/8 Native Compiled CIRCT `arcilator` LLVM C++ Models Bit-Exact** (`PipelinedMAC4` **336.25 MHz sim**, `GuardedFIFO4`, `SkidBuffer32`, `RRArbiter4`, `UARTTx`, `SPIMaster`, `DirectMappedCache16` 22/22, 128-bit `SplitToAXI4Bridge` 4/4).

### 5. Real FPGA Synthesis (Xilinx XC7 `make yosys`) & Post-Route P&R (Lattice ECP5-85F `make pnr`)
| Module | XC7 LUTs (LCs) | XC7 FFs / Hard Blocks | ECP5-85F Post-Route Fmax (`nextpnr-ecp5`) | Latches |
|---|---:|---|---:|---:|
| `SyncBRAM256` (1R1W) | 0 | **`1 × RAMB18E1`**, `1 × BUFG` | — | 0 |
| `Sync2R1W256` (2R1W) | 0 | **`2 × RAMB18E1`**, `1 × BUFG` | — | 0 |
| `ByteMaskBRAM256` (`wStrb`) | 2 | **`1 × RAMB18E1`**, `1 × BUFG` | — | 0 |
| `LookupROM64` (Init ROM) | 9 | 12 `FDRE`, `1 × BUFG` | — | 0 |
| `AsyncFIFO4DualClk` (CDC) | 105 | **`2 × BUFG`** (`wr_clk`, `rd_clk`) | — | 0 |
| `DualCoreTop` (Hierarchical) | 228 | 64 `FDRE`, **`24 × DSP48E1`** | — | 0 |
| `DirectMappedCache16` (Write-Through) | 111 | 150 `FDRE`, 8 `RAM32M` | **170.42 MHz** (150 FFs, 219 LUTs) | 0 |
| `SkidBuffer32` | 35 | 66 `FDRE` | **362.19 MHz** (66 FFs, 70 LUTs) | 0 |
| `UARTTx` | 36 | 30 `FDRE` | **167.67 MHz** (30 FFs, 68 LUTs) | 0 |
| `SPIMaster` | 34 | 31 `FDRE` | **163.27 MHz** (31 FFs, 67 LUTs) | 0 |
| `SplitToAXI4Bridge` (12 monitors) | 18 | `1 × BUFG`, 128b burst R+W | — | 0 |
| `AXI4BurstDMA` / `AXI4LiteCSR` | 6 / 155 | 61 / 145 FFs | — | 0 |
| `AXI4Mux4` / `AXI4Crossbar2x2` | 260 / 405 | 243 / 280 FFs | — | 0 |

---

## Quick Start

```bash
nix develop
make all          # Build Lean + 67 pure-kernel proofs + static/CDC check + FIRRTL/SV/CppSim/VCD/SDC/XDC/SMT2 + firtool + 16 CppSim + 13x2 Verilator + 59 fail-closed Z3 checks + 21 Yosys LEC + 2 cold-reset proofs + 8 arcilator + strict Axiom Audit
make yosys pnr    # Xilinx 7-Series synthesis + real Lattice ECP5-85F nextpnr-ecp5 post-route place & route
```
