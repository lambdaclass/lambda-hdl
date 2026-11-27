# `lambda-hdl` (λ-HDL) v0.2

**A clean-sheet, formally verified, deeply-embedded Hardware Description Language in Lean 4 with a Type-Safe `ModuleM` Builder, Guarded Atomic Rules, first-class `Vec n` & stallable `SyncBRAM`, Static Well-Formedness Checking, Verified StdLib, Pure Lean VCD Waveforms, Native C++17 Simulator, Direct SystemVerilog, and CIRCT / FIRRTL 4.0 Backends.**

Built completely from scratch in pure Lean 4 (**zero Sparkle code, zero external Lean dependencies, zero `MetaM` `Lean.Expr` scraping, zero `sorry`, zero `panic!`**).

---

## Why `lambda-hdl` Supersedes Shallow Stream HDLs (e.g. Sparkle / Clash)

| Capability | Shallow Stream HDLs (Sparkle) | **`lambda-hdl` v0.2** |
|---|---|---|
| **Embedding** | Shallow `Nat → α` scraped via fragile `MetaM` macros | **Strongly-typed Deep GADT (`HExpr`, `HRule`, `HModule`, `HDesign`)** — every well-typed circuit compiles cleanly |
| **Module Authoring** | `circuit do` / `declare_signal_state` (breaks on tuples/MACs) | **Type-Safe `ModuleM` Builder Monad** (`input`, `wire`, `reg`, `regVec`, `memBRAM`, `whenRule`, `submod`, `rvInput`/`rvOutput`, `assertProp`) |
| **Static Linter** | Cryptic `MetaM` elaboration failures | **Decidable `checkDesign` Linter** (undefined refs, type mismatches, output collisions, combinational wire cycle detection, submodule port ABI checking) |
| **Verified Optimizer** | Partial / unverified in `MetaM` | **Unconditional Algebraic + Constant Optimizer (`HExpr.opt`)** (`+0`, `-0`, `*0`, `*1`, `&0`, `\|0`, `^0`, dead-mux, static vec projection) proved sound by **`eval_opt`** & **`stepRule_opt`**! |
| **Memories** | Distributed LUTRAM (`memoryComboRead`) only | Explicit **`MemKind.syncBRAM`** (with stallable **`rEn`** → infers true Xilinx **`RAMB18E1`** with **0 LCs**!) vs. **`MemKind.combLUT`** |
| **State & Concurrency** | Giant flat state tuples | **Guarded Atomic Rules (`HRule`, Bluespec/Koika style)** + first-class **`Vec n`** register arrays + **`ReadyValid`** streams + **`ClockDomain`** tags |
| **Hierarchy** | Flattens multi-core designs into one giant `.sv` | **True Hierarchical `SubModInst`** (`VecMACCore u_core0`, `u_core1`) preserved through BOTH **FIRRTL/CIRCT `firtool`** and Direct SystemVerilog |
| **Standard Library** | Basic primitives | **Verified `StdLib`**: zero-bubble `skidBuffer`, parameterized `guardedFIFO`, `rrArbiter4` (proved work-conserving), `cdcSync2FF` + Gray code (proved bijection + 1-bit adjacency!) |
| **Simulation & Debug** | C++ JIT + VCD | **4-Way Verified Backends**: Pure Lean `runDesign` + **Pure Lean VCD Dumper** + **Native C++17 Simulator (`Sim_<Top>.hpp`)** + **CIRCT `firtool 1.163.0`** + **Direct SV**! |
| **Hardware Assertions** | Manual | First-class **`HAssert`** emitted in Lean, C++17 Simulator, FIRRTL `assert`, and SystemVerilog (guarded by `SYNTHESIS` for Yosys)! |

---

## Architecture

- **`LambdaHDL/Core/Type.lean`** — Hardware type universe (`bit`, `bv w`, `vec n el`, `MemKind`, `ClockDomain`, `ReadyValidSpec`).
- **`LambdaHDL/Core/Expr.lean`** — Strongly-typed GADT `HExpr t`, exact denotational semantics `HExpr.eval`, first-class `Vec n`, ergonomic operators, and verified algebraic optimizer `HExpr.opt`.
- **`LambdaHDL/Core/Module.lean`** — Guarded atomic rules (`HRule`), `Vec n` registers, stallable `SyncBRAM`/`CombLUT`, formal `HAssert`, true hierarchical `SubModInst`, and total executable semantics (`stepModule`, `runDesign`, `traceDesign`).
- **`LambdaHDL/Core/Builder.lean`** — Type-safe `ModuleM` & `RuleM` monadic hardware DSL (`<==`, `whenRule`, `rvInput`, `rvOutput`, `submod`, `memBRAM`, `assertProp`).
- **`LambdaHDL/Core/Check.lean`** — Decidable static well-formedness, type-safety, port-ABI, and combinational-acyclicity checker (`checkModule`, `checkDesign`).
- **`LambdaHDL/Core/Pipeline.lean`** — Verified multi-stage pipeline combinator (`buildPipe4Module`, `pipe2_refines_spec`, `pipe4_refines_spec`).
- **`LambdaHDL/StdLib.lean`** — Verified `skidBuffer`, `guardedFIFO`, `rrArbiter4`, `cdcSync2FF`, and Gray-code codec with machine-checked theorems.
- **`LambdaHDL/Sim/VCD.lean`** — Zero-dependency pure Lean IEEE 1364 `.vcd` waveform dumper.
- **`LambdaHDL/Proofs/Soundness.lean`** — Zero-`sorry` unconditional proofs (`eval_opt`, `regUpdate_apply_opt`, `stepRule_opt`, `stepRule_false`, `setBV/Bit/Vec_commute`, `pipe2/4_refines_spec`).
- **`LambdaHDL/Backend/FIRRTL.lean`** — Industrial FIRRTL 4.0.0 emitter for **CIRCT `firtool`**.
- **`LambdaHDL/Backend/Verilog.lean`** — Standalone hierarchical SystemVerilog emitter.
- **`LambdaHDL/Backend/CppSim.lean`** — Standalone Native C++17 cycle-accurate simulator emitter.

---

## Verified End-to-End Results (v0.2)

### 1. 4-Way Bit-for-Bit Verification (Lean Oracle ≡ Native C++17 Sim ≡ CIRCT `firtool` Verilator ≡ Direct SV Verilator)
| Design | Features Exercised | Static Check | Native C++17 Sim | `firtool` Verilator | Direct SV Verilator |
|---|---|---:|---:|---:|---:|
| `PipelinedMAC4` | Verified 4-stage pipeline (`pipelinedMAC4_refines_spec`) | PASS | PASS | PASS | PASS |
| `GuardedFIFO4` | Bluespec Guarded Rules + `Vec 4 (bv 32)` + Lean VCD | PASS | PASS | PASS | PASS |
| `SyncBRAM256` | Explicit `MemKind.syncBRAM` (256 × 32-bit) | PASS | PASS | PASS | PASS |
| `DualCoreTop` | True hierarchical `2 × VecMACCore` (`u_core0`, `u_core1`) | PASS | PASS | PASS | PASS |
| `SkidBuffer32` | `ModuleM` + `ReadyValid` + zero-bubble skid + `HAssert` | PASS | PASS | PASS | PASS |
| `RRArbiter4` | `ModuleM` + proved work-conserving 4-way RR arbiter | PASS | PASS | PASS | PASS |

### 2. Yosys Xilinx 7-Series Synthesis (`synth_xilinx -family xc7`)
- **`SyncBRAM256`**: Infers **`1 × RAMB18E1` true Block RAM** with **0 LCs**.
- **`DualCoreTop_firtool.sv`**: Preserves **true hierarchy** (`2 × VecMACCore` instances), **`24 × DSP48E1`** (12 per core), **228 LCs** at top.
- **`SkidBuffer32_firtool.sv`**: Synthesizes cleanly with `-DSYNTHESIS` (zero latches!).

---

## Quick Start

```bash
nix develop
make all          # Build Lean + proofs + static check + emit FIRRTL/SV/CppSim/VCD + firtool + CppSim + Verilator (both flows) + Axiom Audit
make yosys        # Run Xilinx 7-series Yosys BRAM, hierarchical DSP & SkidBuffer synthesis check
```
