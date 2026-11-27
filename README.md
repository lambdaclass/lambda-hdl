# `lambda-hdl` (λ-HDL)

**A clean-sheet, formally verified, deeply-embedded Hardware Description Language in Lean 4 with Guarded Atomic Rules, first-class `Vec n` & `SyncBRAM`, true module hierarchy, and a CIRCT / FIRRTL 4.0 backend.**

Built completely from scratch in **~2,025 lines of pure Lean 4** (zero external Lean dependencies, zero `MetaM` `Lean.Expr` scraping, zero `sorry`, zero `panic!`).

---

## Why `lambda-hdl`?

| Dimension | Shallow Stream HDLs (e.g. Clash / Sparkle) | **`lambda-hdl`** |
|---|---|---|
| **Core Size** | ~27k–90k LOC (stream DSL + `MetaM` scraper + partial post-hoc proofs) | **~2,025 LOC** pure Lean 4 |
| **Embedding** | Shallow `Nat → α` streams scraped heuristically from `Lean.Expr` | **Strongly-typed Deep AST (`HExpr`, `HRule`, `HModule`, `HDesign`)** — every well-typed circuit compiles cleanly |
| **Verified Optimization** | Partial / refuses memories in submodules & deep hierarchy | **Unconditional by Construction** (`eval_opt` proved for ALL expressions, bitwidths, and `Vec n`s — `[propext, Quot.sound]` only!) |
| **State & Concurrency** | Giant monolithic flat tuples | **Guarded Atomic Rules (`HRule`, Bluespec/Koika style)** + first-class **`Vec n` register arrays** + **`ReadyValid`** |
| **Memories** | Often falls back to distributed LUTRAM | Explicit **`MemKind.syncBRAM`** (infers true FPGA **`RAMB18E1`** with **0 LCs**!) vs. **`MemKind.combLUT`** |
| **Hierarchy** | Often flattens multi-core designs into one giant `.sv` | **True Hierarchical Instances** (`VecMACCore u_core0`, `u_core1`) in BOTH FIRRTL (`inst`) and SystemVerilog |
| **EDA Backend** | Custom Verilog printer only | **FIRRTL 4.0 → CIRCT `firtool 1.163.0`** + standalone hierarchical SystemVerilog emitter |
| **Pipelining** | Manual register rewriting | **Verified Pipeline Combinator** (`pipe2_refines_spec`, `pipe4_refines_spec` — zero axioms!) |

---

## Architecture (`~2,025 LOC`)

- **`LambdaHDL/Core/Type.lean`** — Hardware type universe (`bit`, `bv w`, `vec n el`, `MemKind.syncBRAM | .combLUT`, `ReadyValidSpec`).
- **`LambdaHDL/Core/Expr.lean`** — Strongly-typed GADT `HExpr t`, exact denotational semantics `HExpr.eval`, first-class `Vec n` indexing (`vecLit`, `vecGet`, `vecIdx`), ergonomic operators, and peephole optimizer `HExpr.opt`.
- **`LambdaHDL/Core/Module.lean`** — Guarded atomic rules (`HRule`), `Vec n` register arrays, explicit `SyncBRAM`/`CombLUT`, true hierarchical `SubModInst`, and total executable semantics (`stepModule`, `runDesign`).
- **`LambdaHDL/Core/Pipeline.lean`** — Verified multi-stage pipeline combinator (`buildPipe4Module`, `pipe2_refines_spec`, `pipe4_refines_spec`).
- **`LambdaHDL/Proofs/Soundness.lean`** — Zero-`sorry` unconditional proofs (`eval_opt`, `stepRule_false`, `setBV_commute`, `setBit_commute`, `setVec_commute`).
- **`LambdaHDL/Backend/FIRRTL.lean`** — Industrial FIRRTL 4.0.0 emitter for **CIRCT `firtool`**.
- **`LambdaHDL/Backend/Verilog.lean`** — Standalone hierarchical SystemVerilog emitter.
- **`LambdaHDL/Examples/Showcase.lean`** — 4 end-to-end designs (`PipelinedMAC4`, `GuardedFIFO4`, `SyncBRAM256`, hierarchical `DualCoreTop` with 2 × `VecMACCore`).

---

## Verified End-to-End Results

### 1. CIRCT `firtool 1.163.0` + Verilator 5.054 Bit-for-Bit Verification
Every showcase design passes **BOTH** CIRCT `firtool`-compiled SystemVerilog (`gen/*_firtool.sv`) AND direct standalone SystemVerilog (`gen/*.sv`) bit-for-bit against Lean's exact `LambdaHDL.runDesign` semantics:

| Design | Features Exercised | `firtool` SV | Direct SV |
|---|---|---:|---:|
| `PipelinedMAC4` | Verified 4-stage pipeline (`pipelinedMAC4_refines_spec`) | PASS | PASS |
| `GuardedFIFO4` | Bluespec-style Guarded Atomic Rules + `Vec 4 (bv 32)` ring buffer | PASS | PASS |
| `SyncBRAM256` | Explicit `MemKind.syncBRAM` (256 × 32-bit) | PASS | PASS |
| `DualCoreTop` | True hierarchical `2 × VecMACCore` (`u_core0`, `u_core1`) + `Vec 4 (bv 32)` | PASS | PASS |

### 2. Yosys Xilinx 7-Series Synthesis (`synth_xilinx -family xc7`)
- **`SyncBRAM256`**: Infers **`1 × RAMB18E1` true Block RAM** with **0 LCs** (direct SV) / **38 LCs** (`firtool` SV `-flatten`).
- **`DualCoreTop`**: Preserves **true hierarchy** (`2 × VecMACCore` instances), **`24 × DSP48E1`** (12 per core), **228 LCs** at top!

---

## Quick Start

```bash
nix develop
make all          # Build Lean + proofs + emit FIRRTL/SV + run CIRCT firtool + Verilator (both flows) + Axiom Audit
make yosys        # Run Xilinx 7-series Yosys BRAM & hierarchical DSP synthesis check
```
