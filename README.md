# `lambda-hdl` (λ-HDL) v0.11

**A clean-sheet, formally verified, deeply-embedded Hardware Description Language in Lean 4 with a Type-Safe `ModuleM` Builder, Bidirectional `Bundle`s, Bluespec/Koika Automatic Maximal Rule Scheduler (`autoSchedule_pair_commutes` ORAAT soundness!) & EHRs (`EHR2`/`EHR3`), Timing-Driven `AutoPipeline` with Proved Multi-Stage Sequential Retiming (`autoPipe_retiming_sound`), Phantom Clock Domains (`DSig`) & Gray-Code `AsyncFIFO`, Proved-Sound DAG CSE (`cseExpr_sound`), Static PPA Estimator, Live Z3 BMC + Unbounded $k$-Induction + CEC + Non-Vacuity Mutant Audits + Counterexample `.vcd` Dumper, Non-Vacuous Yosys Pure-I/O Miter Backend LEC (`Direct SV ≡ CIRCT firtool SV`), CIRCT `arcilator` LLVM Flow, and Formally Verified 4-Beat Burst ARM AXI4 / `AXI4BurstDMA` / AXI4-Lite / 4→1 AXI4 Interconnect IP (44 zero-`sorry` Lean theorems, 15/15 Z3 proofs `unsat`, 10/10 pure-I/O miter LECs).**

Built completely from scratch in pure Lean 4 (**zero Sparkle code, zero external Lean dependencies, zero `MetaM` `Lean.Expr` scraping, zero `sorry`, zero `panic!`**).

---

## Why `lambda-hdl` Supersedes Shallow Stream HDLs (e.g. Sparkle / Clash)

See [docs/COMPARISON_AND_ROADMAP.md](docs/COMPARISON_AND_ROADMAP.md) for a deep engineering comparison.

| Capability | Shallow Stream HDLs (Sparkle) | **`lambda-hdl` v0.6** |
|---|---|---|
| **Embedding** | Shallow `Nat → α` scraped via fragile `MetaM` macros | **Strongly-typed Deep GADT (`HExpr`, `HRule`, `HModule`, `HDesign`)** — every well-typed circuit compiles cleanly |
| **Module Authoring** | `circuit do` / `declare_signal_state` | **Type-Safe `ModuleM` Builder Monad** (`input`, `wire`, `reg`, `regVec`, `memBRAM`, `whenRule`, `submod`, `rvInput`/`rvOutput`, `assertProp`) |
| **Concurrency & Scheduling** | Giant flat state tuples | **Guarded Atomic Rules (`HRule`)** + **Rule Conflict Matrix Analyzer** (`CF`/`SB`/`SA`/`C`, `conflictFree_writes_disjoint`) + **Bluespec/Koika `EHR2`/`EHR3`** (`ehr2_oraat_sound`, `ehr3_oraat_sound`) |
| **Pipelining** | Manual register wiring | **Auto-Balanced Latency Matching** (`delayMatch`, `pipeCut`, `pipeValidCut`, `delaySpec_eq`, `pipe2/4_refines_spec`) |
| **Clock Domains** | `Signal dom α` | **Phantom Clock-Domain Type Safety (`DSig dom t`)** + explicit `cdcCross2FF` boundary + Gray-code proofs (`gray8_roundtrip`, `gray8_step_one_bit`) |
| **Static Linter & PPA** | Cryptic `MetaM` failures; synthesis-only PPA | **Decidable `checkDesign` Linter** + **In-Lean Static PPA & Critical-Path Estimator** (`estimateModule`, `reportPPA`) |
| **Verified Optimization** | Partial / unverified | **Unconditional `HExpr.opt`** (`eval_opt`, `stepRule_opt`) + **Collision-Free Verified Structural DAG CSE** (`structEq_sound`, `evalWires_append`) |
| **Formal Model Checking** | Manual theorem proving only | **Live Z3 SMT-LIB2 16-Cycle BMC + Unbounded $k$-Induction** (`make bmc` proves `HAssert`s **UNSAT** for all $t \in [0, \infty)$!) |
| **Memories & Hierarchy** | Comb LUTRAM; flattened `.sv` | Explicit stallable **`MemKind.syncBRAM`** (infers Xilinx **`RAMB18E1`**, 0 LCs) + **True Hierarchical `SubModInst`** preserved through **CIRCT `firtool 1.163.0`** |
| **Protocol IP** | Manual bus logic | **Formally Verified ARM AMBA AXI4 (IHI 0022E) Library & 128-bit `SplitToAXI4Bridge`** (7 stability `HAssert`s proved **UNSAT** by Z3 $k$-induction; **6 LCs** in Yosys!) |
| **Simulation** | C++ JIT + VCD | **4-Way Verified Backends**: Pure Lean `runDesign` + **Pure Lean VCD** + **Native C++17 Sim** + **CIRCT `firtool` Verilator** + **Direct SV Verilator** |

---

## Architecture

- **`LambdaHDL/Core/Type.lean`** — Hardware type universe (`bit`, `bv w`, `vec n el`, `MemKind`, `ClockDomain`, `ReadyValidSpec`).
- **`LambdaHDL/Core/Expr.lean`** — Strongly-typed GADT `HExpr t`, exact `HExpr.eval`, and verified algebraic optimizer `HExpr.opt`.
- **`LambdaHDL/Core/Module.lean`** — Guarded atomic rules (`HRule`), `Vec n` registers, stallable `SyncBRAM`/`CombLUT`, formal `HAssert`, true hierarchical `SubModInst`, and total executable semantics (`stepModule`, `runDesign`, `traceDesign`).
- **`LambdaHDL/Core/Builder.lean`** — Type-safe `ModuleM` & `RuleM` monadic hardware DSL (`<==`, `whenRule`, `rvInput`, `rvOutput`, `submod`, `memBRAM`, `assertProp`).
- **`LambdaHDL/Core/EHR.lean`** — Bluespec / MIT Koika Ephemeral History Registers (`EHR2`/`EHR3`) with machine-checked ORAAT serializability theorems (`ehr2_oraat_sound`, `ehr3_oraat_sound`).
- **`LambdaHDL/Core/Pipeline.lean`** — Verified multi-stage pipeline combinators & auto-balanced latency matching (`delayMatch`, `pipeCut`, `pipeValidCut`, `delaySpec_eq`, `pipe2/4_refines_spec`).
- **`LambdaHDL/Core/Domain.lean`** — Phantom clock-domain type safety (`DSig dom t`) + explicit `cdcCross2FF`.
- **`LambdaHDL/Core/Schedule.lean`** — Bluespec/Koika Rule Conflict Matrix Analyzer (`CF`/`SB`/`SA`/`C`, `conflictFree_writes_disjoint`).
- **`LambdaHDL/Core/DAG.lean`** — Total, collision-free structural DAG CSE (`structEq_sound`, `cseModule`).
- **`LambdaHDL/Core/Estimate.lean`** — Instant in-Lean FF/BRAM/logic-depth PPA & critical-path cone estimator.
- **`LambdaHDL/Core/Struct.lean`** — First-class `PackedStruct` bitfields (`getField_eval_eq_spec`).
- **`LambdaHDL/Core/Check.lean`** — Decidable static well-formedness, type-safety, port-ABI, and combinational-acyclicity checker.
- **`LambdaHDL/StdLib.lean`** — Verified `skidBuffer`, `guardedFIFO`, `rrArbiter4` (proved work-conserving), `cdcSync2FF`, and Gray-code codec.
- **`LambdaHDL/Protocols/AXI4.lean`** — Formally verified ARM AMBA AXI4 (IHI 0022E) 128-bit `SplitToAXI4Bridge` + 7 live stability monitors + `expandWordMaskToStrb16_eq_spec`.
- **`LambdaHDL/Sim/VCD.lean`** — Zero-dependency pure Lean IEEE 1364 `.vcd` waveform dumper.
- **`LambdaHDL/Backend/{FIRRTL,Verilog,CppSim,SMT2}.lean`** — FIRRTL 4.0 (CIRCT `firtool`), Direct SV, Native C++17 Simulator, and Z3 SMT-LIB2 BMC + Unbounded $k$-Induction emitters.

---

## Verified End-to-End Results (v0.6)

### 1. Live Z3 Formal Proofs (`make bmc`)
| Design | Formal Properties (`HAssert`) | 16-Cycle BMC (`z3`) | Unbounded $k$-Induction ($\forall t \ge 0$) |
|---|---|---:|---:|
| `SkidBuffer32` | `no_skid_when_out_empty` | **`unsat`** | **`unsat`** |
| `GuardedFIFO4` | `fifo_count_bounded` (`count <= 4`) | **`unsat`** | **`unsat`** |
| `SplitToAXI4Bridge` | **7 ARM IHI 0022E stability monitors** (`AR`/`AW`/`W` valid/addr/id/strb) | **`unsat`** | **`unsat`** |

### 2. 4-Way Bit-for-Bit Verification & Yosys Xilinx 7-Series (`synth_xilinx -family xc7`)
- **6/6 designs** (`PipelinedMAC4`, `GuardedFIFO4`, `SyncBRAM256`, `DualCoreTop`, `SkidBuffer32`, `RRArbiter4`) match identically across Lean `runDesign` ≡ Native C++17 Sim ≡ CIRCT `firtool` Verilator ≡ Direct SV Verilator.
- **24 zero-`sorry` Lean 4 theorems** verified by `#print axioms` (`Audit.lean`), zero custom axioms.
- **Yosys Xilinx 7-Series**:
  - `SyncBRAM256`: **`1 × RAMB18E1`**, **0 LCs**
  - `DualCoreTop_firtool.sv`: preserved **`2 × VecMACCore` hierarchy**, **`24 × DSP48E1`**
  - `SkidBuffer32`: **35 LCs**, **66 `FDRE`**, 0 latches
  - `SplitToAXI4Bridge`: **6 LCs**, **183 `FDRE`**, 0 latches

---

## Quick Start

```bash
nix develop
make all          # Build Lean + proofs + static check + emit FIRRTL/SV/CppSim/VCD/SMT2 + firtool + CppSim + Verilator + Z3 BMC/k-Induction + Axiom Audit
make yosys        # Run Xilinx 7-series Yosys BRAM, hierarchical DSP, SkidBuffer & AXI4 Bridge synthesis
```
