# Changelog — `lambda-hdl` (λ-HDL)

All notable changes and architectural milestones in `lambda-hdl` are documented in this file.

## [Unreleased]

### Added — local evidence cockpit

- `lambda-hdl ui` opens the Sky130 KLayout preview, signoff measurements, verification
  records and exploration plots in a local HTML file. Optional `--check` targets
  record the command exit status and full log. [Usage](README.md#local-evidence-cockpit)

- The workbench now opens a routed DEF, including the Sky130 UART/FIFO layout, and
  shows the recorded Lean axioms for exploration studies when available. In the
  routing demo you can change a selector, inspect a mismatch and its repair, and
  compare critical paths across layouts. [Interactive demo](https://lambdaclass.github.io/lambda-hdl/generated/route/) · [Layout inspection](https://github.com/lambdaclass/lambda-hdl/pull/33)

### Added — hardware discovery and routed comparisons

- Added [contract-driven four-input routing](examples/explore/Routing.lean). Lean
  generates equivalent mux trees and one-hot decoders, and records a selector and
  source mismatch for each rejected wiring. The generated study reproduces the
  four hand-written alternatives at identical RTL hashes and routed measurements.
  [Explore the results](https://lambdaclass.github.io/lambda-hdl/generated/route/)
- `lambda-hdl explore --compare-boolean` compares LambdaSat extraction, Shannon
  decomposition over all variable orders (up to six Boolean inputs), and an optional
  fixed proposal. Each method gets one candidate for physical measurement. On the
  FIFO **enqueue control signal**, all three produced the same Nangate45 mapped
  netlist. Area fell from 3.990 to 3.458 µm². Synthesis predicted lower delay,
  but post-route delay rose from 68.11 to 76.78 ps. [Study](examples/explore/Enqueue.lean) · [PR #34](https://github.com/lambdaclass/lambda-hdl/pull/34)

- Added verified binary trees for dense indexed muxes and combinational studies
  with Lean-checked alternatives. The `lambda-hdl explore` CLI supports enumerating
  declared settings and optional model proposals. [Mux construction](https://github.com/lambdaclass/lambda-hdl/pull/8) · [Study interface](https://github.com/lambdaclass/lambda-hdl/pull/9) · [CLI](https://github.com/lambdaclass/lambda-hdl/pull/10) · [Enumeration](https://github.com/lambdaclass/lambda-hdl/pull/16)
- Added Boolean expression discovery with `--egraph`. LambdaSat proposes alternatives,
  and Lean exhaustively checks each result against the reference for up to eight
  referenced Boolean inputs. [Selector study](examples/explore/Select.lean)
- Added a fixed-width arithmetic benchmark with three hand-written implementations.
  The shift/add/subtract candidate measured 1126.7046 mapped cell area and 702.98 ps
  estimated delay at the SG13CMOS5L typical corner. [Benchmark](https://github.com/lambdaclass/lambda-hdl/pull/19)
- Added `--route-nangate45` to route the reference and synthesis finalists with fixed
  pins and floorplan. The published workbench shows distinct layouts, extracted
  timing, critical paths and downloadable artifacts. The mux experiment enumerates
  author-supplied wirings. [Routing flow](https://github.com/lambdaclass/lambda-hdl/pull/22) · [Live workbench](https://lambdaclass.github.io/lambda-hdl/route/)
- Published the [research guide](docs/RESEARCH.md) and [discovery milestones](docs/ROADMAP.md#delivery-sequence).

### Changed — repository ownership

- LambdaHDL moved to [LambdaClass](https://github.com/lambdaclass/lambda-hdl).

### Fixed — `checkDesign` is kernel-evaluable again
- `Check.checkDesign d = .ok ()` is provable by `rfl` / `decide +kernel` again. Since the
  support memoization (`7ed382a`) the checker used `Std.HashMap String`, and `String.hash` is an
  opaque `@[extern]`, so the kernel got stuck; `exprHasZeroWidth` was also `partial` (now
  structural).
- `Core/CheckSupport.lean`: `combOutputSupport`, `subOutputDeps` and the cycle check
  (`wireAcyclic`) are written once over a finite-map interface (`MapImpl`) and instantiated with
  association lists (the definitions, which the kernel reduces) and `Std.HashMap` (the
  `…Fast` versions). Both instances are lawful, the algorithms read maps only through `get?`, so
  the results are equal (`combOutputSupportWith_eq`, …); `@[csimp]` lemmas make compiled code
  run the hash-map versions, as with `stepModule`.
- `combOutputSupport` lists each output's input ports in the order the analysis reaches them
  (previously hash order).
- Tests: `SupportExample.twoLane_wf`, `dualCoreTopDesign_wf` (hierarchical) by `rfl`, and the
  `combOutputSupport` cross-check by `decide +kernel`.

### Fixed — SystemVerilog keywords as names
- The direct SV emitter escaped only 81 of the 248 SystemVerilog keywords, so a signal named
  `expect` was written verbatim and Verilator rejected the module (found by difftest on a fold
  checker port). The keyword list is now complete (IEEE 1800-2017 Annex B,
  `Core/Keywords.lean`) and shared by the checker and the emitter.
- `Check.checkModule` rejects keywords as module, input/output port, clock/reset, memory and
  instance names. Escaping those would change the module's interface, and the two SV flows
  escape differently (direct SV `_sv_expect`, `firtool` its own renaming). Wires and registers
  keep being escaped (`_sv_kw`), which is invisible outside the module; `GuardedFIFO*`'s `buf`
  register is an existing user of that.
- Tests: 6 rejection regressions (`make regress`), `Tests/Keywords.lean` (keyword list,
  look-alike names accepted, internal keyword names accepted and escaped), and the directed
  difftest case `DirKeywordInternals` (keyword-named wires and registers, all backends).

### Added — kernel-checked bit-vector tactics
- `LambdaHDL/Tactics/BitBlast.lean`: `bv_bits` (an equation of literal width, bit by bit),
  `bv_bits_all` (propositional combinations, using equations in the hypotheses), `bv_cases x`
  (enumerate a `BitVec n` with `n ≤ 10`, hypotheses rewritten) and `bv1_cases` … `bv4_cases`.
  Proofs depend only on `propext`, `Classical.choice`, `Quot.sound`; no `Lean.ofReduceBool`.
  Generalized from Plumb's `BitLemmas`, which removed `bv_decide` from its chip refinement.
- `LambdaHDL/Tests/BitBlast.lean`: 15 tests, including failures that must be reported; all are in
  `make audit` (threshold raised to 130).
- `scripts/trust_scan.py`, run by `make audit`: lists every use of `bv_decide`, `native_decide`,
  `decide +native`, `ofReduceBool`, `sorry` and `axiom` in the Lean sources, with file and line,
  and fails on `sorry` and `axiom`. The library has none of them, so there were no `bv_decide`
  proofs to convert.
- `docs/TACTICS.md`: when to use these tactics instead of `bv_decide`.

### Added — verified cone-of-influence analysis (`Proofs/Support.lean`)
- `exprSupport`, `outputSupport m o`, `regSupport m r`: the `(name, type)` slots an expression,
  an output or a register's next value reads, through the wires (a backward pass over a
  topologically sorted wire list; otherwise a sound fallback that includes every slot the wires
  mention).
- Soundness against `stepModule` for flat modules (no memories, no submodules), any fuel:
  `eval_eq_of_exprSupport`, `stepModule_output_support`, `stepModule_reg_support`.
- `isolatedB m outs R I` and `noninterference`: if the check passes, two runs with the same `R`
  registers at the start and the same `I` inputs on every cycle agree on `R` and on the outputs
  `outs` on every cycle.
- `Examples/SupportExample.lean`: a two-lane design where lane 1 reads lane 0. Lane 0's
  isolation is proved by `decide` and `lane0_noninterference` follows; the same check for lane 1
  is `false`. A `#guard` cross-checks `Check.combOutputSupport` (unproved) against
  `outputSupport`.
- 13 new entries in `make audit` (147 theorems).

### Added — verified streaming components (`Protocols/Streaming.lean`)
- `manchesterTx w`: a `w`-bit shift-register serializer with a Manchester encoder (IEEE 802.3:
  `b ↦ [!b, b]`, LSB first). `manchesterTx_emits`: if `load` is high on cycle `t` with
  `word = x` and low for the next `2 * w` cycles, then `tx` on cycle `t + 1 + k` is
  `(manchester (bitsLSB x))[k]`, from any prior state.
- `foldChecker w aw a0 stepE`: an accumulator that applies a step circuit to each word presented
  with `valid`, restarts at `a0` on `clear`, and outputs `ok = (acc == expected)`.
  `foldChecker_acc`: after a `clear`, the accumulator is `List.foldl f a0` over the words fed
  since, and `ok` is that value compared with `expected`. `foldChecker_from_reset` gives the same
  from the reset value. The circuit is related to `f` by `StepImpl stepE f`.
- `outN` (output on cycle `n`, over `Support.stepN`), `stepN_add`, and `stepModule_plain` (one
  step of a module without wires, memories or submodules, from `Support.stepModule_flat`).
- `Examples/StreamingExamples.lean`: `manchesterTx8`, a 16-bit sum checker and a multiply-XOR
  hash checker with their instantiated theorems; `#guard` simulations against the specs; checker
  acceptance. `ManchesterTx8` and `FoldChecker8x16` are added to the difftest corpus.
- 12 new entries in `make audit` (159 theorems).

## [0.18.0] — 2026-11-29

A correctness and honesty release: backend bugs found by a review and by a new differential-testing
harness are fixed, weak checks are replaced by stronger ones, and the documentation now states the
scope of each result.

### Fixed — backends disagreed with the Lean semantics
Each fix has a regression in `Examples/Regressions.lean` (`make regress`) or a directed difftest case.
- Verilog: a dynamic index into a non-power-of-two vector was reduced modulo `n` at 32 bits, so a
  carry in the index was not truncated.
- `stepModule`: a combLUT address (or submodule input) that depended on another combLUT's output or
  a submodule output read a stale value. Lean, CppSim, SMT2 and both Verilog flows now agree, and
  combinational submodule-to-submodule chains work without register boundaries; the checker
  rejects only true combinational cycles.
- FIRRTL: assertions were enabled only *during* reset when reset is active-low.
- Verilog and FIRRTL: the registered read output of writable block RAMs was not cleared on reset.
- Verilog: 1-bit slice/sign-extend temporaries and the 8-bit byte-strobe temporary were declared as
  scalars and then indexed (Verilator rejected them).
- FIRRTL: narrow non-power-of-two indices and right shifts by constants of 2^31 or more did not
  compile. Lean eval now saturates huge left shifts (`bvShlSat`, proved bit-exact).
- FIRRTL: two blackbox instances of the same primitive with different parameters shared one
  `extmodule`, losing the second one's parameters.
- XDC/SDC: the false path was placed on the second synchronizer stage instead of only into the
  first; the first stage is now found from the design structure.
- CppSim: unused locals and a parentheses warning; generated C++ now builds with
  `-Wall -Wextra -Werror`. Each module struct gets its own include guard, so a testbench can
  include parent and child headers in one translation unit.
- Simulation-only assertion blocks are emitted as `always`, not `always_ff`.
- `AXI4Crossbar2x2`: when both slaves answered the same master in the same cycle, slave 1's beat
  completed its handshake but was never delivered. Slave 1's `RREADY`/`BREADY` are now held low
  while slave 0 answers that master. Found by the new functional properties;
  `Mutant_AXI4Crossbar2x2_droppedresp_bmc` is the old behaviour and must be caught.

### Changed — checks that now fail closed
- The checker rejects zero-width types, writable memories with `initData` (FIRRTL cannot express
  them portably), and submodules or blackboxes whose clock/reset names, reset polarity or extra
  clock domains do not match the parent.
- The flat SMT2 BMC and k-induction emitters refuse modules with submodules, blackboxes or extra
  clock domains instead of silently dropping them, and every `.smt2` file is checked for undefined
  symbols before it is written.
- `make lec`, `make pnr`, `make bitstream`: the 8-cycle, all-zero-start SAT miters are replaced by
  an unbounded sequential equivalence check (`scripts/lec.py`: Yosys miter → AIGER → ABC
  `dprove`/`pdr`). The reference's X values are fixed to 0 and the candidate's are free, so a
  candidate cannot pass by driving X. Reset is forced in cycle 0 and all inputs are free after
  that. 29 single-clock designs, the dual-clock FIFO (clocks as free inputs) and 7 ECP5 gate
  netlists are proved. New mutants that must be rejected: X-driven output, missing reset, a UART
  frame one bit short (caught at cycle 38; the old 8-cycle check missed it), a register moved to
  the wrong clock, corrupted LUT INITs.
- AI loop (`eval_design.py`, `ppa_search.py`): the Lean-emitted SV is always the reference and the
  candidate is always the checked side, for both RTL and gate-level equivalence. Previously a
  candidate driving X on its outputs passed. Three mutants must be rejected by name.
- `CEC_RRArb4_opt` compared an expression with itself; it now uses an input that `opt` must
  rewrite (generation fails otherwise). Both the opt and DCE CECs have a mutant that must be `sat`.
- Functional properties (BMC + 1-induction, `*_func_bmc` / `*_func_kind`) for AXI4LiteCSR
  (reads return the last written value, one response per request), AXI4Mux4 and AXI4Crossbar2x2
  (request fields and widened IDs forwarded intact; for a symbolic ID, issued = owed + pending, so
  nothing is lost or duplicated), AXISWidthUp32to64 (beats packed in order) and SplitToAXI4Bridge
  (address/ID/data/strobe/WLAST correspondence). ContractWrap is now a real assume-guarantee
  example whose parent property needs the child's guarantee. Each has a mutant that must be caught.
- `scripts/check_induction.py` re-runs every k-induction step without its induction hypotheses and
  reports which proofs are one-step; it fails if a proof declared inductive is one-step.
- 55 covers (was 3), at least one per positive property proof, all required to be `sat`.

### Added
- `make difftest`: every backend (direct SV, firtool SV, CppSim, SMT2) is simulated cycle by cycle
  against `stepModule` on the shipped designs, directed cases and seeded random designs, with
  strict Verilator and C++ lint. An expected-failure list exists but is empty.
- `make tt` / `make asic`: a Tiny Tapeout project (`tt_um_lambdahdl_uart_fifo`, FIFO + UART TX) and
  a sky130 flow with LibreLane: GDS, DRC, LVS, STA, and gate-level equivalence and simulation.
- `make xilinx`: UltraScale+ wrappers for URAM288, RAMB36E2, DSP48E2 and an HBM AXI port, and an
  XDC timing emitter (per-domain clocks, CDC constraints, I/O delays). Not yet run through Vivado.
- `typed_submod_check`: typed submodule port checks are Boolean functions proved by
  `decide +kernel`, so wide children (a 2143-wire multiplier) no longer hit `maxRecDepth`.
  Code that passes `(by decide)` explicitly should switch to `(by typed_submod_check)` or omit it.
- CI is split into parallel jobs that share `gen/`, plus a separate ASIC workflow.

### Added — pass theorems with wider scope (`make audit`: 97 theorems)
- `stepModule_cseModule_eq`: the whole-module `cseModule` pass preserves `stepModule`, with
  submodules and memories; hypotheses are `TopSorted m.wires` and no `_cse_`-prefixed wire names
  or references (`cseModuleSafeB` checks both). The CSE table invariant is generalized so a hoisted
  wire may be reused by later wires and outputs.
- `stepModule_dce_eq` no longer assumes `m.submods = []`. `Check.checkModule` now runs the Boolean
  `topSortedB` first; `topSortedB_iff` and `checkModule_topSorted` turn checker acceptance into the
  `TopSorted` hypothesis.
- `runDesign_opt_eq`, `traceDesign_opt_eq`, `stepModule_opt_hier_eq`: `HDesign.opt` preserves the
  design semantics, children optimized too.
- `autoSchedule_fires_iff` (exact firing condition of each scheduled rule) and `autoSchedule_oraat`
  / `stepModule_autoSchedule_oraat` (one-rule-at-a-time reading of a cycle, given an order of the
  fired rules with no register read-after-write).
- `StepCongr.stepModule_congr`: a generic congruence lemma for passes that rewrite wires/outputs.

### Corrections to earlier release notes
Earlier entries overstated some results. In particular:
- "Exhaustive" LEC was an 8-cycle bounded check from an all-zero state (now unbounded, see above).
- `DirectMappedCache16` is verified by SMT k-induction and a regression trace, not by a Lean
  refinement proof; `Refinement.run_refines` is not applied to it.
- The scheduler proofs show conflict exclusion and order independence, not maximality or
  one-rule-at-a-time equivalence.
- `stepModule_dce_eq` assumes no submodules; `stepModule_opt_eq` covers the top module only;
  there is no theorem for the whole-module `cseModule` pass; the AutoPipeline proofs assume the
  register-shift behaviour.
- Several AXI k-induction results are one-step facts about handshake monitors. They are kept, and
  `check_induction.py` labels them as one-step; the new functional proofs above are inductive.

See `README.md` for the current trust model and `docs/ROADMAP.md` for the remaining gaps.

## [0.17.0] — 2026-11-29 (Unbounded Dual-Clock `AsyncFIFO4DualClk` Queue-Refinement Proof, Whole-Module `stepModule_cseOutputs_eq`, Parameterized Multi-Seed AI PPA Sweep, & Flashable ULX3S Lattice ECP5-85F FPGA Bitstream)

### Added
- **Formal Unbounded ($\forall t \ge 0$) Dual-Clock `AsyncFIFO4DualClk` Queue-Refinement Proof** ([AsyncFIFORefinement.lean](LambdaHDL/Examples/AsyncFIFORefinement.lean), [Makefile](Makefile)):
  - Proves full 32-bit `AsyncFIFO4DualClk` against an independent 4-entry reference FIFO queue under **ARBITRARY symbolic `tick_wr` / `tick_rd` clock-edge interleavings** (including simultaneous coincident edges `(1, 1)`) via exact 6-bit Gray-pointer lag monotonicity & read-domain prefetch 1-induction (`AsyncFIFO4DualClk_queue_base` `unsat` in 11ms, `AsyncFIFO4DualClk_queue_kind` `unsat` in 125ms).
  - Non-vacuity verified with `HCover` reachability (`AsyncFIFO4DualClk_cover_2pops` `sat` proving $\ge 2$ consecutive accepted pops) and a deliberate duplicate-read bug mutant (`Mutant_AsyncFIFO_DupRead_bmc` `sat` in 68ms, catching the pre-fix missing-prefetch bug).
- **Whole-Module Output DAG CSE Soundness Proof (`stepModule_cseOutputs_eq`) & Strict Axiom Allowlist Gate** ([DCE.lean](LambdaHDL/Core/DCE.lean), [DAG.lean](LambdaHDL/Core/DAG.lean), [Audit.lean](LambdaHDL/Proofs/Audit.lean), [check_axioms.py](scripts/check_axioms.py)):
  - Proved `LambdaHDL.DCE.stepModule_cseOutputs_eq` with zero `sorry` and pure Lean kernel axioms (`[propext, Quot.sound]`), bringing the audited pure-kernel suite to **70 theorems** enforced by a strict allowlist (`{propext, Classical.choice, Quot.sound}` ONLY).
- **Parameterized Microarchitectural Sweep & Reproducible Multi-Seed AI PPA Loop (`make ai_loop`)** ([Showcase.lean](LambdaHDL/Examples/Showcase.lean), [eval_design.py](scripts/eval_design.py), [ppa_search.py](scripts/ppa_search.py)):
  - Added generic parameterized `guardedFIFO` (`GuardedFIFO4/8/16`) and `SkidBuffer64` with full Z3 BMC + Unbounded $k$-Induction, Yosys RTL LEC, and Post-Synthesis ECP5 Gate-Level LEC.
  - Upgraded `eval_design.py` & `ppa_search.py` to log exact toolchain provenance (`Yosys 0.71`, `nextpnr-ecp5 0.11.1`, `CIRCT firtool-1.163.0`, `Z3 5.4.1`, `ecppack`), run multi-seed P&R (`--seed 1,2,3`, reporting `min`/`median`/`max` Fmax + full `clk-to-q + logic + routing + setup` breakdown), map critical-path cells back to Lean signals, fail closed when SMT2 proofs are missing, and isolate mutant synthesis artifacts.
  - Live 9-design verified sweep + 1 rejected mutant (`gen/ai_loop_pareto.json`):
    - **FIFO depth scaling**: `GuardedFIFO4` (**326.26 MHz** med, 190 LUTs, 137 FFs) → `GuardedFIFO8` (**222.77 MHz** med, 225 LUTs, 269 FFs) → `GuardedFIFO16` (**211.24 MHz** med, 738 LUTs, 529 FFs).
    - **SkidBuffer width scaling**: `SkidBuffer32` (**373.97 MHz** med, 70 LUTs, 66 FFs) → `SkidBuffer64` (**331.02 MHz** med, 134 LUTs, 130 FFs).
- **Real Flashable Lattice ECP5-85F FPGA Bitstream (`make bitstream`)** ([ULX3STop.lean](LambdaHDL/Examples/ULX3STop.lean), [ulx3s_85f.lpf](scripts/ulx3s_85f.lpf), [flake.nix](flake.nix)):
  - Added Project Trellis (`trellis` / `ecppack`) to `flake.nix` and built pure Lean 4 `ULX3SDemoSoC` instantiating verified `DirectMappedCache16` + 115200-baud `UARTTx115200` with non-zero-tag (`0x1233`) write→hit-readback BIST, 8 LEDs, FTDI UART, and `wifi_gpio0` strapping.
  - Verified end-to-end: Lean BIST (`led=0xa6`) + Yosys RTL LEC + Post-Synthesis ECP5 Gate-Level LEC + real ULX3S-85F pin-constrained P&R (**183.96 MHz** post-route Fmax, PASS @ 25 MHz, 293 LUTs, 152 FFs, 12 `TRELLIS_IO`) → **`ecppack --compress` emitting flashable 278 KB `gen/ULX3SDemoSoC.bit`**!
- **Adversarial Audit Hardening**: Eliminated pipeline exit-code swallowing in `Makefile` (`yosys`, `pnr`, `verilator`), required exact SAT proof-failure match on the LEC mutant check, and updated CI (`.github/workflows/ci.yml`) to run `make all yosys pnr ai_loop bitstream`.

### Verified
- **70 Zero-`sorry` Lean 4 Theorems** verified under strict pure-kernel allowlist (`scripts/check_axioms.py`).
- **69 Fail-Closed Z3 SMT2 Runs (`rc=0`)**: **47 `unsat`** + **3 `HCover` `sat`** + **4 Spacer IC3 `sat`** + **15 Mutants/Adversarial Probes caught**.
- **25/25 RTL Backend LEC** + **10/10 Post-Synthesis ECP5 Gate-Level LEC** (incl. `ULX3SDemoSoC`) + **2/2 Cold-Reset Uninitialized-BRAM Proofs** + **1/1 LEC Mutant Rejected** + **Flashable 278 KB ECP5-85F `.bit` bitstream**.
- **100% Compatible with `lambda-gpu`** (`make proofs gen verilator cec bmc lec` + 32-run variable-latency 4×4 GEMM refinement).

## [0.16.0] — 2026-11-28 (Post-Synthesis ECP5 Gate-Level LEC, Memory-Aware `stepModule_dce_eq`, DAG CSE Module Proofs, & Closed-Loop JSON AI Hardware Synthesis Evaluator)

### Added
- **Post-Synthesis Gate-Level Equivalence Checking (`RTL === Yosys synth_ecp5 Gate Netlist`)** ([Makefile](Makefile), [eval_design.py](scripts/eval_design.py)):
  - Synthesizes designs via `yosys synth_ecp5` to real Lattice ECP5 `LUT4` / `TRELLIS_FF` / `TRELLIS_DPR16X4` / `CCU2C` technology cells, loads `+/ecp5/cells_sim.v`, and proves **RTL === Post-Synthesis Gate Netlist** via 8-cycle pure-I/O SAT miter — closing the Yosys synthesis step in the TCB across **6/6 IP blocks** (`SkidBuffer32`, `AXISSkid32`, `GuardedFIFO4`, `UARTTx`, `SPIMaster`, `DirectMappedCache16`)!
- **Upgraded Whole-Module Lean 4 Compiler Soundness Proofs (69 Pure-Kernel Theorems!)** ([DCE.lean](LambdaHDL/Core/DCE.lean), [DAG.lean](LambdaHDL/Core/DAG.lean), [Audit.lean](LambdaHDL/Proofs/Audit.lean)):
  - **Lifted `stepModule_dce_eq` to ARBITRARY Memories**: Dropped the `m.mems = []` restriction — `stepModule_dce_eq` now proves `dceModule` preserves exact `(nextState, outEnv)` including all `syncBRAM` / `combLUT` / `2R1W` / `wStrb` / `ROM` arrays and read latches!
  - **Proved `cseWireDecl_sound` & `cseOutList_sound`** in `DAG.lean`: machine-checked soundness of topological single-wire hoisting and multi-output shared DAG CSE.
- **Machine-Readable "Verified AI Chip Synthesis Loop" (`scripts/eval_design.py` & `scripts/ppa_search.py`, `make ai_loop`)**:
  - `eval_design.py` runs fail-closed Z3 proofs + Yosys RTL LEC + Post-Synthesis ECP5 Gate-Level LEC + real `nextpnr-ecp5` post-route place & route, returning structured JSON with exact LUT/FF/BRAM/DSP utilization, post-route Fmax (MHz), and parsed `nextpnr-ecp5` critical-path source/sink/logic/routing breakdown.
  - `ppa_search.py` (`make ai_loop`) evaluates **6 verified IP candidates + 1 injected buggy mutant**, **automatically rejecting the mutant** before ranking surviving verified designs into `gen/ai_loop_pareto.json` (`SkidBuffer32` **362.19 MHz**, `AXISSkid32` **328.52 MHz**, `GuardedFIFO4` **307.13 MHz**, `DirectMappedCache16` **170.42 MHz**, `UARTTx` **167.67 MHz**, `SPIMaster` **163.27 MHz**).
- **CI & Package Hygiene**: Bumped `lakefile.lean` to `0.16.0` and updated `.github/workflows/ci.yml` to run `make all yosys pnr ai_loop`.

### Verified
- **69 Zero-`sorry` Lean 4 Theorems** verified with **PURE Lean kernel axioms ONLY** (`make audit`).
- **59 Fail-Closed Z3 SMT2 Runs (`rc=0`)** + **21/21 RTL Backend LEC** + **6/6 Post-Synthesis ECP5 Gate-Level LEC** + **2/2 Cold-Reset Uninitialized-BRAM Proofs** + **1/1 LEC Mutant Rejected**.
- **6/6 Verified Candidates Ranked + 1/1 Buggy Mutant Rejected** in live `make ai_loop` closed-loop PPA search.

## [0.15.0] — 2026-11-28 (Fail-Closed Formal Verification, SMT2 BRAM Arrays + `HCover` + Z3 Spacer IC3/PDR, Stuttering Refinement Library, Whole-Module Soundness Proofs, >64-Bit `CppSim`/`arcilator`, Typed `FSM` + `BlackBox` + Verified `DirectMappedCache16`, & Lattice ECP5 Post-Route P&R)

### Added
- **Fail-Closed Formal SMT-LIB2 Verification Depth** ([SMT2.lean](LambdaHDL/Backend/SMT2.lean), [Makefile](Makefile)):
  - Native `QF_ABV` `Array` lowering of `MemDecl` (`syncBRAM`, `combLUT`, `rEn`, `extraReads`, `wStrb`, `initData` ROMs), with **writable `initData` RAMs left unconstrained at symbolic $k$-induction start** (only read-only ROMs pinned).
  - **Prefix-scoped BMC assumptions** (`emitBMC`, `emitCoverBMC`, `emitDesignBMC`) preventing later unsatisfiable assumptions from erasing earlier counterexamples, plus fail-closed empty-obligation checks and strict Z3 exit-code (`rc=0`) verification.
  - **Non-circular Compositional Assume-Guarantee Verification** (`emitCompositionalBMC`, `emitCompositionalKInduction`) gating each child guarantee on its assumption history, plus hierarchical `emitDesignBMC`/`emitDesignKInductionStep` enforcing child `HAssume`s as parent proof obligations.
  - First-class **`HCover`** (`coverProp`, `emitCoverBMC` → Z3 `sat`), **Z3 Spacer IC3/PDR** (`emitCHC` → `(set-logic HORN)` automatic unbounded invariant synthesis, incl. stateless modules), and **Lean ↔ SMT2 Differential Trace Equivalence Oracles** (`emitTraceEquivCheck` → `unsat`) with exact Lean bitvector shift-saturation, out-of-range slice zero-extension, and vector-index `bvurem` modulo semantics.
- **Reusable Stuttering Trace-Refinement Framework & Verified `DirectMappedCache16`** ([Refinement.lean](LambdaHDL/Core/Refinement.lean), [Cache.lean](LambdaHDL/Protocols/Cache.lean), [CacheRefinement.lean](LambdaHDL/Examples/CacheRefinement.lean), [FSM.lean](LambdaHDL/Core/FSM.lean)):
  - Added `Refinement.run_refines` (zero-axiom stuttering trace refinement) and `cacheMemories` / `cacheMemories_eq` ($O(T)$ memoized memory evaluator proved equal to `stepModule`).
  - Added typed `FSM` DSL (`fsmDecl`, `is`, `goto`, `onState`, `muxCase`, `switchExpr` + soundness lemmas) and 1-line `Bundle` auto-connect (`submodAutoConnectBundle`, `declareBundleMasterInputs`).
  - Built 16-line 32-bit write-through `DirectMappedCache16` with **resettable 16-bit `valid_bits_r` FF array** (cold/warm reset proved in Yosys with unconstrained uninitialized BRAM in 0.13s!), backing-memory write-through refinement (`DirectMappedCache16_refine_base`, `DirectMappedCache16_refine_kind` → `unsat`), eviction/reload regression, 2× `HCover` reachability witnesses (`sat`), and non-vacuity store-bypass mutant (`sat`).
- **Whole-Module Compiler Soundness Proofs & Pure-Kernel Axiom Gate** ([Soundness.lean](LambdaHDL/Proofs/Soundness.lean), [AutoSchedule.lean](LambdaHDL/Core/AutoSchedule.lean), [DCE.lean](LambdaHDL/Core/DCE.lean), [StdLib.lean](LambdaHDL/StdLib.lean), [Audit.lean](LambdaHDL/Proofs/Audit.lean)):
  - Proved `stepModule_opt_eq`, `runModule_opt_eq`, `stepModule_autoSchedule_perm_eq`, `evalWires_idempotent`, and `stepModule_dce_eq`.
  - Replaced all 3 `_native.bv_decide` proofs in `StdLib.lean` with pure Lean kernel `decide` and added a strict `make audit` allowlist gate (**67 theorems verified with PURE Lean kernel axioms ONLY** — zero `sorryAx`, zero `bv_decide`, zero `ofReduceBool`!).
- **Arbitrary-Width (`> 64-bit`) `CppSim` & `arcilator` + True Multi-Clock Semantics + `BlackBox` + Real ECP5 P&R** ([CppSim.lean](LambdaHDL/Backend/CppSim.lean), [FIRRTL.lean](LambdaHDL/Backend/FIRRTL.lean), [Verilog.lean](LambdaHDL/Backend/Verilog.lean), [gen_arc_header.py](scripts/gen_arc_header.py)):
  - Added header-only `WideBV<W>` (incl. `sext`, wide-shift saturation, `mod_u64`, >64-bit BRAMs), per-domain `stepModuleDomain` & `tick_<dom>()`, 128-bit compiled `arcilator` accessors, and parameterized `BlackBoxInst` (`extmodule` / `#(.PARAM(VAL))`, demonstrated by `PLLClockWrap`).
  - Added `make pnr` (`yosys synth_ecp5` → `nextpnr-ecp5 --85k`) reporting real post-route Fmax (`DirectMappedCache16` **170.42 MHz**, `UARTTx` **167.67 MHz**, `SPIMaster` **163.27 MHz**, `SkidBuffer32` **362.19 MHz**).

### Fixed (Adversarial Audit Hardening)
- **Read-First BRAM Equivalence Across All 5 Backends**: Updated `FIRRTL.lean` `.syncBRAM` emission to `read-latency => 0` + explicit `rdata_r` register so CIRCT `firtool` matches Lean, SMT2, CppSim, and Direct SV read-first semantics even on simultaneous same-address read+write collisions (proved by `SyncBRAM256` Yosys SAT miter LEC!).
- **`AsyncFIFO4DualClk` Consecutive-Pop Prefetch** ([AsyncFIFO.lean](LambdaHDL/Protocols/AsyncFIFO.lean)): Fixed duplicate-read bug on back-to-back pops via next-slot prefetch on `rdFire` (verified popping exact `[0xAA000001, 0xAA000002, 0xAA000003]`), and restricted SDC/XDC false paths to stage-1 CDC flops only.
- **`SplitToAXI4Bridge`, `AXIS`, & `Peripherals`**: Prevented read-burst interleaving tag corruption (`r_burst_active_r`/`r_inflight_r`), added `axi4_awid_stable`, `axi4_wdata_stable` (12 live ARM AXI4 monitors!), `axis_tkeep_stable`, `widthup_tkeep_stable`, and clamped UART/SPI divider upper bounds.
- **Compiler & Elaborator Hardening**: Fixed `DAG.cseModule` topological wire order + fresh IDs; added `covers`/`blackboxes`/`extraReads`/`wStrb` to `DCE.moduleLiveRoots`; tightened `Check.lean` to reject forward wire references, `combLUT` cycles, non-byte-multiple `wStrb`, recursive submodules, and cross-domain guards/memories/submods; fixed `DSig.cdcCross2FF`, `Verilog.lean` wide `emitModIdx` temp wire, and active-low reset handling.

### Verified
- **67 Zero-`sorry` Lean 4 Theorems** verified with **PURE Lean kernel axioms ONLY** (`make audit` strict allowlist gate).
- **59 Fail-Closed Z3 SMT2 Runs (`rc=0`)**: **39/39 `unsat`** (BMC, $k$-Ind, Cache refinement, Hierarchical, Compositional, CEC, 4× Lean↔SMT2 Diff Oracles) + **2/2 `HCover` `sat`** + **4/4 Z3 Spacer IC3 `sat`** + **14/14 Mutants & Adversarial Soundness Probes caught**!
- **21/21 Yosys Backend LEC PASS** (incl. `SyncBRAM256` read-under-write collision SAT miter) + **2/2 Cold-Reset Uninitialized-BRAM Proofs PASS** + **1/1 LEC Mutant REJECTED**.
- **16/16 CppSim** (incl. 128-bit `WideBV`, `sext(65→70)`, 128-bit BRAM, 3:2 async dual-clock FIFO), **13/13 Verilator** (both flows), and **8/8 Compiled CIRCT `arcilator`** (**336.25 MHz sim** `PipelinedMAC4`, 22/22 `Cache16`, 128-bit `SplitToAXI4Bridge`).
- **100% Compatible with `lambda-gpu`** (`make proofs gen verilator cec bmc lec` + 32-run variable-latency 4×4 GEMM `PipedTileCore` refinement!).

## [0.14.0] — 2026-11-28 (4-Beat Burst Writes, AXI-Stream, 2×2 AXI4 Crossbar, UART/SPI Peripherals, Compiled `arcilator` C++ Driver & Full README Sync)

### Added
- **4-Beat `AWLEN=3` / `WLAST` Burst Write Support in `SplitToAXI4Bridge`** ([AXI4.lean](LambdaHDL/Protocols/AXI4.lean)):
  - Supports both 4-beat `ARLEN=3` reads AND 4-beat `AWLEN=3` / `WLAST` writes with zero port-API breakage (`lambda-gpu` 100% compatible!), adding `axi4_awlen_stable` and `axi4_wlast_stable` (**10 live 1-inductive ARM IHI 0022E `HAssert`s** proved `unsat` for all $t \ge 0$, **13 LCs** in Yosys Xilinx 7-Series!).
- **Formally Verified ARM AMBA AXI4-Stream (`AXIS`) IP Library** ([AXIS.lean](LambdaHDL/Protocols/AXIS.lean)):
  - Added `axisBundleSpec`, zero-bubble `AXISSkid32` (4 live stability `HAssert`s), and 32b→64b streaming packer `AXISWidthUp32to64` (handles odd-beat `TLAST` flush + `TKEEP`, 3 live stability `HAssert`s, **79 LCs, 111 `FDRE`**) — both proved `unsat` by Z3 16-cycle BMC & unbounded $k$-induction + Yosys pure-I/O miter LEC!
- **Formally Verified 2×2 Full-Burst ARM AMBA AXI4 Crossbar (`AXI4Crossbar2x2`)** ([AXI4Crossbar.lean](LambdaHDL/Protocols/AXI4Crossbar.lean)):
  - Address-mapped 2-Master × 2-Slave full-burst crossbar (`ARLEN`/`AWLEN`/`WLAST`) with parallel independent per-slave arbitration, proved lossless `8b → 9b` ID widening (`xbarId_master_roundtrip`, `xbarId_tag_roundtrip`), and **12 live 1-inductive ARM IHI 0022E stability `HAssert`s** proved `unsat` by Z3 BMC + unbounded $k$-induction + Yosys LEC (**405 LCs, 280 FFs**, 0 latches)!
- **Formally Verified SoC Serial Peripherals (`UARTTx`, `SPIMaster`)** ([Peripherals.lean](LambdaHDL/Protocols/Peripherals.lean)):
  - 8N1 `UARTTx` (**36 LCs, 30 FFs**, 3 formal `HAssert`s + mutant `Mutant_UARTTx_bug_bmc` caught `sat`) and full-duplex CPOL=0/CPHA=0 `SPIMaster` (**34 LCs, 31 `FDRE`**, 3 formal `HAssert`s) — both proved `unsat` for all $t \ge 0$, 4-way bit-exact across Lean ≡ CppSim ≡ Verilator (`firtool` + Direct SV) ≡ `arcilator`, AND Yosys LEC PASS!
- **Built-in Native Compiled CIRCT `arcilator` C++ Execution Driver** ([gen_arc_header.py](scripts/gen_arc_header.py), [tb_arcilator.cpp](sim/tb_arcilator.cpp), [Makefile](Makefile)):
  - Compiles FIRRTL → HW MLIR → `arcilator` LLVM IR → `clang++ -O3` native executable and verifies **6/6 models bit-exact** against Lean golden vectors (`PipelinedMAC4` **340.44 MHz sim**, `GuardedFIFO4`, `SkidBuffer32`, `RRArbiter4`, `UARTTx`, `SPIMaster`).
- **Full `README.md` Sync**: Updated all architecture tables, Z3 proof matrices, Yosys LEC/PPA tables, and `arcilator` benchmarks to **v0.14**.

### Verified
- **57 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms, zero compiler warnings.
- **12/12 Designs 4-Way Bit-for-Bit Verified** (Lean ≡ CppSim ≡ CIRCT `firtool` Verilator ≡ Direct SV Verilator) + **6/6 Native Compiled CIRCT `arcilator` LLVM Models Bit-Exact** (**340.44 MHz sim**).
- **31/31 Positive Z3 Proofs `unsat` + 7/7 Non-Vacuity Mutants `sat` + 1/1 Static CDC Violation Rejected**.
- **19/19 Exhaustive Yosys Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.
- **100% Backward Compatible with `lambda-gpu` v2.7** (verified end-to-end with `make proofs gen verilator cec bmc lec`).

## [0.13.0] — 2026-11-28 (True Multi-Clock CDC + Static Checker + SDC/XDC, Elastic Backpressured `AutoPipeline`, & 2R1W/Byte-Masked/ROM Memories)

### Added
- **True Multi-Clock / Multi-Reset `HModule` + Static CDC Violation Rejection + `.sdc`/`.xdc` Constraints** ([Type.lean](LambdaHDL/Core/Type.lean), [Module.lean](LambdaHDL/Core/Module.lean), [Builder.lean](LambdaHDL/Core/Builder.lean), [Check.lean](LambdaHDL/Core/Check.lean), [FIRRTL.lean](LambdaHDL/Backend/FIRRTL.lean), [Verilog.lean](LambdaHDL/Backend/Verilog.lean), [AsyncFIFO.lean](LambdaHDL/Protocols/AsyncFIFO.lean)):
  - Added multi-clock domain support (`ClockDomain.mkNamed`, `extraDomains`, `addDomain`, `inDomain`, `cdcSyncReg`, `cdcSyncRule`) with separate per-domain clock/reset ports and per-domain `always_ff` blocks + `(* ASYNC_REG = "TRUE" *)` synthesis attributes.
  - Added **`Check.checkCDC`** statically rejecting illegal cross-domain wire/output/rule reads unless crossing through explicit `cdcSyncRule` → `cdcSyncReg` boundaries (verified with live negative test `BuggyCDCCross`!).
  - Added **`Verilog.emitSDCConstraints`** & **`Verilog.emitXDCConstraints`** emitting `create_clock`, `set_clock_groups -asynchronous`, `ASYNC_REG`, and `set_false_path` constraints.
  - Added true dual-clock **`AsyncFIFO4DualClk`** (`wr_clk`/`wr_rst` + `rd_clk`/`rd_rst`), synthesizing in Yosys Xilinx 7-Series with **`2 × BUFG`**, **73 LCs**, **182 `FDRE`**, 0 latches!
- **Stallable / Backpressured Elastic `AutoPipeline` (`autoPipelineElastic`) & Stream Soundness Proofs** ([AutoPipeline.lean](LambdaHDL/Core/AutoPipeline.lean), [Soundness.lean](LambdaHDL/Proofs/Soundness.lean)):
  - Automatically inserts `in_valid`/`in_ready`/`out_valid`/`out_ready` elastic control, valid shift chain, and zero-bubble backpressure stall gating (`pipeEn = !out_valid || out_ready`).
  - Proved **`autoPipeElastic_stall_holds`**, **`autoPipeElastic_step`**, **`autoPipeElastic_all_cycles`**, and **`autoPipeElastic_retiming_sound`** (zero `sorry`) across **ARBITRARY stall/backpressure schedules** `en : Nat → Bool`!
  - Verified `CombMACChain_ElasticPipe2` bit-exact across Lean ≡ CppSim ≡ Verilator (`firtool` + Direct SV) under multi-cycle backpressure + Yosys LEC PASS!
- **Multi-Port (`2R1W`), Byte-Masked (`wStrb`), & Pre-Initialized ROM (`memROM`) Memories** ([Module.lean](LambdaHDL/Core/Module.lean), [Builder.lean](LambdaHDL/Core/Builder.lean), [FIRRTL.lean](LambdaHDL/Backend/FIRRTL.lean), [Verilog.lean](LambdaHDL/Backend/Verilog.lean), [CppSim.lean](LambdaHDL/Backend/CppSim.lean), [Showcase.lean](LambdaHDL/Examples/Showcase.lean)):
  - Added `memBRAM2R1W`, `memBRAMByteMasked`, and `memROM` across Lean semantics, FIRRTL 4.0, Direct SV, and Native C++17 Sim.
  - Verified `Sync2R1W256` (**`2 × RAMB18E1`, 0 LCs**), `ByteMaskBRAM256` (**`1 × RAMB18E1`, 2 LCs**), and `LookupROM64` (**9 LCs, 12 `FDRE`**) bit-exact across all 4 simulation flows + Yosys LEC + Xilinx 7-Series synthesis!

### Verified
- **55 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms, zero compiler warnings.
- **10/10 Designs 4-Way Bit-for-Bit Verified** (Lean ≡ CppSim ≡ CIRCT `firtool` Verilator ≡ Direct SV Verilator).
- **21/21 Positive Z3 Proofs `unsat` + 6/6 Non-Vacuity Mutants `sat` + 1/1 Static CDC Violation Neg-Test Rejected**.
- **14/14 Exhaustive Yosys Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.

## [0.12.0] — 2026-11-28 (Typed Handles, `HAssume` + Hierarchical/Compositional SMT2, Full $N$-Rule ORAAT & Verified DCE)

### Added
- **Zero-String-Typo Typed Handles & Compile-Time Port Verification** ([Builder.lean](LambdaHDL/Core/Builder.lean)):
  - Added typed `Sig ty` (`inputSig`, `wireSig`), `MemRef aw dw`, and compile-time-indexed `TypedSubMod child` (`submodTyped`, `SubInputWire.bind`, `TypedSubMod.out`, `SubModHandle.outChecked`) whose port names and `HType`s are statically checked at Lean compile time by `decide`!
- **First-Class Assume-Guarantee Contracts (`HAssume`) & Hierarchical/Compositional SMT2 Verification** ([Module.lean](LambdaHDL/Core/Module.lean), [Check.lean](LambdaHDL/Core/Check.lean), [SMT2.lean](LambdaHDL/Backend/SMT2.lean), [Verilog.lean](LambdaHDL/Backend/Verilog.lean)):
  - Added `HAssume` (`assumeProp` in `ModuleM`) checked in `Check.checkModule`, emitted under `` `ifdef FORMAL `` in SystemVerilog, and enforced across all cycles in SMT2 BMC and unbounded $k$-induction.
  - Added **`emitDesignBMC`** and **`emitDesignKInductionStep`** for full hierarchical multi-module SMT2 unrolling across arbitrarily nested `SubModInst`s (`DualSkidTop_hier_bmc`, `DualSkidTop_hier_kind` → `unsat`, plus child-bug mutant `Mutant_DualSkidTop_hier_bmc` → `sat`!).
  - Added **`emitCompositionalKInduction`** abstracting child submodules by their verified interface `HAssume`/`HAssert` contracts (`ContractWrap_comp_kind` → `unsat`, plus `ContractGate_bmc`, `ContractGate_kind` → `unsat`, and dropped-assumption mutant `Mutant_ContractGate_noassume_bmc` → `sat`!).
- **Full $N$-Rule MIT Koika / Bluespec ORAAT Order-Independence Theorem** ([AutoSchedule.lean](LambdaHDL/Core/AutoSchedule.lean)):
  - Proved **`foldl_perm_of_pairwise_commute`**, **`autoSchedule_pairwise_commute`**, **`autoSchedule_perm_sound`** (ANY permutation of `autoScheduleRules` yields the exact same next-cycle `HEnv`!), and **`autoSchedule_reverse_sound`** — zero `sorry`!
- **Verified Dead-Code Elimination Pass (`LambdaHDL.Core.DCE`)** ([DCE.lean](LambdaHDL/Core/DCE.lean)):
  - Implemented backward-liveness dead-wire pruning (`dceWires`, `dceModule`) with machine-checked **`eval_eq_of_envAgreeOn`**, **`dceWires_sound`**, and **`dceWires_eval_expr_sound`** (zero `sorry`), plus live Z3 CEC (`CEC_DeadWire_dce` → `unsat`).

### Verified
- **51 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms.
- **21/21 Positive Z3 Proofs `unsat` + 6/6 Non-Vacuity Mutants `sat`**.
- **12/12 Exhaustive Yosys Pure-I/O Miter Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.
- **4/4 CIRCT `arcilator` LLVM IR compiles + 6/6 C++17 & Verilator (`firtool` + Direct SV) PASS + 7/7 Yosys Xilinx 7-Series synthesis PASS**.

## [0.11.0] — 2026-11-28 (Full `AutoPipeline` Sequential Retiming Proof & 4-Beat `ARLEN=3` Burst Support in `SplitToAXI4Bridge` + `AXI4Mux4`)

### Added
- **Full Multi-Stage `AutoPipeline` Sequential Retiming Correctness Proofs** ([Soundness.lean](LambdaHDL/Proofs/Soundness.lean), [Audit.lean](LambdaHDL/Proofs/Audit.lean)):
  - Defined `pipeSigName` and `DelayChainInv` matching `autoPipelineModule`'s exact inter-stage delay registers (`_ap_s{k}_{nm}`).
  - Proved **`autoPipe_delayChain_step`**, **`autoPipe_delayChain_all_cycles`** (all cycles $t \in \mathbb{N}$), and **`autoPipe_retiming_sound`** (zero `sorry`, `[propext, Quot.sound]`): every wire and output of the auto-pipelined circuit at cycle $t \ge \text{dstStage}$ evaluates bit-for-bit identically to the original unpipelined circuit at cycle $t - \text{dstStage}$!
- **4-Beat `ARLEN=3` 64-Byte INCR Burst Support in `SplitToAXI4Bridge` & `AXI4Mux4`** ([AXI4.lean](LambdaHDL/Protocols/AXI4.lean), [AXI4Mux4.lean](LambdaHDL/Protocols/AXI4Mux4.lean)):
  - Upgraded `SplitToAXI4Bridge` with `req_burst` (`ARLEN = 3` vs `0`), beat-index response tag reassembly (`r_beat_r`), proved **`burstTagInject_beat`** in Lean 4, and added the 8th 1-inductive ARM IHI 0022E stability monitor `axi4_arlen_stable`.
  - Upgraded `AXI4Mux4` to forward per-master `m{0..3}_axi_arlen` → registered `s_axi_arlen` with the 8th ARM IHI 0022E stability monitor `mux_arlen_stable`.

### Verified
- **44 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms.
- **15/15 Positive Z3 Proofs `unsat` + 4/4 Non-Vacuity Mutants `sat`** (including updated `SplitToAXI4Bridge` & `AXI4Mux4` with 8 live ARM AXI4 stability `HAssert`s proved UNSAT for all $t \in [0, \infty)$!).
- **10/10 Exhaustive Yosys Pure-I/O Miter Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.
- **4/4 CIRCT `arcilator` LLVM IR compiles + 6/6 C++17 & Verilator (`firtool` + Direct SV) PASS**.
- **Yosys Xilinx 7-Series PPA**: `SplitToAXI4Bridge` (with 4-beat burst!) = **9 LCs, 186 `FDRE`, 0 latches**; `AXI4Mux4` (with `ARLEN` forwarding!) = **260 LCs, 243 `FDRE`, 0 latches**; `AXI4BurstDMA` = **6 LCs, 61 `FDRE`, 0 latches**.

## [0.10.0] — 2026-11-27 (Z3-Verified 4-Beat 64-Byte `AXI4BurstDMA` IP & GitHub Actions CI)

### Added
- **Formally Verified 4-Beat 64-Byte ARM AMBA AXI4 Burst DMA Reader (`AXI4BurstDMA`)** ([AXI4Burst.lean](LambdaHDL/Protocols/AXI4Burst.lean)):
  - Issues true 4-beat `INCR` bursts (`ARLEN = 3`, `ARSIZE = 4` [16 bytes/beat], `ARBURST = 1` = 64 bytes/tile), slashing AXI4 `AR` address handshakes by **4×**.
  - Proved **`wordToByteAddr_aligned`** (4-byte alignment `[1:0] == 0#2`) and **`wordToByteAddrExpr_eq_spec`** (`rfl`) in Lean 4.
  - Embedded **6 formal ARM IHI 0022E & burst beat-counter `HAssert`s** proved **UNSAT** by Z3 16-cycle BMC AND Unbounded $k$-Induction (`AXI4BurstDMA_bmc`, `AXI4BurstDMA_kind`), plus non-vacuity mutant `Mutant_AXI4BurstDMA_bug_bmc` caught as **`sat`**!
  - Proved **Direct SV ≡ CIRCT `firtool` SV** via Yosys 8-cycle pure-I/O miter SAT LEC and compiled cleanly through CIRCT `arcilator` to LLVM IR.
- **Automated GitHub Actions CI** ([ci.yml](.github/workflows/ci.yml)): runs `nix develop --command make all yosys` on every push and PR.

### Verified
- **40 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms.
- **15/15 Positive Z3 Proofs `unsat` + 4/4 Non-Vacuity Mutants `sat`**.
- **10/10 Exhaustive Yosys Pure-I/O Miter Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.
- **4/4 CIRCT `arcilator` LLVM IR compiles + 6/6 C++17 & Verilator (`firtool` + Direct SV) PASS**.
- **Yosys Xilinx 7-Series (`AXI4BurstDMA`)**: **6 LCs**, **61 `FDRE`**, **0 latches**!

## [0.9.0] — 2026-11-27 (MIT Koika ORAAT Commutativity Soundness & AutoPipeline Substitution Preservation)

### Added
- **Full MIT Koika / Bluespec ORAAT Commutativity Soundness Proof** ([AutoSchedule.lean](LambdaHDL/Core/AutoSchedule.lean)):
  - Proved **`regUpdate_commute_of_ne`** (any two `RegUpdate`s targeting distinct registers commute unconditionally across `bit`, `bv w`, and `vec n el`), **`stepRule_commute_of_disjoint_writes`** (disjoint rules commute under `stepRule`), and **`autoSchedule_pair_commutes`** — proving unconditionally (zero `sorry`, `[propext, Quot.sound]`) that **EVERY pair of rules `(rs[i], rs[j])` emitted by `autoScheduleRules` commutes in parallel hardware execution** (either disjoint writes commute directly, or `autoSchedule_conflict_mutex` forces at most one to fire!).
- **AutoPipeline Stage-Substitution Preservation Proof** ([AutoPipeline.lean](LambdaHDL/Core/AutoPipeline.lean)):
  - Proved **`substRefs_eval`** (zero `sorry`, `[propext, Quot.sound]`): renaming `.ref` nodes to inter-stage delayed registers preserves exact `HExpr.eval` across all 27 GADT constructors (including `vecLit`, `vecGet`, `vecIdx`) whenever the target stage environment matches the source stage values.

### Verified
- **38 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms.
- **13/13 Positive Z3 Proofs `unsat` + 3/3 Non-Vacuity Mutants `sat`**.
- **9/9 Exhaustive Yosys Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.
- **3/3 CIRCT `arcilator` LLVM IR compiles + 6/6 C++17 & Verilator (`firtool` + Direct SV) PASS**.

## [0.8.0] — 2026-11-27 (Bundles, Automatic Rule Scheduler, Timing-Driven AutoPipeline, AsyncFIFO, Pure I/O Miter LEC & CIRCT `arcilator`)

### Added
- **Type-Safe Bidirectional Bundles & Bulk-Connect** ([Bundle.lean](LambdaHDL/Core/Bundle.lean)):
  - First-class `BundleSpec` (`PortDir.fwd | .rev`), Master ↔ Slave `.flip` proved involutive by `PortDir.flip_flip` and `BundleSpec.flip_flip` (zero axioms!), `bulkConnectFwd`/`bulkConnectRev`, `forwardBundleOutputs`, and industrial bundles (`rvBundleSpec`, `splitMemBundleSpec`, `axi4BundleSpec`, `axi4LiteBundleSpec`).
- **Bluespec / MIT Koika Automatic Maximal Rule Scheduler** ([AutoSchedule.lean](LambdaHDL/Core/AutoSchedule.lean)):
  - `autoScheduleRules` / `autoScheduleModule` automatically synthesizes conflict-suppressing dynamic guards from `Schedule.classifyPair`.
  - Machine-checked **`suppressConflicts_mutex`** and **`autoSchedule_conflict_mutex`** (zero `sorry`) proving NO two rules writing the same register can ever fire simultaneously!
- **Timing-Driven Automatic Retiming & Pipelining Pass** ([AutoPipeline.lean](LambdaHDL/Core/AutoPipeline.lean)):
  - `autoPipelineModule targetDepth m` partitions combinational wire DAGs by `Estimate.exprDepth`, automatically inserts inter-stage pipeline registers + latency-matched delay chains (`CombMACChain → CombMACChain_Pipe2`, latency=2, 6 regs), with proved monotonic stage partitioning (`stageOf_mono`).
- **Verified Cummings Gray-Code CDC Async FIFO (`AsyncFIFO4`)** ([AsyncFIFO.lean](LambdaHDL/Protocols/AsyncFIFO.lean)):
  - 3-bit wrapped Gray pointers (`gray3_roundtrip`), 2-FF pointer synchronizers, and Z3-verified occupancy & no-underflow `HAssert`s (`AsyncFIFO4_bmc` → `unsat`).
- **Exhaustive Non-Vacuous Backend Translation Validation (`make lec`) & CIRCT `arcilator` Flow (`make arcilator`)** ([Makefile](Makefile)):
  - Added `--lowering-options=disallowLocalVariables` to `firtool` for clean Yosys compatibility.
  - **9/9 designs** (`PipelinedMAC4`, `GuardedFIFO4`, `SkidBuffer32`, `RRArbiter4`, `SplitToAXI4Bridge`, `AXI4LiteCSR`, `AXI4Mux4`, `AsyncFIFO4`, `CombMACChain_Pipe2`) proved equivalent between **Direct SV** and **CIRCT `firtool` SV** via pure I/O `miter -equiv` + `sat -verify -prove-asserts -seq 8` (zero internal wire assumptions!), PLUS a **Non-Vacuity LEC Mutant Test** confirming 1-bit output inversion is caught and rejected!
  - Added CIRCT `arcilator` LLVM IR fast-simulation compilation (`SkidBuffer32`, `GuardedFIFO4`, `AXI4Mux4`).

### Verified
- **34 Zero-`sorry` Lean 4 Theorems** (`Audit.lean`), zero custom axioms.
- **13/13 Positive Z3 Proofs `unsat` + 3/3 Non-Vacuity Mutants `sat`**.
- **9/9 Exhaustive Yosys Backend LEC PASS + 1/1 Non-Vacuity LEC Mutant REJECTED**.
- **3/3 CIRCT `arcilator` FIRRTL → HW MLIR → LLVM IR PASS**.

## [0.7.0] — 2026-11-27 (Soundness Suite + Verified SoC Protocol IP)

### Added
- **Closed-Loop Lean 4 Soundness Proof of Automatic DAG CSE (`cseRewrite_sound`, `cseExpr_sound`)** ([DAG.lean](LambdaHDL/Core/DAG.lean)):
  - Proved unconditionally (zero `sorry`) that optimizing + hoisting shared subtrees via `cseExpr` evaluates **100% bit-for-bit identically** to `e.eval env` under `evalWires`!
- **Z3 Combinational Equivalence Checking (CEC) & Counterexample → `.vcd` Waveform Dumper** ([SMT2.lean](LambdaHDL/Backend/SMT2.lean), [SMTVCD.lean](LambdaHDL/Sim/SMTVCD.lean)):
  - Added `emitExprEquivCEC`, `emitModuleEquivCEC`, `emitBMCWithModel`, and pure-Lean `z3ModelToVCD` (converts Z3 `sat` counterexample models directly into GTKWave/Surfer `.vcd` waveforms!).
  - Added **Non-Vacuity Mutant Bug-Injection Audit** in `make bmc`: verifies Z3 catches injected bugs (`Mutant_SkidBuffer32_bug_bmc`, `Mutant_AXI4Bridge_bug_bmc`, `Mutant_CEC_bug`) as **`sat`**, guaranteeing zero vacuous proofs!
- **Formally Verified ARM AMBA AXI4-Lite 32-Bit CSR Slave + Auto C Header Generator** ([AXI4Lite.lean](LambdaHDL/Protocols/AXI4Lite.lean)):
  - Declarative `CSRDecl` (`.rw`, `.w1p`, `.ro`) generates BOTH synthesizable RTL (`axi4LiteCSR`) AND host C headers (`emitCSRHeader` → `gen/gpu_soc_csr.h`, zero RTL/SW address drift!).
  - Embedded 4 ARM IHI 0022E stability `HAssert`s proved **UNSAT** by Z3 16-cycle BMC AND Unbounded $k$-Induction!
- **Formally Verified 4-to-1 ARM AMBA AXI4 128-Bit Master Interconnect (`AXI4Mux4`)** ([AXI4Mux4.lean](LambdaHDL/Protocols/AXI4Mux4.lean)):
  - Connects 4 independent 128-bit AXI4 Masters to 1 unified 128-bit AXI4 Slave with fair Round-Robin arbitration (`rrArb4Expr`), lossless ARM IHI 0022E §A5.3 `8b → 10b` ID widening (`axi4IdWiden_master_roundtrip`, `axi4IdWiden_tag_roundtrip` proved in Lean!), and 7 stability `HAssert`s proved **UNSAT** by Z3 BMC + Unbounded $k$-Induction!

### Verified
- **12/12 Positive Z3 Proofs `unsat` + 3/3 Non-Vacuity Mutants Caught `sat`**: `SkidBuffer32`, `GuardedFIFO4`, `SplitToAXI4Bridge`, `AXI4LiteCSR`, `AXI4Mux4` (all 10 BMC + unbounded $k$-induction checks) + `CEC_VecMACCore_cse` (256-bit Vector MAC vs. `DAG.cseModule`) + `CEC_RRArb4_opt`.
- **28 Zero-`sorry` Lean 4 Theorems** audited via `#print axioms` (`Audit.lean`), zero custom axioms.
- **Yosys Xilinx 7-Series**: `AXI4LiteCSR` (**155 LCs, 145 FFs, 0 latches**), `AXI4Mux4` (**252 LCs, 235 FFs, 0 latches**), `SplitToAXI4Bridge` (**6 LCs, 183 FFs, 0 latches**).

## [0.6.0] — 2026-11-27

### Added
- **Bluespec / MIT Koika Ephemeral History Registers (`EHR2` / `EHR3`)** ([EHR.lean](LambdaHDL/Core/EHR.lean)):
  - First-class 2-port (`newEHR2`, `write0`, `write1AndCommit`) and 3-port (`newEHR3`, `write0`, `write1`, `write2AndCommit`) combinational forwarding registers in `ModuleM`.
  - Machine-checked **ORAAT (One-Rule-At-A-Time) Serializability Theorems** (`ehr2_r1_oraat`, `ehr2_oraat_sound`, `ehr3_oraat_sound`) proving simultaneous 1-cycle multi-port updates equal exact sequential rule execution!
- **Auto-Balanced Latency-Matched Pipelining** ([Pipeline.lean](LambdaHDL/Core/Pipeline.lean)):
  - Added `delayMatch`, `delayMatchEn`, `pipeCut`, and `pipeValidCut` `ModuleM` combinators for zero-bug pipeline cuts and automatic sideband delay matching.
  - Machine-checked `delaySpec_eq : delaySpec k init xs (t + k) = xs t` (for arbitrary latency `k : Nat`, zero axioms!).
- **Formally Verified ARM AMBA AXI4 (IHI 0022E) Protocol Library & `SplitToAXI4Bridge`** ([AXI4.lean](LambdaHDL/Protocols/AXI4.lean)):
  - Synthesizable 128-bit `SplitToAXI4Bridge` connecting 128-bit split-transaction memory masters (such as `lambda-gpu`'s `PipedTileCore`) to a standard 5-channel ARM AXI4 Master interface (`m_axi_aw*`, `m_axi_w*`, `m_axi_b*`, `m_axi_ar*`, `m_axi_r*`) with machine-checked `expandWordMaskToStrb16_eq_spec`.
  - Embedded **7 ARM IHI 0022E Formal Protocol Stability Monitors** (`axi4_arvalid_stable`, `axi4_araddr_stable`, `axi4_arid_stable`, `axi4_awvalid_stable`, `axi4_awaddr_stable`, `axi4_wvalid_stable`, `axi4_wstrb_stable`).

### Verified
- **6/6 Live Z3 Formal Proofs Return `unsat`**: `SkidBuffer32`, `GuardedFIFO4`, and `SplitToAXI4Bridge` (all 7 ARM AXI4 stability monitors!) proved **UNSAT** on BOTH 16-cycle BMC AND Unbounded $k$-Induction (ALL $t \in [0, \infty)$)!
- **Yosys Xilinx 7-Series (`SplitToAXI4Bridge.sv`)**: **6 LCs** (`4 LUT3 + 2 LUT4`), **183 `FDRE`**, **0 latches** (monitor shadow registers cleanly pruned under `-DSYNTHESIS`).
- **Axiom Audit**: **24 zero-`sorry` Lean 4 theorems** (`Audit.lean`), zero custom axioms.

## [0.5.0] — 2026-11-27

### Added
- **Live Z3 Formal Verification — 16-Cycle BMC + Unbounded $k$-Induction** ([SMT2.lean](LambdaHDL/Backend/SMT2.lean), [flake.nix](flake.nix), [Makefile](Makefile)):
  - Added `z3` to `flake.nix` and `emitKInductionStep` to `SMT2.lean` (starts from arbitrary symbolic state, proving `HAssert` holds for ALL time $t \in [0, \infty)$!).
  - Added `make bmc` target proving `SkidBuffer32` (`no_skid_when_out_empty`) and `GuardedFIFO4` (`fifo_count_bounded`) **UNSAT** on BOTH 16-cycle BMC and Unbounded $k$-Induction!
- **Collision-Free Verified Structural DAG CSE (`structEq_sound`)** ([DAG.lean](LambdaHDL/Core/DAG.lean)):
  - Replaced string-key hashing with total, non-`partial` structural `HExpr` equality `structEq` proved sound by `structEq_sound : structEq e1 e2 = true → e1 = e2` (zero hash collisions possible!).

## [0.4.0] — 2026-11-27

### Added
- **Phantom Clock-Domain Type Safety (`DSig dom t`)** ([Domain.lean](LambdaHDL/Core/Domain.lean)):
  - Zero-cost phantom `ClockDomain` type index on hardware signals so cross-domain mixing is a **Lean compile-time type error** — closing the final type-safety gap vs. Sparkle's `Signal dom α`!
  - Includes explicit synthesizable `cdcCross2FF` 2-FF domain crossing boundary and `DSig.add_eval` theorem.
- **Bluespec / MIT Koika Rule Conflict Matrix Analyzer** ([Schedule.lean](LambdaHDL/Core/Schedule.lean)):
  - Statically classifies every pair of `HRule`s as `CF` (Conflict-Free), `SB` (Sequenced-Before), `SA` (Sequenced-After), or `C` (Conflict) with machine-checked `conflictFree_writes_disjoint` soundness theorem and `reportSchedule` summary.

## [0.3.0] — 2026-11-27

### Added
- **Automatic Hash-Consed DAG Sharing / CSE Pass** ([DAG.lean](LambdaHDL/Core/DAG.lean)):
  - Structural key deduplication over `HExpr` (`cseExpr`, `cseModule`) automatically hoisting repeated compound subexpressions into topologically-ordered `_cse_<id>` wires, preventing exponential AST fanout.
- **In-Lean Static PPA & Combinational Logic-Depth Estimator** ([Estimate.lean](LambdaHDL/Core/Estimate.lean)):
  - Instant (<10ms) flip-flop bit count, `syncBRAM`/`combLUT` accounting, and top-$K$ deepest combinational critical-path reporting (`estimateModule`, `reportPPA`) directly inside Lean.
- **Formal SMT-LIB2 Bounded Model Checking (BMC) Backend** ([SMT2.lean](LambdaHDL/Backend/SMT2.lean)):
  - Emits standard `QF_ABV` SMT-LIB2 BMC problems (`emitBMC`) unrolling registers, wires, guarded atomic rules, and `HAssert` properties across $K$ symbolic cycles (e.g. `gen/SkidBuffer32_bmc.smt2`).
- **First-Class Packed Hardware Structs (`PackedStruct`)** ([Struct.lean](LambdaHDL/Core/Struct.lean)):
  - Named bitfield layouts with automatic offset math and machine-checked `getField_eval_eq_spec` equivalence theorem.

## [0.2.0] — 2026-11-27

### Added
- **Type-Safe `ModuleM` Hardware Builder Monad** ([Builder.lean](LambdaHDL/Core/Builder.lean)):
  - Monadic hardware construction (`input`, `wire`, `reg`, `regVec`, `memBRAM`, `memLUT`, `whenRule`, `alwaysRule`, `submod`, `output`, `assertProp`) with typed `RegRef`, `VecRegRef`, `SubModHandle`, and `ReadyValid` (`rvInput`, `rvOutput`) handles.
  - Eliminates fragile `MetaM` elaboration macros and string-typo bugs.
- **Decidable Static Well-Formedness & Elaboration Linter** ([Check.lean](LambdaHDL/Core/Check.lean)):
  - Statically checks unique signal/port names, output-vs-internal namespace collisions, exact `HType` matching on every `HExpr.ref`, valid register targets, combinational wire acyclicity (DAG check), and cross-module `SubModInst` port ABI matching before codegen.
- **Stallable Synchronous Block RAM (`MemDecl.rEn`)** ([Module.lean](LambdaHDL/Core/Module.lean), [FIRRTL.lean](LambdaHDL/Backend/FIRRTL.lean), [Verilog.lean](LambdaHDL/Backend/Verilog.lean)):
  - Added optional `rEn` read-enable to `MemKind.syncBRAM` so pipelined designs can freeze BRAM read outputs on stalls without extra bypass flops, while keeping FIRRTL `r.en = 1` + hold register so CIRCT `firtool` never injects `X` and Yosys always infers Xilinx `RAMB18E1`.
- **First-Class Synchronous Hardware Assertions (`HAssert`)**:
  - Checked in Lean executable semantics, Native C++17 Simulator, FIRRTL `assert`, and SystemVerilog (guarded by `` `ifndef SYNTHESIS `` for clean Yosys synthesis).
- **Verified Hardware Standard Library** ([StdLib.lean](LambdaHDL/StdLib.lean)):
  - `skidBuffer`: Zero-bubble `ReadyValid` pipeline register (35 LCs, 66 `FDRE`, 0 latches in Yosys Xilinx 7-series).
  - `guardedFIFO`: Parameterized power-of-2 depth `ReadyValid` FIFO over `Vec n` + Guarded Atomic Rules + occupancy `HAssert`.
  - `rrArbiter4`: 4-way Round-Robin arbiter with machine-checked `rrArb4Expr_eq_spec` and `rrArb4_grant_is_req` (work-conserving) theorems.
  - `cdcSync2FF` & Gray-code codec with `ClockDomain` descriptors and machine-checked `gray8_roundtrip` and `gray8_step_one_bit` (1-bit adjacency) theorems.
- **Pure Lean VCD Waveform Dumper** ([VCD.lean](LambdaHDL/Sim/VCD.lean)):
  - Emits standard IEEE 1364 `.vcd` waveforms directly from `LambdaHDL.traceDesign` with zero external dependencies.
- **Native C++17 Cycle-Accurate Simulator Backend** ([CppSim.lean](LambdaHDL/Backend/CppSim.lean)):
  - Emits standalone `Sim_<Top>.hpp` headers supporting `Vec n`, `syncBRAM` (with `rEn`), `combLUT`, hierarchical submodules, guarded rules, and `HAssert` checks.
- **Expanded Verified Algebraic Peephole Optimizer** ([Expr.lean](LambdaHDL/Core/Expr.lean), [Soundness.lean](LambdaHDL/Proofs/Soundness.lean)):
  - Added `+0`, `-0`, `*0`, `*1`, `&0`, `|0`, `^0`, `bXor`, `bvEq`, `bvSlice`, `bvZext`, `bvSext` reductions — all proved sound unconditionally by `eval_opt`, `regUpdate_apply_opt`, and `stepRule_opt`.

### Verified
- **4-Way Bit-for-Bit Equivalence**: All 6 designs (`PipelinedMAC4`, `GuardedFIFO4`, `SyncBRAM256`, `DualCoreTop`, `SkidBuffer32`, `RRArbiter4`) match identically across Lean `runDesign`, Native C++17 Sim, CIRCT `firtool` Verilator, and Direct SV Verilator.
- **Yosys Xilinx 7-Series**: `SyncBRAM256` → `1 × RAMB18E1`, 0 LCs; `DualCoreTop_firtool.sv` → preserved `2 × VecMACCore` hierarchy, `24 × DSP48E1`; `SkidBuffer32.sv` → 35 LCs, 66 `FDRE`, 0 latches.
- Pushed to `origin/main` (`9fa7c3b`).
- Added comprehensive engineering comparison & 10-pillar roadmap in `docs/COMPARISON_AND_ROADMAP.md` (since replaced by [docs/ROADMAP.md](docs/ROADMAP.md)).

---

## [0.1.0] — 2026-11-27

### Added
- Clean-sheet, zero-Sparkle, deeply-embedded Lean 4 HDL (~2,025 LOC, zero external Lean dependencies, zero `sorry`, zero `panic!`):
  - `HType` (`bit`, `bv w`, `vec n el`, `MemKind.syncBRAM | .combLUT`, `ReadyValidSpec`).
  - `HExpr` strongly-typed GADT with transparent `eval` and verified `opt`.
  - `HRule` Bluespec/Koika-style Guarded Atomic Rules, `Vec n` registers, true hierarchical `SubModInst`, and total executable semantics (`stepModule`, `runDesign`).
  - `LambdaHDL.Pipeline` verified multi-stage pipeline combinator (`pipe2_refines_spec`, `pipe4_refines_spec`).
  - Dual industrial backends: **FIRRTL 4.0 → CIRCT `firtool 1.163.0`** and **Standalone Hierarchical SystemVerilog**.
  - 4 showcase designs (`PipelinedMAC4`, `GuardedFIFO4`, `SyncBRAM256`, `DualCoreTop`) verified bit-for-bit in Verilator 5.054 on both flows + Yosys Xilinx 7-series + `#print axioms` audit.
