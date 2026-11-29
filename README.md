# lambda-hdl

A hardware description language embedded in Lean 4, with an executable reference semantics,
machine-checked proofs about some of its compiler passes, and backends to SystemVerilog, FIRRTL,
C++ simulation and SMT-LIB2.

It is a research prototype. The sections below say what is proved, what is only checked, and what
is neither, so you can decide how much to trust a given result.

## What it is

- **Deep embedding.** Designs are Lean values: `HExpr` (typed expressions), `HRule` (guarded atomic
  rules, Bluespec/Koika style), `HModule`, `HDesign` (hierarchy). A builder monad (`ModuleM`,
  `RuleM`) is the usual way to write them. There is no `MetaM` scraping of Lean terms.
- **Reference semantics.** `stepModule` / `runDesign` in `Core/Module.lean` define one clock cycle.
  Everything else (proofs, the differential tests, the Lean-side regressions) is relative to it.
- **Backends.** Direct SystemVerilog, FIRRTL 4 (compiled with CIRCT `firtool`), a C++17
  simulator with arbitrary-width integers, SMT-LIB2 (BMC, k-induction, CHC for Z3 Spacer,
  trace-equivalence checks), VCD, and SDC/XDC constraints.
- **Library.** Skid buffers, guarded FIFOs, a round-robin arbiter, a dual-clock Gray-code FIFO,
  AXI4 / AXI4-Lite / AXI4-Stream blocks, UART TX, SPI master, a direct-mapped write-through cache,
  Xilinx UltraScale+ primitive wrappers (URAM288, RAMB36E2, DSP48E2, an HBM AXI port).

## Trust model

The emitters are **not** proved correct. A Lean proof about a design is a proof about the Lean
semantics; whether the emitted Verilog behaves the same is established by testing and by
equivalence checking between artifacts, not by proof. Concretely:

| Claim | How it is established | Limits |
|---|---|---|
| A compiler pass preserves behaviour | Lean theorem, kernel-checked | Only for the fragment in the theorem's hypotheses (see below) |
| Emitted SV / FIRRTL / C++ / SMT2 match the Lean semantics | `make difftest`: every backend is simulated cycle by cycle against `stepModule` on the shipped designs, targeted cases and seeded random designs; `make regress` pins each fixed backend bug | Testing, not proof |
| Direct SV ≡ firtool SV | `make lec`: unbounded sequential equivalence (Yosys miter → AIGER → ABC `dprove`/`pdr`), reset forced in cycle 0 then all inputs free; the dual-clock FIFO with clocks as free inputs | All-zero power-up state assumed; one design is checked with `equiv_induct` instead |
| Synthesized netlist ≡ RTL | `make pnr` / `make bitstream` (ECP5) and `make asic` (sky130): the same unbounded check against the cell models | Uses Yosys's cell models (ECP5) or Liberty functions (sky130); sky130 is additionally simulated with the real cell models |
| A design satisfies its assertions | `make bmc`: Z3 BMC, k-induction, Spacer, covers, plus mutants that must fail | Several k-induction properties are one-cycle handshake monitors, not functional specs |

Every check is fail-closed: a missing file, a tool error, an unexpected solver answer, or a mutant
that is *not* caught makes the target fail.

## What is proved in Lean

`make audit` checks every listed theorem depends only on `propext`, `Classical.choice` and
`Quot.sound` (no `sorry`, no `native_decide`, no `bv_decide`). The main results and their scope:

- `eval_opt`, `stepModule_opt_eq`, `runModule_opt_eq`: the expression optimizer preserves
  semantics. Top module only; submodules are stepped unoptimized.
- `stepModule_dce_eq`: dead-wire elimination preserves outputs and next state, including memories.
  Assumes no submodules and a topologically sorted wire list.
- `cseExpr_sound`, `cseWireDecl_sound`, `cseOutList_sound`, `stepModule_cseOutputs_eq`:
  common-subexpression elimination is sound for expressions, single wires and output lists.
  There is no theorem for the whole-module `cseModule` pass.
- `autoSchedule_conflict_mutex`, `stepModule_autoSchedule_perm_eq`: the scheduler never fires two
  rules that write the same register, and the order of the rules it keeps does not matter.
  Nothing yet proves the schedule is maximal or relates it to one-rule-at-a-time execution.
- `autoPipe*_retiming_sound`: AutoPipeline delay chains (free-running and elastic) compute the
  right values, given hypotheses about how the stage registers shift; those hypotheses are not yet
  derived from the generated module.
- Smaller facts: Gray-code round trips and one-bit adjacency, AXI ID widening round trips, EHR
  one-rule-at-a-time soundness, rule commutation for disjoint writes, the round-robin arbiter's
  grant property, typed-submodule port checks.

What the Lean semantics does **not** model: the reset input (a run starts from the declared reset
values, but asserting reset during a run has no effect in `stepModule`), blackbox behaviour
(outputs read as zero), and multiple clocks in the pass theorems
(`stepModuleDomain` exists, but no pass theorem is stated over it). Proofs about the cache and
the dual-clock FIFO are SMT k-induction proofs over the emitted SMT2, not Lean theorems.

## Running it

Everything runs inside the Nix dev shell.

```bash
nix develop
make all          # build, audit, generate, firtool, C++ sim, Verilator, Z3, LEC, arcilator,
                  # backend regressions, difftest, Xilinx primitive checks
make pnr          # ECP5 synthesis, gate-level LEC, nextpnr place & route
make bitstream    # ULX3S (ECP5-85F) bitstream for the demo SoC
make ai_loop      # verified PPA sweep: candidates must pass LEC against the Lean reference
make yosys        # Xilinx 7-series synthesis reports
make tt           # Tiny Tapeout project tree in tt/ (cocotb test against the Lean trace)
nix develop .#asic --command make asic   # sky130 hardening with LibreLane: GDS, DRC, LVS, STA
DIFFTEST_N=300 make difftest             # deeper random differential run
```

## Flows

- **FPGA (Lattice ECP5).** `make pnr` reports post-route Fmax per design; `make bitstream`
  produces `gen/ULX3SDemoSoC.bit` (cache + UART + self-test) for the ULX3S-85F.
- **FPGA (Xilinx).** `make yosys` synthesizes for 7-series; `make xilinx` checks the UltraScale+
  primitive wrappers against Yosys's cell library, maps them with `synth_xilinx -family xcup`,
  co-simulates URAM288 against a stub model and lints the generated XDC. The XDC and the HBM
  port list have not been run through Vivado.
- **ASIC (sky130 / Tiny Tapeout).** `tt_um_lambdahdl_uart_fifo` (FIFO + UART TX) is a 1x1 Tiny
  Tapeout project. `make asic` runs synthesis, place and route, DRC, LVS and STA, and checks the
  post-route netlist against the RTL. The design has not been submitted to a shuttle.
- **AI-driven search.** `scripts/eval_design.py` evaluates a candidate SystemVerilog file: unbounded
  RTL equivalence against the Lean-emitted reference, synthesis, gate-level equivalence and
  multi-seed place and route, as JSON. Z3 properties are proved on the reference and carry over to
  a candidate only through that equivalence. `scripts/ppa_search.py` runs a sweep and checks that
  injected mutants (inverted valid, X-driven data, a UART frame one bit short) are rejected.

## Layout

- `LambdaHDL/Core/` — types, expressions, modules and semantics, builder DSL, static checker,
  scheduler, pipeliner, DCE/CSE, refinement.
- `LambdaHDL/Backend/` — Verilog, FIRRTL, C++ simulator, SMT2, XDC emitters.
- `LambdaHDL/Protocols/`, `LambdaHDL/Examples/` — the IP library and example designs, including
  backend regressions (`Examples/Regressions.lean`).
- `LambdaHDL/Proofs/` — soundness proofs and the axiom audit.
- `LambdaHDL/DiffTest/` — random and directed design generators for `make difftest`.
- `scripts/` — `lec.py`, `difftest.py`, the AI-loop evaluator, the ASIC flow.
- `tt/` — the Tiny Tapeout project tree.

## Known limitations and next steps

See [docs/ROADMAP.md](docs/ROADMAP.md).
