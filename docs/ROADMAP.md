# Status and roadmap

Open implementation and verification work is listed below. Shipped results are recorded in the [changelog](../CHANGELOG.md).

## Highest-leverage priorities

| Order | Deliverable | First acceptance test |
| --- | --- | --- |
| 1 | Clock/reset semantics and hierarchical domain bindings | Assert reset between active edges and instantiate a two-clock FIFO inside a parent whose clock names differ. Compare Lean and emitted RTL on the same edge trace. |
| 2 | Typed data and interfaces | Round-trip a tagged payload through packing and simulation. Instantiate the interface with and without a tag field and check the emitted port widths. |
| 3 | A flagship sequential refinement proof | Start with `DirectMappedCache16`. Relate the generated cache state to architectural memory, prove initialization and each step, then lift to finite traces with `Refinement.run_refines`. Cover eviction, refill, writes and reset. A dual-clock FIFO and pipelined RV32I core are follow-on studies. |
| 4 | Verified lowering for a core RTL subset | Give a small netlist IR independent clocked semantics. Prove that lowering supported `HModule` designs preserves observable outputs and next state. Document excluded constructs and validate emitted text separately. |
| 5 | Word-level discovery with proof replay | Discover the three constant products from the existing arithmetic study, replay the extracted derivation in Lean and measure shared RTL at the pinned corner. The crossbar and FIFO remain the tests of generality. |

## Verification gaps

1. **Emitters are tested, not proved.** `make difftest` and `make regress` compare every backend
   against `stepModule`, and `make lec` proves the two SystemVerilog outputs equivalent, but none of
   this is a proof that an emitter preserves semantics. The real fix is a semantics for the
   emitted Verilog subset (or a netlist IR) in Lean and a proof that `Verilog.emitDesign` preserves
   `stepModule`. Until then, difftest coverage is the main defence.
2. **The Lean semantics ignores the reset input, blackboxes and, in the pass theorems, multiple
   clocks.** Extending `stepModule` with an explicit reset input and stating the pass theorems over
   `stepModuleDomain` would let those theorems cover real designs.
3. **Pass theorems with narrow scope.**
   - `stepModule_cseModule_eq` needs the reserved `_cse_` prefix to be absent from wire names and
     from every signal read by the module. `cseModuleSafeB` checks this, but `checkModule` does
     not (it must accept the output of `cseModule`, which uses `_cse_` wires).
   - The scheduler ORAAT theorem assumes an order of the fired rules with no register
     read-after-write; nothing proves one exists or characterises when it does. The module-level
     version also assumes the cycle environment agrees with the registers on register names
     (true when no other signal shares a register's name, which `checkModule` enforces, but the
     link is not proved). Wires derived from registers are read at their start-of-cycle values.
   - The AutoPipeline proofs take the register-shift behaviour as hypotheses instead of deriving it
     from `autoPipelineModule` under `stepModule`.
4. **Cache and dual-clock FIFO correctness are SMT proofs, not Lean proofs.** `Refinement.run_refines`
   is a generic lemma that is not yet applied to `DirectMappedCache16`. Doing so needs a Lean
   simulation invariant relating the cache's tag/valid/data registers and controller state to
   architectural memory, proved against `stepModule` of the Builder-generated module with
   symbolic state; that is a separate project.
5. **Extend the AXI functional proofs.** Model the slave's outstanding-ID obligation,
   cover WSTRB in the CSR and its specification, and check same-ID response ordering
   across crossbar slaves. Retain reachability covers and mutant checks for new properties.
6. **LEC assumptions.** `scripts/lec.py` assumes an all-zero power-up state. Designs with
   intentionally non-zero power-up values need explicit init handling.
7. **Hierarchical SMT2.** The hierarchical emitters order child instances as whole units, so a
   design that feeds an instance's output back into its own input (legal at port level) is refused.

8. **Support analysis is flat and per signal.** `Support.noninterference` covers modules without
   memories or submodules. Extending it to `combLUT` reads and child instances needs the settle
   loop of `stepModule` in the proof (a closed set is kept by every round, so the argument
   carries over, at the price of also requiring agreement on internal slots). Per-bit supports
   would need a bit-level dependency function for every `HExpr` operator.

9. **Temporal assertions and progress.** Add a sequence layer over the current single-cycle
   `HAssert`, `HAssume` and `HCover` predicates. Start with “each accepted request receives a
   response within N cycles” and reject a controller that drops one request. Define sampling,
   reset cancellation and overlapping requests. For eventual response, state the environmental
   fairness assumption and prove progress over infinite executions. Track the supported LTL/SVA
   and SMT encodings separately from bounded monitor checks.

10. **Blackbox contracts.** Specify a primitive's sampled inputs, allowed outputs, state and
    latency. Check a parent against every behavior the contract permits. For a one-cycle RAM
    wrapper, require a cover that reaches a read and a negative test that produces a trace
    violating the parent's timing property when the primitive may respond a cycle late.
    Record the separate evidence that the target primitive meets the assumed contract.
11. **Unspecified values.** Exercise an unreset register and a same-address RAM collision with
    unspecified read data. Allow either bit value at the first observation. Check stability
    where the semantics requires it and prove that a valid output is independent of those
    choices. A mutant that leaks the initial bit onto a valid output must fail. Record how
    two-state simulation, four-state RTL simulation and symbolic checking model each case.

## Language and hardware modeling gaps

| Area | Change to the IR, semantics or backends | Acceptance test |
| --- | --- | --- |
| Clock and reset | Extend `ClockDomain` and register declarations with synchronous, asynchronous and absent reset, active polarity, edge choice and explicit clock enable. Model runtime reset and legal initial states of unreset registers. Give target-specific integrated clock-gating cells an enable/timing contract. | Check reset between edges, a disabled register, falling-edge capture and a gated clock. Compare observable behavior for every permitted initial state. Measure FPGA inference and ASIC area/timing. |
| Multi-clock hierarchy | Give `SubModInst` explicit child-to-parent clock/reset bindings. Thread them through the domain checker, CDC analysis, hierarchical stepping, SV, FIRRTL, CppSim and SMT. Preserve the primary-domain default for existing designs. | Instantiate a secondary-domain child and a multi-clock FIFO. Reject missing bindings and unsafe crossings. Exercise independent edges and specify simultaneous-edge semantics. |
| Aggregates and interfaces | Extend the current bit/bit-vector/vector representation with typed records, enums and tagged unions. Implement `PackedStruct.packFields` and prove field round-trips. Give `FSM` named states and replace string-prefix-only `BundleSpec` wiring with checked interface records. | Connect a ready/valid tagged payload. Reject swapped fields of distinct types and preserve field and enum names in traces. |
| Arithmetic and empty widths | Add type-level signed, unsigned and fixed-point conventions, widening multiply, division and remainder. Specify overflow, rounding and division by zero. Define when zero-width IDs and empty vectors can be erased at emission. | Cross-check signed boundary operands, full-width products and degenerate parameters across Lean, simulation and emitted RTL. |
| Guarded methods and scheduling | Represent cross-module guarded action/value methods, implicit readiness/enables, conflicts and ordering. Integrate the ordered access semantics of `EHR2` into the scheduler. | Schedule competing calls through two children and compare the generated circuit with the specified order. Reject an unschedulable conflict. |
| Memories | Extend single-domain, single-write memories to explicit depths, independent clocks, asymmetric port widths and true dual-port reads/writes (2R2W). Specify byte masks, out-of-range addresses, coincident writes and read-during-write modes (old, new or unspecified). | Exercise same-address collisions in each mode across Lean, SV, FIRRTL, CppSim and SMT. Instantiate a BRAM-backed async FIFO and inspect inferred primitives. |
| Pads | Represent bidirectional pads with sampled input, output data and output enable, including release and open-drain behavior. State external pull-up and contention assumptions at the boundary. | Release and reacquire an I2C line, then check QSPI turnaround and generated top-level inout wiring. |
| Pipelines | Add explicit stages and static checks for latency alignment, shared-resource conflicts and sideband timing. Connect generated registers to the existing AutoPipeline proof obligations. | Reject a one-cycle data/valid mismatch and overlapping use of a non-pipelined unit. Prove the correctly scheduled example across stalls. |

## Tooling, simulation and SoC generators

- **Debug waveforms.** Extend top-level VCD traces with internal wires, selected memory locations
  and recursive child scopes. Preserve enum and struct names. Add FST export or conversion and
  verify that a waveform viewer can find the failing child signal at the expected cycle.
- **Lean-native testbenches.** Provide clock stepping, reset, drive/sample, expectations, and
  reusable protocol drivers and monitors. Replay one backpressured transaction trace against
  Lean, CppSim and Verilator, and compare with a cocotb harness. Report the first differing cycle.
- **Register maps and buses.** Generate CSR RTL, documentation and C/Rust headers from one
  declaration. Check reset values, overlapping addresses, byte enables and write-one-to-clear
  behavior. Negotiate bus parameters at elaboration and diagnose incompatible endpoints.

## Peer projects and what to compare

| Projects | Comparison to run |
| --- | --- |
| [Sparkle](https://github.com/Verilean/sparkle), [Kami](https://github.com/mit-plv/kami), [Kôika](https://github.com/mit-plv/koika), [Cava](https://github.com/project-oak/silveroak) | Compare executable semantics, modular refinement, scheduling and lowering on a stateful example. Identify the source and target of each theorem and the trusted step to emitted RTL. |
| [Bluespec](https://github.com/B-Lang-org/bsc), [Chisel](https://www.chisel-lang.org/), [SpinalHDL](https://spinalhdl.github.io/SpinalDoc-RTD/) | Compare guarded method calls, typed bundles, reset/domain wiring, memory inference and register-map generation on a two-domain peripheral. |
| [Hardcaml](https://github.com/janestreet/hardcaml), [Clash](https://clash-lang.org/), [Amaranth](https://amaranth-lang.org/docs/amaranth/latest/) | Compare typed interfaces, clock/reset/enable handling, cycle testbenches and the work needed to debug a failing handshake. |
| [Spade](https://spade-lang.org/), [Filament](https://filamenthdl.com/) | Compare how a pipeline expresses latency and resource availability, and which scheduling errors are detected before simulation. |
| [LeanHardware](https://arxiv.org/abs/2612.05355v1), [ROVER](https://arxiv.org/abs/2406.12421), [ASPEN](https://www.csl.cornell.edu/~zhiruz/pdfs/aspen-mlcad2025.pdf) | Compare independent specifications and RTL import, word-level shared extraction, proof evidence and synthesis-guided selection. The [research guide](RESEARCH.md) defines the experiments and budgets. |

Use the [changelog](../CHANGELOG.md) and [trust model](../README.md#trust-model) for the
LambdaHDL baseline: differential simulation, sequential equivalence, induction and mutant
checks, the Lean axiom audit, and FPGA/ASIC flows. Record the target and assumptions for
each result. Tool support, a generated artifact and a physical board measurement are separate
claims.

## Architecture discovery

The goal is a general hardware discovery framework. Give it an executable behavior,
interface and timing requirements, and a target FPGA or ASIC technology. It should
return implementations with checked contracts and measured area, latency and
throughput, so the engineer can choose among the tradeoffs.

The [research guide](RESEARCH.md) maps the papers and mathematical techniques to
experiments. The [changelog](../CHANGELOG.md#unreleased) records the current CLI,
benchmarks and routed workbench.

### Delivery sequence

| Open milestone | Evidence required |
| --- | --- |
| Extend the four-input routing generator to Plumb | The [one-output generator](../examples/explore/Routing.lean) recovers the mux baseline at fixed pins. Next prove multiple outputs with shared decoding, output enables and dedicated connections against the chip routing contract. |
| Search stateful architectures | The synchronous FIFO study is underway. Complete its [proof and routing checks](#synchronous-fifo-study-in-progress), then use the same contract to evaluate RAM-backed storage and composition with a controller. |
| Extend LambdaSat | Replay explanations, validate conditional and inferred rules, and compare extraction and synthesis-guided policies under equal budgets. |
| Import RTL and automate refinement | Check the counter against an independent model, clarify a FIFO using a distinguishing trace, then evaluate on the LeanHardware benchmark. |
| Demonstrate transfer | Freeze the contract, rules and budgets before evaluating a held-out protocol controller. Compare a hand-designed baseline, enumeration and agent-guided search at equal synthesis and routing budgets. Publish routed tradeoffs, failures, ties, elapsed time, model cost and human intervention. |

The combinational and sequential milestones below specify the proof obligations.
Physical follow-ups include geometry-guided finalist selection, a reproducible UART
turnaround benchmark and incremental post-route ECO validation. [Experiment designs](RESEARCH.md#evidence-and-comparisons)

### Synchronous FIFO study in progress

The implementation underway defines a bounded queue with two policies for a push
and pop on the same edge while full. One policy accepts the incoming word as the
old head leaves. The other pops the head and makes the producer retry. The draft
includes shift-register and circular-buffer implementations, finite-trace refinement
declarations for both, a broken write-pointer wraparound variant, and trace export.
The shipped [enqueue control study](../examples/explore/Enqueue.lean) measures a
single combinational signal. The complete queue study has separate acceptance checks:

1. Build and audit both refinement theorems from a clean checkout. For both policies,
   check reset during operation, output stability under backpressure, and the order
   of accepted words. State the downstream readiness assumption for any progress claim.
2. Replay the trace that distinguishes the policies and a failing trace for the
   wraparound mutant. Show the expected and observed interface values on the first
   differing cycle in the workbench. Link each policy to a legal full-queue
   push/pop trace. Cover filling, stalling, pointer wraparound and reading the
   affected word. Repeat with an assumption that prevents filling the queue.
   Report a reachability witness, a proof of unreachability, or the exhausted
   search bound, as applicable.
3. Route both architectures at depths 4, 8 and 16, holding payload width, policy,
   pin placement and clock constraint fixed within each comparison. Publish cell
   area and extracted timing for each design, including ties and failed runs.
   Predeclare several clock targets and pin placements. Repeat each paired run
   and report where the area or timing ranking changes.
4. Estimate energy per delivered word for steady traffic and for bursts separated
   by idle intervals. Replay identical offered words and downstream stalls for
   each architecture under the same policy. Drain each queue and verify its output
   stream. Record the activity trace, power model and observation interval, include
   idle energy, and report total estimated energy, words delivered and throughput.

Use the registers, enables, muxes and synchronous reset exercised here as the first
target for the [verified lowering milestone](#highest-leverage-priorities). The
multi-clock hierarchy and cache refinement milestones have their own acceptance tests.

### Implementation ownership

Build the discovery stack in Lean 4. LambdaClass’s pinned
[LambdaSat library in truth_research](https://github.com/lambdaclass/truth_research)
is the sole upstream algorithm library for this work. Put reusable e-graph algorithms
and their proofs in LambdaSat. Put hardware semantics, rewrite lemmas, architecture
generators, specification tools and search policies in LambdaHDL. Implement each new
algorithm from its mathematical description in our own Lean code. egg, egglog,
lean-egg, ROVER, ASPEN and LeanHardware serve exclusively as research references
and comparison points. This excludes linking, wrapping, vendoring or porting their code.

The CLI can invoke the existing synthesis, equivalence and physical-design tools to
measure candidates. An optional LLM can propose a rule, schedule or invariant. Lean
checks the proof against the frozen specification before a candidate enters the
comparison. Record tool versions, library corner, assumptions and proposal budget
so a measured result can be replayed.

### First framework milestone

Build one study interface for combinational and stateful designs. A study supplies a
reference contract, legal architectural choices, proof obligations, a target and a
measurement budget. Candidate generators may enumerate schedules, propose state
machines or memory organizations, apply e-graph rewrites, or accept proposals from
an LLM. Run candidates through the same proof and measurement steps. Preserve a
replayable record of accepted designs, rejected proposals and measured tradeoffs.

Exercise the interface on different design decisions:

| Study | Choices to explore | Contract that constrains the choice |
| --- | --- | --- |
| Plumb pin crossbar | Mux trees, decoders, shared select signals | Every legal route selects the specified input on the required cycle. |
| FIFO | Registers or RAM, pointer and buffering schemes | Preserve accepted data in order across full, empty, reset and simultaneous transfers. |
| Serial protocol controller | State-machine encoding, counters, shared timers | Preserve pin values and edge windows across back-to-back frames. |
| Arithmetic datapath | Factoring, bit width, shared operators | Preserve the specified fixed-width result. |

Start with the crossbar and the FIFO to exercise both equality and stateful refinement.
Compare against a hand design and simple enumeration with identical tools and budgets.
Record proof coverage, synthesis calls, area and timing per study; route finalists under
the same constraints. Report where the search only reproduces the baseline.

### Combinational discovery milestones

1. **Replay an equality proof in LambdaSat.** Record rule names, substitutions,
   congruence steps and side-condition evidence. Build a Lean checker that composes
   registered lemmas. Replay a 32-bit word identity and reject a certificate with a
   changed operand. Benchmark matching, rebuilding and rule scheduling on identical
   rewrite workloads, reporting runtime, memory, graph size and stop reason.
   [egg](https://arxiv.org/abs/2004.03082) · [lean-egg](https://goens.org/publications/rossel-popl-26/lean-egg.pdf)
2. **Derive facts that justify conditional rewrites.** Add Lean-native relational
   rules and per-equivalence-class analyses, starting with known-zero bit masks.
   Prove that each derived fact holds for the represented values, including after
   merges. Exercise a truncation followed by zero extension with inputs on both
   sides of its validity condition. [egglog](https://github.com/egraphs-good/egglog)
3. **Discover a word-level datapath.** Prove fixed-width rules for shifts, addition,
   subtraction, extension and truncation. Use a shared directed acyclic graph for
   multiple outputs. Evaluate LambdaSat’s existing extraction algorithms first.
   Count a reused operator once in the area model and preserve its sharing through
   RTL emission. Check the extracted circuit against the original specification.
   An optimality claim must name the cost model and search space.
   [ROVER paper](https://arxiv.org/abs/2406.12421)
4. **Close the synthesis feedback loop.** Implement candidate selection and feedback
   in Lean. Compare enumeration, extraction with fixed costs, and selection informed
   by earlier synthesis runs. Give each policy the same budget of distinct circuits.
   Report the measured area–delay frontier and synthesis calls to reach the baseline.
   Record LLM proposals for offline replay when evaluating model-guided selection.
   [ASPEN paper](https://www.csl.cornell.edu/~zhiruz/pdfs/aspen-mlcad2025.pdf)

**Arithmetic regression benchmark.** Start from the three products `7x`, `19x` and
`31x` modulo 256. Discover the implementation from those expressions, replay its
proof, and compare it with the hand-written shift/add/subtract circuit. The measured
targets are mapped cell area 1126.7046 and estimated delay 702.98 ps with Yosys 0.71
at the SG13CMOS5L typical corner (1.20 V, 25 °C). Report ties and tradeoffs.
Freeze the rules and budgets before repeating on `5x` and `93x`.
[Benchmark and measurements](https://github.com/lambdaclass/lambda-hdl/pull/19)

### Specification and sequential discovery milestones

Implement specification clarification, refinement and proof replay in LambdaHDL.
Start with an executable contract shared by all candidates. Let an agent propose
state relations and inductive invariants, and have Lean check initialization,
step preservation and observable events. Track cycle-level equivalence separately
from transaction-level refinement, and state progress assumptions at each interface.
Use native LambdaHDL designs first. A future Lean importer can give existing RTL
the same contract.

1. **Use a serial and a parallel CRC update as a streaming datapath study.** Fix the
   polynomial, bit order and seed. Give both designs the same ready/valid interface and
   a word-level Lean specification. Prove that accepted words produce exactly one result
   each, in order, and that stalled outputs stay stable. State what reset does to an
   in-flight word. Under continuous output readiness, prove a cycle bound for producing
   each result. The existing trace theorem lifts a supplied single-step simulation over
   finite traces. The cycle bound needs its own progress argument. Compare latency,
   initiation interval and mapped area at the same library corner. An external waveform
   contract can additionally fix the exact cycles of observable pin edges.
   [Trace refinement](../LambdaHDL/Core/Refinement.lean)
2. **Validate one imported register against an independent Lean transition.** Start with
   an eight-bit rising-edge counter with synchronous reset taking priority over enable.
   On this example Yosys 0.71 (`read_verilog -sv; hierarchy; proc; write_json`) produced
   one `$dff`, one `$add` and two `$mux` cells, with no initializer. CIRCT 1.163.0
   (`circt-verilog`) produced a `seq.firreg` with reset and enable in combinational
   logic. Drive reset during a run as well as at startup. Specify the initial-state
   relation, two-state input contract and clock edge. Reject unsupported cells. Check
   the imported transition against the independent counter model and separately compare
   round-tripped RTL using sequential equivalence. Those checks cover different errors.
   [CIRCT Verilog frontend](https://circt.llvm.org/docs/Tools/circt-verilog/)
3. **Use distinguishing traces to clarify a study before search.** For example, execute
   two FIFO specifications that disagree on concurrent enqueue and dequeue when full.
   Save a shortest observed disagreement, the designer's choice and the resulting frozen
   specification alongside the study. Give every candidate the same specification and
   include a deliberately wrong implementation that the checker must reject.
   LeanHardware reported 260/329 cycle-level proofs and 303/329 transaction-level proofs.
   Its benchmark clarification oracle had access to hidden reference RTL. A comparison
   should report the oracle protocol, model budget, proof coverage and engineering
   intervention. [LeanHardware, Sections III–IV](https://arxiv.org/html/2612.05355v1)

## Evidence cockpit and tapeout scorecard

| Milestone | Evidence available | Next acceptance criterion |
| --- | --- | --- |
| Local cockpit | `lambda-hdl ui` reads the Sky130 signoff report, KLayout render, verification logs and exploration reports. | Preserve artifact links, target and measurement units. Track each run independently and surface skipped checks. Add cross-revision comparisons when evidence includes a common design and constraints. |
| Physical implementation | LibreLane, OpenROAD, Magic, Netgen and KLayout provide the existing backend. The cockpit presents their reports. | Reproduce a pinned layout with multi-corner timing, DRC, LVS, post-route LEC and gate simulation. Publish unresolved warnings along with pass counts. |
| Hardware evidence | AWS F2 cycle replay, FPGA bitstream generation and ASIC layout each have separate evidence. | Link the F2 harness and measured traces to a revision. For a fabricated chip record the shuttle submission, returned silicon and board measurements separately. |
| Tiny Tapeout | The generated `tt/` project and official GDS, precheck and gate-test jobs are in the repository. | Select a compatible shuttle and freeze revision, PDK, pinout and clock assumptions. Verify official prechecks on that revision before owner-approved submission. Record submission and fabrication status when available. |
| Discovery and core proofs | The [five priorities](#highest-leverage-priorities) cover reset/domain and interface modeling, sequential refinement, lowering and word-level equality saturation. | Reproduce the arithmetic baseline from proof-producing search with the same synthesis budget. Publish the checkable derivation and routed measurements. |

## Flows

- Run the generated XDC and the HBM port list through Vivado; regenerate the HBM ports from the IP
  stub.
- Submit `tt/` to a Tiny Tapeout shuttle: own repository, author metadata, licence, and a green run
  of the official GDS, precheck and gate-level actions.
