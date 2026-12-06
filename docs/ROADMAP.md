# Status and roadmap

This file lists known gaps, roughly in priority order. It replaces the older
`COMPARISON_AND_ROADMAP.md`, which described v0.2 and overstated several results.

## Verification gaps

1. **Emitters are tested, not proved.** `make difftest` and `make regress` compare every backend
   against `stepModule`, and `make lec` proves the two SystemVerilog outputs equivalent, but none of
   this is a proof that an emitter preserves semantics. The real fix is a semantics for the
   emitted Verilog subset (or a netlist IR) in Lean and a proof that `Verilog.emitDesign` preserves
   `stepModule`. Until then, difftest coverage is the main defence.
2. **The Lean semantics ignores the reset input, blackboxes and, in the pass theorems, multiple
   clocks.** Extending `stepModule` with an explicit reset input and stating the pass theorems over
   `stepModuleDomain` would let those theorems cover real designs.
3. **Pass theorems with narrow scope.** Closed in v0.18: `runDesign_opt_eq` (`HDesign.opt`),
   `stepModule_dce_eq` with submodules and `TopSorted` derived from `checkModule` acceptance
   (`checkModule_topSorted`), `stepModule_cseModule_eq` for the whole `cseModule` pass, and
   `autoSchedule_fires_iff` / `autoSchedule_oraat` for the scheduler. What remains:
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
5. **Weak SMT properties.** Several k-induction proofs (the AXI handshake monitors, `ContractWrap`)
   hold in one step without the induction hypothesis. They are sound but say little; they need
   functional specifications, and every assertion antecedent should have a cover.

   **Now covered (v0.18 hardening).** `Examples/AXIFunctional.lean` adds port-level reference
   monitors, proved by BMC + 1-induction as `<Design>_func_{bmc,kind}.smt2`:
   - `AXI4LiteCSR`: RW/W1P registers equal a reference register file, one B per committed
     write, one R per accepted read, and RDATA is the reference value (write-then-read).
   - `AXI4Mux4`, `AXI4Crossbar2x2`: forwarded AR/AW/W carry the accepted request with ID
     `{master, tag}`; for a symbolic ID, requests issued = requests owed by the slave(s) + those
     in the request registers, and no master sees a response without an outstanding request.
     This found a real bug: the crossbar dropped slave 1's R/B beat when both slaves answered the
     same master in one cycle (fixed with slave-0 priority).
   - `AXISWidthUp32to64`: each output beat is `{second, first}` input beat, none dropped.
   - `SplitToAXI4Bridge`: AR/AW/W match the accepted request (address, ID, length, data,
     strobes, WLAST on beat 4 of a burst).
   - `ContractWrap` is a real assume-guarantee example: the parent's `max_addr_bounded` needs
     the child's interface guarantee (`Mutant_ContractWrap_noguarantee_comp_kind` is `sat`).

   `scripts/check_induction.py` (run by `make bmc`) re-checks every `*_kind` proof with the
   induction hypotheses removed and lists the one-step ones; it fails if a proof declared
   inductive is one-step. The legacy stability-monitor proofs (`SplitToAXI4Bridge_kind`,
   `AXI4LiteCSR_kind`, `AXI4Mux4_kind`, `AXISWidthUp32to64_kind`, `AXI4Crossbar2x2_kind`) are
   still reported as one-step; the functional proofs subsume them. Every positive property
   proof now has at least one `HCover` that must be `sat` (`gen/covers.list`), and each new
   property has a mutant that must be caught. Remaining gaps: the AXI slave behaviour is an
   assumption (answers only outstanding IDs), WSTRB is ignored by the CSR block and its spec,
   and same-ID response ordering across crossbar slaves is not checked.
6. **LEC assumptions.** `scripts/lec.py` assumes an all-zero power-up state. Designs with
   intentionally non-zero power-up values need explicit init handling.
7. **Hierarchical SMT2.** The hierarchical emitters order child instances as whole units, so a
   design that feeds an instance's output back into its own input (legal at port level) is refused.

8. **Support analysis is flat and per signal.** `Support.noninterference` covers modules without
   memories or submodules. Extending it to `combLUT` reads and child instances needs the settle
   loop of `stepModule` in the proof (a closed set is kept by every round, so the argument
   carries over, at the price of also requiring agreement on internal slots). Per-bit supports
   would need a bit-level dependency function for every `HExpr` operator.

## Architecture discovery

The goal is a general hardware discovery framework. Give it an executable behavior,
interface and timing requirements, and a target FPGA or ASIC technology. It should
return implementations with checked contracts and measured area, latency and
throughput, so the engineer can choose among the tradeoffs.

The current `lambda-hdl explore --egraph` mode finds equivalent Boolean expressions,
checks each against the original Lean expression and measures the emitted circuits.
[Runnable selector example](../examples/explore/Select.lean)

The [research guide](RESEARCH.md) maps each paper and mathematical technique to an
experiment, baseline and success criterion. The [routed workbench](https://unbalancedparentheses.github.io/lambda-hdl/route/)
already compares the reference and synthesis finalists from the mux study at a fixed
Nangate45 floorplan using extracted timing. The study author supplies the wiring choices.

### Delivery sequence

| Milestone | State | Evidence required |
| --- | --- | --- |
| Route verified mux finalists | Implemented for the Nangate45 study | Replay the CLI run and inspect routed DEF, SPEF, timing path and constraints. |
| Derive candidate crossbars | Planned | Generate legal permutations from the route contract, catch a miswire, and compare physically distinct trees with fixed pins. |
| Search stateful architectures | Planned | Run register and RAM FIFOs through the same study interface. Prove order, reset, backpressure and promised progress. Compose one FIFO with a controller. |
| Extend LambdaSat | Planned extensions | Replay explanations, validate conditional and inferred rules, and compare extraction and synthesis-guided policies under equal budgets. |
| Import RTL and automate refinement | Planned | Check the counter against an independent model, clarify a FIFO using a distinguishing trace, then evaluate on the LeanHardware benchmark. |
| Demonstrate transfer | Planned | Freeze rules and budgets after the crossbar and FIFO. Evaluate a previously unseen protocol controller and publish failures and routed results. |

The combinational and sequential milestones below specify the proof obligations.
Physical follow-ups include geometry-guided finalist selection, a reproducible UART
turnaround benchmark and incremental post-route ECO validation. [Experiment designs](RESEARCH.md#evidence-and-comparisons)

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
[Benchmark and measurements](https://github.com/unbalancedparentheses/lambda-hdl/pull/19)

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

## Flows

- Run the generated XDC and the HBM port list through Vivado; regenerate the HBM ports from the IP
  stub.
- Submit `tt/` to a Tiny Tapeout shuttle: own repository, author metadata, licence, and a green run
  of the official GDS, precheck and gate-level actions.
- The GitHub workflows (`ci.yml`, `asic.yml`) are new; expect the first runs to need tuning.
