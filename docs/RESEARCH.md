# Hardware discovery research

See the [index of papers, tools, physical demonstrations and Plumb competitors](COMPARISONS.md).
A study asks which implementations meet a fixed behavior, interface and timing contract on a particular target. The [delivery roadmap](ROADMAP.md#architecture-discovery) tracks implementation. The experiments below describe how to decide whether a technique earns a place in the framework.

## Where each idea belongs

```text
requirements → executable Lean contract + environmental assumptions
                         │
             choose architecture, storage and schedule       LambdaHDL
                         │           ↑
             rewrite equivalent regions within it            LambdaSat + hardware lemmas
                         │           ↑
             check equality or transaction refinement        Lean
                         │           ↑
             emit RTL → map gates → route finalists          EDA tools
                                     └── measured costs guide both searches
```

Plumb supplies real pin, firmware and timing contracts. A CLI study may start at any applicable stage. An optional agent such as Claude can propose candidates, invariants or clarifying examples. Preserve the frozen contract, proposals, exact tool inputs and decisions so another engineer can replay the study offline. Generic equality algorithms belong in truth_research's LambdaSat. Implement new hardware research algorithms in our Lean libraries. The works below are references and experimental baselines.

| Research | Question for our implementation | Decisive experiment |
| --- | --- | --- |
| [egg](https://arxiv.org/abs/2004.03082), [lean-egg](https://goens.org/publications/rossel-popl-26/lean-egg.pdf), [egglog](https://github.com/egraphs-good/egglog) | Can extraction return a replayable proof, including side conditions derived after e-class merges? | Replay a valid certificate and reject an altered operand. Benchmark matching, rebuilding, extraction time and memory on the same input terms. |
| [Ruler](https://arxiv.org/abs/2108.10436) | Can we learn reusable identities from examples? | Group small terms by observed results, prove proposed identities for all supported inputs, then evaluate the frozen rules on held-out circuits. |
| [ROVER](https://arxiv.org/abs/2406.12421), [ASPEN](https://www.csl.cornell.edu/~zhiruz/pdfs/aspen-mlcad2025.pdf) | Does shared word-level extraction or synthesis-guided selection improve routed designs? | Compare hand designs, enumeration, fixed-cost extraction and guided search on identical budgets. Count shared nodes once and check that emission preserves sharing. |
| [LeanHardware](https://arxiv.org/html/2612.05355v1) | Can distinguishing traces clarify intent and help prove different architectures against an independent specification? | Freeze the FIFO's full-state simultaneous read/write behavior. Compare register and RAM implementations. Report cycle proofs, transaction proofs and bounded progress separately. |
| [Kôika](https://adam.chlipala.net/papers/KoikaPLDI20/KoikaPLDI20.pdf), [Kami](https://adam.chlipala.net/papers/KamiICFP17/KamiICFP17.pdf) | How do scheduled guarded rules and component contracts compose? | Prove one lowering pass against clocked transitions. Compose a FIFO with a consuming controller, discharging each component's assumptions about reset, readiness and progress. |
| [ElasticMiter](https://www.epfl.ch/labs/lap/wp-content/uploads/2026/03/ElakhrasMar25-ElasticMiter-Formally-Verified-Dataflow-Circuit-Rewrites-ASPLOS25.pdf) | Which observations survive a latency change? | Compare accepted and emitted transaction sequences under stalls. Prove a separate deadline under stated readiness assumptions. For external protocol pins, retain the exact edge windows. |
| [CktFormalizer](https://arxiv.org/abs/2605.07782), [AlphaEvolve](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/) | Which proposals does an agent find that enumeration misses? | Freeze the contract, give each policy the same synthesis and routing budget, publish rejected candidates, model costs and replayable winning designs. |
| [SPIRAL](https://www.spiral.net/hardware/multless.html) | Does arithmetic extraction compete with a specialist? | Use multiple constant products as one regression. Include factoring 45x with two additions and compare mapped results under the same fixed-width contract. |
| [OpenROAD AutoTuner](https://github.com/The-OpenROAD-Project/OpenROAD-flow-scripts/blob/master/docs/user/InstructionsForAutoTuner.md) | How much improvement comes from architecture and how much from tuning the flow? | Compare architectures at fixed settings first. In a second experiment allocate the same tuning budget to each finalist. |

## Mathematics to test on hardware

- **Permutation groups and Boolean algebra.** Derive legal selector and data permutations from a routing contract. On Plumb, include pin enables and dedicated connections when testing lane interchangeability. A symmetry can transport a proof even when fixed pin positions give two layouts different costs. Route physically distinct candidates.
- **Linear algebra over GF(2).** For each supported CRC polynomial and bit order, prove the update linear in the data and previous state before using basis vectors to establish equivalence. Account for a fixed seed or final XOR as an affine offset. Compare serial and parallel realizations under one streaming contract.
- **Composition.** Start with a theorem about connecting two ready/valid components and preserving their observable transactions. A categorical abstraction earns its place when a second design can reuse that theorem.
- **Geometry.** On equivalent crossbar trees compare a pre-route wirelength or congestion predictor with extracted critical-path delay under fixed pin and floorplan constraints. Measure how often it selects a good finalist on a held-out design. Sheaves, differential geometry and learned graph embeddings remain research questions pending a concrete predictor or rewrite and a budget-matched baseline.

## Evidence and comparisons

Keep a simple hand design, enumeration and guided search in each study. Record candidate lineage, tool versions, target library and corner, clocks, floorplan, pins, budgets and wall time. Report counterexamples separately from incomplete proofs and timeouts. Publish synthesis and routed area–timing frontiers, latency and initiation interval where meaningful, and power only with a stated activity model. Freeze the rules after the crossbar and FIFO, then try a held-out serial protocol controller.

For a LeanHardware replication, preserve the 329-design denominator and report elaboration/import, functional checks, cycle proofs and transaction proofs separately. Match the model budget and hidden-reference clarification protocol. Run human clarification as a separate experiment. A five-stage processor is a scaling study after the small cases. An imported counter first needs an independent transition check and a separate round-trip sequential equivalence check. Compiler proof and reset limitations are tracked in [verification gaps](ROADMAP.md#verification-gaps).

The [routed workbench](https://lambdaclass.github.io/lambda-hdl/route/) exposes the Nangate45 mux study. It compares extracted timing for the reference and distinct synthesis finalists. The [Sky130 ASIC flow](../scripts/asic/asic_flow.sh) separately runs the physical implementation and signoff checks. For comparison with FabFreely's reported UART demo, publish the RTL, node, machine, threads, tool versions, enabled checks and cold/warm timings. A post-route ECO experiment would modify a routed checkpoint and rerun equivalence, timing and physical checks. These remain open comparisons.

## Longer-horizon questions

| Direction | First evidence to collect |
| --- | --- |
| Verified RTL boundary | Give a restricted word-level RTL representation independent clocked semantics. Specify signed widths, simultaneous register updates, reset and memory collisions. Reject unsupported unknown values, blackboxes and clock domains. Prove guarded-rule lowering and emitted-subset semantics separately. Extend generated-pipeline correctness before targeting technology mapping. |
| Larger architecture space | Compare scheduling, resource sharing, memory banking and pipelining against enumeration. Test discrete optimization for schedules and evolutionary or Bayesian policies for expensive physical trials. Track feasible designs found per budget. |
| Stronger contracts | Prove a width-parametric component, then instantiate multiple widths. Extend dependency analysis through hierarchy and memories. For a controller, state the observer for an information-flow or constant-time claim. For clock crossings, record clock and synchronizer assumptions. |
| Additional domains | After the held-out protocol test, try a cache or ISA-refining processor and an arithmetic workload such as an NTT or a finite-field accelerator. Record FPGA utilization or routed ASIC timing alongside proof cost. |
| Discovery across levels | Treat mathematical specification, algorithm, architecture, behavioral HDL, RTL, mapped netlist and physical layout as decision points. Introduce a new IR when two studies need the same representation and a testable preservation theorem. |
