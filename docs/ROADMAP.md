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
3. **Pass theorems with narrow scope.**
   - `stepModule_opt_eq` covers the top module only; lift it to `HDesign.opt`.
   - `stepModule_dce_eq` assumes no submodules and a topologically sorted wire list; connect
     `TopSorted` to the Boolean checker in `Check.lean` and drop the submodule restriction.
   - No theorem for the whole-module `cseModule` pass.
   - The scheduler is proved conflict-free and order-independent, not maximal, and is not related
     to one-rule-at-a-time execution.
   - The AutoPipeline proofs take the register-shift behaviour as hypotheses instead of deriving it
     from `autoPipelineModule` under `stepModule`.
4. **Cache and dual-clock FIFO correctness are SMT proofs, not Lean proofs.** `Refinement.run_refines`
   is a generic lemma that is not yet applied to `DirectMappedCache16`.
5. **Weak SMT properties.** Several k-induction proofs (the AXI handshake monitors, `ContractWrap`)
   hold in one step without the induction hypothesis. They are sound but say little; they need
   functional specifications, and every assertion antecedent should have a cover.
6. **LEC assumptions.** `scripts/lec.py` assumes an all-zero power-up state. Designs with
   intentionally non-zero power-up values need explicit init handling.
7. **Hierarchical SMT2.** The hierarchical emitters order child instances as whole units, so a
   design that feeds an instance's output back into its own input (legal at port level) is refused.

## Flows

- Run the generated XDC and the HBM port list through Vivado; regenerate the HBM ports from the IP
  stub.
- Submit `tt/` to a Tiny Tapeout shuttle: own repository, author metadata, licence, and a green run
  of the official GDS, precheck and gate-level actions.
- The GitHub workflows (`ci.yml`, `asic.yml`) are new; expect the first runs to need tuning.
