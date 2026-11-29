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
