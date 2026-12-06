# Hardware research and project index

The first three groups compare with LambdaHDL's language, proof and exploration layers. The physical flows demonstrate how to present evidence. The final group is the project list supplied for Plumb's Jane Street protocol-emulator comparison.

## Hardware languages and proofs

| Work | What to look at |
|---|---|
| [LeanHardware](https://arxiv.org/abs/2612.05355) | Clarifying intent with distinguishing examples, then checking cycle and transaction refinement of imported RTL. |
| [CktFormalizer](https://arxiv.org/abs/2605.07782) and [Sparkle](https://github.com/Verilean/sparkle) | Generating Lean hardware from natural language, comparing compilation, proofs and RTL simulation. |
| [CircuitProver](https://arxiv.org/abs/2607.27259) and [Rtl2lean](https://arxiv.org/abs/2607.16855) | Two entry points for existing designs: Chisel to Lean and SystemVerilog to Lean. |
| [Kôika](https://adam.chlipala.net/papers/KoikaPLDI20/KoikaPLDI20.pdf) and [Kami](https://adam.chlipala.net/papers/KamiICFP17/KamiICFP17.pdf) | Scheduled guarded rules, compiler preservation and modular refinement in Coq. |
| [Cava](https://github.com/project-oak/silveroak) | Hardware verification in Coq, including cryptographic components. |
| [Bluespec](https://github.com/B-Lang-org/bsc), [Chisel](https://www.chisel-lang.org/), [SpinalHDL](https://spinalhdl.github.io/SpinalDoc-RTD/master/) | Guarded methods, typed generators, interfaces and SoC construction. |
| [Hardcaml](https://github.com/janestreet/hardcaml), [Clash](https://clash-lang.org/), [Amaranth](https://amaranth-lang.org/) | Functional or embedded design and simulation ergonomics. |
| [Spade](https://spade-lang.org/), [Filament](https://filamenthdl.com/) | Pipeline syntax, timing and resource-use constraints. |
| [ElasticMiter](https://www.epfl.ch/labs/lap/wp-content/uploads/2026/03/ElakhrasMar25-ElasticMiter-Formally-Verified-Dataflow-Circuit-Rewrites-ASPLOS25.pdf) | Equivalence for elastic dataflow circuits whose outputs can arrive on different cycles. |

## Equality saturation, search and AI

| Work | Comparison or experiment |
|---|---|
| [LambdaSat in truth_research](https://github.com/lambdaclass/truth_research) | Our upstream Lean equality engine. |
| [egg](https://arxiv.org/abs/2004.03082), [egglog](https://github.com/egraphs-good/egglog), [lean-egg](https://goens.org/publications/rossel-popl-26/lean-egg.pdf) | Compare saturation, e-class reasoning, relational rules and proof reconstruction. |
| [ROVER](https://arxiv.org/abs/2406.12421) | Word-level datapath rewriting, sharing and externally checkable equivalence certificates. |
| [ASPEN](https://www.csl.cornell.edu/~zhiruz/pdfs/aspen-mlcad2025.pdf) | LLM-guided hardware rewrites with e-graphs and synthesis feedback. |
| [Ruler](https://arxiv.org/abs/2108.10436), [Herbie](https://herbie.uwplse.org/) | Discovering rewrite rules and optimizing expressions under a numerical accuracy objective. |
| [SPIRAL](https://www.spiral.net/hardware/multless.html) | Specialist baseline for shared constant arithmetic. |
| [AlphaEvolve](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/) | Model-proposed changes evaluated by external tools, including a hardware example. |
| [OpenROAD AutoTuner](https://github.com/The-OpenROAD-Project/OpenROAD-flow-scripts/blob/master/docs/user/InstructionsForAutoTuner.md) | Separate gains from a new architecture from gains due to physical-flow settings. |

The mathematical proposals included Boolean and modular algebra, permutation symmetry, GF(2) linearity, categorical composition, semirings, automata and refinement. Geometric deep learning, sheaves and differential geometry were exploratory suggestions. The [research guide](RESEARCH.md) gives testable experiments and ownership boundaries.

## Physical demonstrations and tools

- **FabFreely.** Jon Rose's privately developed RTL-to-GDS engines and IDE. The announcement supplied a nine-second Nangate45 UART run. Compare enabled checks, target, settings and machine before comparing runtimes. The shared material was a screenshot and announcement.
- **TritFlow.** Balanced-ternary HDL, three-voltage cells, physical design and post-layout SPICE on OpenSUSI TR-1um. Includes editable English and Japanese notebooks. [IEEE submission](https://github.com/sscs-ose/sscs-ose-code-a-chip.github.io/tree/main/ISSCC27/submitted_notebooks/TritFlow) · [Project](https://github.com/PenguinEino/tritflow) · [MPW circuit](https://github.com/PenguinEino/opensusi-tr10-balanced-ternary-logic) · [Interactive shared die](https://penguineino.github.io/tr1um_gds_viewer/?url=https%3A%2F%2Fraw.githubusercontent.com%2Fishi-kai%2FISHI-KAI_Multiple_Projects_OpenMPW_OpenSUSI-TR10-1_01%2Fmain%2Fsrc%2Ftr_1um_ishikai01.gds)
- **Code-a-Chip.** The other three selected ISSCC 2027 entries were GlitchScope, SPARX and a 3T gain-cell memory compiler. [Award list and notebooks](https://github.com/sscs-ose/sscs-ose-code-a-chip.github.io/blob/main/ISSCC27/README.md#list-of-selected-award-winners)
- **Downstream tools and platforms.** Slang, CIRCT/FIRRTL/firtool, Yosys/ABC, EQY, SymbiYosys, Z3/Spacer, Verilator, arcilator, cocotb, nextpnr/ecppack, Vivado, LibreLane, OpenROAD, KLayout, Magic, Netgen and ngspice. Targets discussed included Nangate45, Sky130, IHP SG13, OpenSUSI TR-1um, ECP5 and AWS F2. Tiny Tapeout supplies shuttle workflows. These are dependencies, references or targets according to the flow.
- **Additional engineering references.** SystemRDL and PeakRDL, SpinalHDL RegIf and Chisel Diplomacy for register maps and bus interfaces. Hardcaml Cyclesim and waveterm, Surfer, ChiselTest and cocotb for testbench and waveform ergonomics.
- **Benchmark ideas.** PicoRV32, Ibex, OpenTitan crypto, FIFOs and AXI controllers, timed protocol pins, NTT, Poseidon, finite-field arithmetic and polynomial evaluation. Plumb's blind-protocol trial discussion also cited sigrok and drand.

## Plumb competition snapshot

The earlier scan mentioned 117 public entries. The supplied December 4 list actually names 46 repositories. The groupings below preserve how closely they were examined in that scan. A listing alone establishes no proof, performance or tapeout claim.

### Looked at closely

- [josusanmartin/wirelingo](https://github.com/josusanmartin/wirelingo)
- [soundgod10-droid/protocol-emulator-asic](https://github.com/soundgod10-droid/protocol-emulator-asic)
- [MarcosAsh/protocol-emulator](https://github.com/MarcosAsh/protocol-emulator)
- [parthDOOM/escapement](https://github.com/parthDOOM/escapement)
- [mrnathanhumphrey-droid/protocol-emulator-asic](https://github.com/mrnathanhumphrey-droid/protocol-emulator-asic)
- [AKLN0401/Nuntius](https://github.com/AKLN0401/Nuntius)

### Also checked

- [SreeHarshaMS/tt-protocol-emulator](https://github.com/SreeHarshaMS/tt-protocol-emulator)
- [pfernandez35/protocol-emulator](https://github.com/pfernandez35/protocol-emulator)
- [larsnit/tick-protocol-emulator](https://github.com/larsnit/tick-protocol-emulator)
- [Joxtacy/tt-protocol-emulator](https://github.com/Joxtacy/tt-protocol-emulator)
- [Chanclon/protocol-emulator](https://github.com/Chanclon/protocol-emulator)
- [as5161/tt-polyglot](https://github.com/as5161/tt-polyglot)
- [Aloneinthemultiverse/tt-pea-protocol-emulator](https://github.com/Aloneinthemultiverse/tt-pea-protocol-emulator)

### Found in search

- [2AMLogic/sg13cmos5l-protocol-emulator](https://github.com/2AMLogic/sg13cmos5l-protocol-emulator)
- [abhictrl/protocol-emulator-asic](https://github.com/abhictrl/protocol-emulator-asic)
- [Aravinth-k246/ttihp-protocol-emulator](https://github.com/Aravinth-k246/ttihp-protocol-emulator)
- [Aryan1Pokhriyal/jane-street-asic-protocol-emulator](https://github.com/Aryan1Pokhriyal/jane-street-asic-protocol-emulator)
- [aykutaslantas/tt-protocol-emulator](https://github.com/aykutaslantas/tt-protocol-emulator)
- [BigPond63/protocol-emulator-asic](https://github.com/BigPond63/protocol-emulator-asic)
- [bruhmastir/tt-flexpio](https://github.com/bruhmastir/tt-flexpio)
- [Chandru-crypted/bit-putt-putt](https://github.com/Chandru-crypted/bit-putt-putt)
- [Davis-Lester/Protocol-Emulator-ASIC](https://github.com/Davis-Lester/Protocol-Emulator-ASIC)
- [deekshithakarnati/tt_um_deekshithakarnati_riscv](https://github.com/deekshithakarnati/tt_um_deekshithakarnati_riscv)
- [deepsn458/elec422_protocol_emulator](https://github.com/deepsn458/elec422_protocol_emulator)
- [devanandanj/protocol-emulator-asic](https://github.com/devanandanj/protocol-emulator-asic)
- [Devankjain10/custom-protocol-emulator-asic](https://github.com/Devankjain10/custom-protocol-emulator-asic)
- [Digant08/tt-protocol-emulator](https://github.com/Digant08/tt-protocol-emulator)
- [Edoouuard/protocol-emulator-ASIC](https://github.com/Edoouuard/protocol-emulator-ASIC)
- [Gaurav-Jan-gir/Protocol_Emulator_ASIC](https://github.com/Gaurav-Jan-gir/Protocol_Emulator_ASIC)
- [harjag-21/jane-street-comp](https://github.com/harjag-21/jane-street-comp)
- [hotchillispice/badman-emulator-asic](https://github.com/hotchillispice/badman-emulator-asic)
- [jeddfadhley/protocol-emulator-asic](https://github.com/jeddfadhley/protocol-emulator-asic)
- [Kanishk234/protocol-emulator-asic](https://github.com/Kanishk234/protocol-emulator-asic)
- [KG-khangelani/protocol-emulator-asic](https://github.com/KG-khangelani/protocol-emulator-asic)
- [muchmirul/protocol-emulator-asic-submission-progress](https://github.com/muchmirul/protocol-emulator-asic-submission-progress)
- [Parthiv191/JS-ASIC](https://github.com/Parthiv191/JS-ASIC)
- [Rishadd/protocol_emulator](https://github.com/Rishadd/protocol_emulator)
- [Saiikishen/MultiProtocol_Emulator](https://github.com/Saiikishen/MultiProtocol_Emulator)
- [Sarkar22/pe-asic](https://github.com/Sarkar22/pe-asic)
- [shadow30812/tt-pex-jsc](https://github.com/shadow30812/tt-pex-jsc)
- [Shubham-Gotawade/tt-protocol-emulator](https://github.com/Shubham-Gotawade/tt-protocol-emulator)
- [skwuwu/Janestreet_ASIC_challenge](https://github.com/skwuwu/Janestreet_ASIC_challenge)
- [Sundsturm/Protocol-Emulator-ASIC-Project-2026](https://github.com/Sundsturm/Protocol-Emulator-ASIC-Project-2026)
- [supreetgulavani/jane_street_protocol_emulator_asic_competition](https://github.com/supreetgulavani/jane_street_protocol_emulator_asic_competition)
- [Tyler913/polyglot-protocol-emulator-jane-street-asic-competition](https://github.com/Tyler913/polyglot-protocol-emulator-jane-street-asic-competition)
- [vrajeshkumar1/ProtocolEmulatorASIC](https://github.com/vrajeshkumar1/ProtocolEmulatorASIC)
