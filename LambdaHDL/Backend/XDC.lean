import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Backend.Verilog

/-!
# Xilinx Vivado XDC Timing-Constraint Emitter (`LambdaHDL.Backend.XDC`)

Extends the basic `Verilog.emitXDCConstraints` (single period, clock groups, `ASYNC_REG`) with a
CDC-structure-aware emitter `emitXDCTiming`:

1. `create_clock` **per clock domain** with its own period (`TimingConfig.periodsPs`).
2. **CDC synchronizers derived from the IR, not from register names**: for every
   `cdcSyncRule` (`cdcAllowed`) update targeting a `cdcSyncReg`, the source domains are the
   domains of the signals the update reads. Registers fed from another domain are *first-stage
   capture* flops; later stages (fed from the same domain) only get `ASYNC_REG`.
3. `CDCStyle.maxDelay` (default, Xilinx XPM-CDC style, safe for Gray-coded multi-bit buses):
   `set_max_delay -datapath_only <src period>` from the source clock to each first-stage flop
   plus `set_bus_skew` from the IR-derived source register/port objects (never `[get_clocks ...]`,
   which Vivado rejects with `CRITICAL WARNING [Constraints 18-611]`) for multi-bit captures.
   `set_clock_groups -asynchronous` is emitted only for domain pairs with **no** synchronized
   crossing, because Vivado gives clock groups / false paths precedence over `set_max_delay`
   (they would silently erase the bound).
   Completeness relies on `Check.checkCDC`: every cross-domain read goes through a
   `cdcSyncRule` into `cdcSyncReg`s, so these constraints cover every inter-domain path.
4. `CDCStyle.asyncGroups`: classic `set_clock_groups -asynchronous` over all domains plus
   explicit `set_false_path` to first-stage flops (only appropriate for single-bit syncs).
5. Optional `set_input_delay` / `set_output_delay` (`-min`/`-max`) on every data port, relative
   to the clock of the port's **declared domain** (`PortDecl.domain` / `OutAssign.domain`).

`scripts/check_xdc.py` lints the result fail-closed (known commands/flags, balanced brackets,
every referenced clock created, every referenced port present in the generated `.sv`, and no
clock objects passed to `set_bus_skew`). Cell patterns assume Vivado's default `<reg>_reg[<bit>]`
flop naming, verified against Vivado 2025.2 on UltraScale+ (VU47P).
-/

namespace LambdaHDL.Backend.XDC

open LambdaHDL

/-- CDC constraint style. -/
inductive CDCStyle where
  | maxDelay
  | asyncGroups
  deriving Repr, DecidableEq

/-- Timing configuration (all times in picoseconds to avoid floating point). -/
structure TimingConfig where
  defaultPeriodPs : Nat := 10000
  /-- Per-domain period override: `(domainName, periodPs)`. -/
  periodsPs       : List (String × Nat) := []
  cdcStyle        : CDCStyle := .maxDelay
  /-- `(min, max)` input delay applied to every data input (relative to its domain clock). -/
  inputDelayPs    : Option (Nat × Nat) := none
  /-- `(min, max)` output delay applied to every output (relative to its domain clock). -/
  outputDelayPs   : Option (Nat × Nat) := none
  /-- Ports excluded from I/O delay constraints (e.g. asynchronous / quasi-static pins). -/
  ioExclude       : List String := []

/-- Picoseconds rendered as nanoseconds with 3 decimals (`2500` -> `"2.500"`). -/
def psToNs (ps : Nat) : String :=
  let f := toString (ps % 1000)
  s!"{ps / 1000}.{"".pushn '0' (3 - f.length)}{f}"

def TimingConfig.periodOf (cfg : TimingConfig) (domName : String) : Nat :=
  (cfg.periodsPs.lookup domName).getD cfg.defaultPeriodPs

/-- Declared clock domain *name* of a signal in `m` (falls back to the primary domain). -/
def signalDomain (m : HModule) (n : String) : String :=
  let tbl : List (String × String) :=
    m.inputs.map (fun p => (p.name, p.domain)) ++ m.regs.map (fun r => (r.name, r.domain)) ++
    m.wires.map (fun w => (w.name, w.domain)) ++
    m.mems.flatMap (fun mem => (mem.name ++ "_rdata", mem.domain) ::
      mem.extraReads.map (fun rp => (s!"{mem.name}_{rp.suffix}_rdata", mem.domain)))
  (m.findDomain ((tbl.lookup n).getD m.domain.name)).name

/-- One CDC synchronizer register capture extracted from the IR. -/
structure SyncCapture where
  reg      : String
  width    : Nat
  dstDom   : String
  /-- Source domains read by the capturing update (empty = later synchronizer stage). -/
  srcDoms  : List String
  /-- Direct signal names referenced by the capturing update (for resolving source cells). -/
  srcRefs  : List String
  deriving Repr

/-- Resolve signal references transitively through combinational wires to the underlying
    sequential cells (registers / memories) and input ports belonging to `dom`. -/
def resolveDomSources (m : HModule) (dom : String) (refs : List String) :
    List String × List (String × HType) :=
  let rec go (fuel : Nat) (todo : List String) (seen : List String)
      (regs : List String) (ports : List (String × HType)) :
      List String × List (String × HType) :=
    match fuel, todo with
    | 0, _ | _, [] => (regs.eraseDups, ports.eraseDups)
    | fuel + 1, n :: rest =>
      if seen.contains n then go fuel rest seen regs ports
      else
        let seen' := n :: seen
        if let some w := m.wires.find? (·.name == n) then
          if (m.findDomain w.domain).name == dom then
            go fuel (w.expr.freeRefs.map Prod.fst ++ rest) seen' regs ports
          else
            go fuel rest seen' regs ports
        else if let some r := m.regs.find? (·.name == n) then
          if (m.findDomain r.domain).name == dom then
            go fuel rest seen' (regs ++ [r.name]) ports
          else
            go fuel rest seen' regs ports
        else if let some mem := m.mems.find? (fun mem =>
            n == mem.name ++ "_rdata" ||
            mem.extraReads.any (fun rp => n == s!"{mem.name}_{rp.suffix}_rdata")) then
          if (m.findDomain mem.domain).name == dom then
            go fuel rest seen' (regs ++ [mem.name]) ports
          else
            go fuel rest seen' regs ports
        else if let some p := m.inputs.find? (·.name == n) then
          if (m.findDomain p.domain).name == dom then
            go fuel rest seen' regs (ports ++ [(p.name, p.ty)])
          else
            go fuel rest seen' regs ports
        else
          go fuel rest seen' regs ports
  go (m.wires.length + refs.length + 16) refs [] [] []

/-- All `cdcSyncReg` captures performed by `cdcSyncRule`s, with their source domains. -/
def syncCaptures (m : HModule) : List SyncCapture :=
  (m.rules.filter (·.cdcAllowed)).flatMap fun r =>
    let dst := (m.findDomain r.domain).name
    r.updates.filterMap fun u =>
      match m.regs.find? (·.name == u.targetName) with
      | some rd =>
        if rd.cdcSync then
          let refs := (u.freeRefs.map Prod.fst).eraseDups
          let srcs := ((refs.map fun n => signalDomain m n).filter (· != dst)).eraseDups
          some { reg := rd.name, width := rd.ty.width, dstDom := dst, srcDoms := srcs, srcRefs := refs }
        else none
      | none => none

/-- Vivado flop-cell query for one or more LambdaHDL registers (default `<r>_reg[...]` naming). -/
def regsCells (rs : List String) : String :=
  let clauses := rs.flatMap fun r =>
    let n := Verilog.svIdent r
    [s!"NAME =~ \"*/{n}_reg*\"", s!"NAME =~ \"{n}_reg*\""]
  s!"[get_cells -hierarchical -filter \{{String.intercalate " || " clauses}}]"

/-- Vivado flop-cell query for LambdaHDL register `r` (default `<r>_reg[...]` naming). -/
def regCells (r : String) : String := regsCells [r]

/-- Vivado port query for a LambdaHDL port of type `ty` (flattened `Vec` ports use `_i`). -/
def portQuery (name : String) : HType → String
  | .bit      => s!"[get_ports \{{name}}]"
  | .bv w     => if w ≤ 1 then s!"[get_ports \{{name}}]" else s!"[get_ports \{{name}[*]}]"
  | .vec _ _  => s!"[get_ports \{{name}_*}]"

/-- Emit CDC-aware Vivado `.xdc` timing constraints for `m` (see module docs). -/
def emitXDCTiming (m : HModule) (cfg : TimingConfig := {}) : String := Id.run do
  let doms := m.allDomains
  let clkOf (dn : String) : String := (m.findDomain dn).clkName
  let mut ls : Array String := #[
    s!"# Auto-generated by LambdaHDL XDC timing emitter for {m.name}",
    s!"# CDC style: {match cfg.cdcStyle with
      | .maxDelay => "maxDelay (set_max_delay -datapath_only + set_bus_skew)"
      | .asyncGroups => "asyncGroups (set_clock_groups -asynchronous + set_false_path)"}", "", "# --- Primary clocks (one per domain) ---"]
  for d in doms do
    ls := ls.push s!"create_clock -name {d.clkName} -period {psToNs (cfg.periodOf d.name)} [get_ports \{{d.clkName}}]"
  let caps := syncCaptures m
  -- ASYNC_REG on every synchronizer stage (all `cdcSyncReg`s)
  let syncRegs := m.regs.filter (·.cdcSync)
  if !syncRegs.isEmpty then
    ls := ls.push "" |>.push "# --- CDC synchronizer flops (cdcSyncReg): ASYNC_REG on every stage ---"
  for r in syncRegs do
    ls := ls.push s!"set_property ASYNC_REG TRUE {regCells r.name}"
  -- Crossing pairs (unordered) that have explicit synchronizers
  let crossPairs : List (String × String) := caps.flatMap fun c => c.srcDoms.map fun s => (s, c.dstDom)
  let hasCross (a b : String) : Bool := crossPairs.any fun (s, d) => (s == a && d == b) || (s == b && d == a)
  if !caps.isEmpty then
    ls := ls.push "" |>.push "# --- First-stage CDC capture paths (derived from cdcSyncRule source domains) ---"
  for c in caps do
    for s in c.srcDoms do
      match cfg.cdcStyle with
      | .maxDelay =>
        let srcP := cfg.periodOf s
        let skew := min srcP (cfg.periodOf c.dstDom)
        ls := ls.push s!"set_max_delay -datapath_only -from [get_clocks \{{clkOf s}}] -to {regCells c.reg} {psToNs srcP}"
        if c.width > 1 then
          -- Vivado `set_bus_skew -from` only accepts cell/pin/port objects (Constraints 18-611).
          let (srcRegs, srcPorts) := resolveDomSources m s c.srcRefs
          if !srcRegs.isEmpty then
            ls := ls.push s!"set_bus_skew -from {regsCells srcRegs} -to {regCells c.reg} {psToNs skew}"
          else if let [(pn, pt)] := srcPorts then
            ls := ls.push s!"set_bus_skew -from {portQuery (Verilog.svIdent pn) pt} -to {regCells c.reg} {psToNs skew}"
          else if !srcPorts.isEmpty then
            let pClauses := srcPorts.map fun (pn, _) => s!"NAME =~ \"{Verilog.svIdent pn}*\""
            ls := ls.push s!"set_bus_skew -from [get_ports -filter \{{String.intercalate " || " pClauses}}] -to {regCells c.reg} {psToNs skew}"
          else
            ls := ls.push s!"set_bus_skew -from [all_registers -clock {clkOf s}] -to {regCells c.reg} {psToNs skew}"
      | .asyncGroups =>
        ls := ls.push s!"set_false_path -from [get_clocks \{{clkOf s}}] -to {regCells c.reg}"
  -- Asynchronous clock groups
  if doms.length > 1 then
    ls := ls.push "" |>.push "# --- Asynchronous clock relationships ---"
    match cfg.cdcStyle with
    | .asyncGroups =>
      let groups := doms.map fun d => s!"-group [get_clocks \{{d.clkName}}]"
      ls := ls.push s!"set_clock_groups -asynchronous {String.intercalate " " groups}"
    | .maxDelay =>
      ls := ls.push "# (pairs with synchronized crossings are bounded by set_max_delay above;"
      ls := ls.push "#  clock groups would take precedence and erase those bounds)"
      for (a, i) in doms.zipIdx do
        for b in doms.drop (i + 1) do
          if !hasCross a.name b.name then
            ls := ls.push s!"set_clock_groups -asynchronous -group [get_clocks \{{a.clkName}}] -group [get_clocks \{{b.clkName}}]"
  -- I/O delays from port domain metadata
  if let some (mn, mx) := cfg.inputDelayPs then
    ls := ls.push "" |>.push "# --- Input delays (relative to each port's declared domain clock) ---"
    for p in m.inputs do
      if !cfg.ioExclude.contains p.name then
        let q := portQuery (Verilog.svIdent p.name) p.ty
        ls := ls.push s!"set_input_delay -clock [get_clocks \{{clkOf p.domain}}] -max {psToNs mx} {q}"
        ls := ls.push s!"set_input_delay -clock [get_clocks \{{clkOf p.domain}}] -min {psToNs mn} {q}"
  if let some (mn, mx) := cfg.outputDelayPs then
    ls := ls.push "" |>.push "# --- Output delays (relative to each port's declared domain clock) ---"
    for o in m.outputs do
      if !cfg.ioExclude.contains o.name then
        let q := portQuery (Verilog.svIdent o.name) o.ty
        ls := ls.push s!"set_output_delay -clock [get_clocks \{{clkOf o.domain}}] -max {psToNs mx} {q}"
        ls := ls.push s!"set_output_delay -clock [get_clocks \{{clkOf o.domain}}] -min {psToNs mn} {q}"
  String.intercalate "\n" ls.toList ++ "\n"

end LambdaHDL.Backend.XDC
