import Std.Data.HashMap
import Std.Data.HashSet
import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Keywords

/-!
# Static Well-Formedness & Elaboration Linter (`LambdaHDL.Core.Check`)

Decidable compile-time checker for `HModule` and `HDesign` that catches
hardware bugs BEFORE emitting FIRRTL/SystemVerilog/C++:
1. Duplicate declaration names across inputs, regs, wires, mems, submods, outputs
2. Undefined or type-mismatched `HExpr.ref` references anywhere in wires, rules, mems, asserts, outputs
3. Invalid `RegUpdate` targets (must reference a declared `RegDecl` of matching type)
4. Combinational wire cycles (verifies wire graph is strictly acyclic!)
5. Submodule hierarchy mismatches (child module exists, input/output port names & types match exactly!)

Because `checkModule` / `checkDesign` are pure Lean functions, you can verify
`theorem myDesign_wf : checkDesign myDesign = .ok () := by decide` right in Lean!
-/

namespace LambdaHDL.Check

open LambdaHDL

private def findDup (names : List String) : Option String :=
  let rec go (seen : List String) : List String → Option String
    | [] => none
    | n :: ns => if seen.contains n then some n else go (n :: seen) ns
  go [] names

/-- Collect all `(name, HType)` symbols declared in a module's scope. -/
def moduleSymbolTable (m : HModule) : List (String × HType) :=
  let inSyms   := m.inputs.map fun p => (p.name, p.ty)
  let regSyms  := m.regs.map fun r => (r.name, r.ty)
  let wireSyms := m.wires.map fun w => (w.name, w.ty)
  let memSyms  := m.mems.flatMap fun mem =>
    (mem.name ++ "_rdata", .bv mem.dataWidth) ::
      (mem.extraReads.map fun rp => (s!"{mem.name}_{rp.suffix}_rdata", .bv mem.dataWidth))
  let subSyms  := m.submods.flatMap fun sub =>
    sub.outPorts.map fun op => (sub.instName ++ "_" ++ op.name, op.ty)
  let bbSyms   := m.blackboxes.flatMap fun bb =>
    bb.outPorts.map fun op => (bb.instName ++ "_" ++ op.name, op.ty)
  inSyms ++ regSyms ++ wireSyms ++ memSyms ++ subSyms ++ bbSyms

/-- Collect the declared clock domain of every signal in a multi-clock module. -/
def moduleDomainTable (m : HModule) : List (String × String) :=
  let inDoms   := m.inputs.map fun p => (p.name, p.domain)
  let regDoms  := m.regs.map fun r => (r.name, r.domain)
  let wireDoms := m.wires.map fun w => (w.name, w.domain)
  let memDoms  := m.mems.flatMap fun mem =>
    (mem.name ++ "_rdata", mem.domain) ::
      (mem.extraReads.map fun rp => (s!"{mem.name}_{rp.suffix}_rdata", mem.domain))
  let subDoms  := m.submods.flatMap fun sub =>
    sub.outPorts.map fun op => (sub.instName ++ "_" ++ op.name, m.domain.name)
  inDoms ++ regDoms ++ wireDoms ++ memDoms ++ subDoms

/-- **Static Clock-Domain Crossing (CDC) Violation Checker (`checkCDC`)**:
    For multi-clock modules (`!m.extraDomains.isEmpty`), verifies that:
    1. Every wire and output only reads signals from its own clock domain (zero combinational CDC!).
    2. Every rule updates registers exclusively in its own clock domain.
    3. Ordinary rules (`cdcAllowed = false`) only read signals from their own clock domain.
    4. Explicit CDC rules (`cdcAllowed = true`) may ONLY write to `cdcSync = true` synchronizer flops! -/
def checkCDC (m : HModule) : Except String Unit := do
  if m.extraDomains.isEmpty then
    return ()
  let validDoms := m.allDomains.map (·.name)
  let domTable := moduleDomainTable m
  let domOf (nm : String) : String :=
    (domTable.find? (·.1 == nm)).map (·.2) |>.getD m.domain.name
  for w in m.wires do
    if !validDoms.contains w.domain then
      throw s!"[{m.name}] Wire '{w.name}' references undeclared clock domain '{w.domain}'"
    for (rnm, _) in w.expr.freeRefs do
      let rd := domOf rnm
      if rd != w.domain then
        throw s!"[CDC VIOLATION] {m.name}.wire.{w.name} (domain '{w.domain}') reads '{rnm}' from domain '{rd}'"
  for o in m.outputs do
    for (rnm, _) in o.expr.freeRefs do
      let rd := domOf rnm
      if rd != o.domain then
        throw s!"[CDC VIOLATION] {m.name}.out.{o.name} (domain '{o.domain}') reads '{rnm}' from domain '{rd}'"
  for r in m.rules do
    if !validDoms.contains r.domain then
      throw s!"[{m.name}] Rule '{r.name}' references undeclared clock domain '{r.domain}'"
    -- Even explicit CDC synchronizer rules MUST keep their guard in the destination domain!
    for (rnm, _) in r.guard.freeRefs do
      let rd := domOf rnm
      if rd != r.domain then
        throw s!"[CDC VIOLATION] {m.name}.rule.{r.name}.guard (domain '{r.domain}') reads '{rnm}' from domain '{rd}'"
    for u in r.updates do
      let tgt := u.targetName
      match m.regs.find? (·.name == tgt) with
      | none => pure ()
      | some regDecl =>
        if regDecl.domain != r.domain then
          throw s!"[CDC VIOLATION] {m.name}.rule.{r.name} (domain '{r.domain}') writes reg '{tgt}' in domain '{regDecl.domain}'"
        if r.cdcAllowed && !regDecl.cdcSync then
          throw s!"[CDC VIOLATION] {m.name}.rule.{r.name} (cdcAllowed) writes non-synchronizer reg '{tgt}' (must use cdcSyncReg!)"
      if !r.cdcAllowed then
        for (rnm, _) in u.freeRefs do
          let rd := domOf rnm
          if rd != r.domain then
            throw s!"[CDC VIOLATION] {m.name}.rule.{r.name} (domain '{r.domain}') reads '{rnm}' from domain '{rd}' without cdcSyncRule!"
  for mem in m.mems do
    if !validDoms.contains mem.domain then
      throw s!"[{m.name}] Memory '{mem.name}' references undeclared clock domain '{mem.domain}'"
    let extraRefs := mem.extraReads.flatMap fun rp => rp.rAddr.freeRefs ++ rp.rEn.freeRefs
    let strbRefs  := match mem.wStrb with | some s => s.freeRefs | none => []
    for (rnm, _) in (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
                     mem.wAddr.freeRefs ++ mem.wData.freeRefs ++ extraRefs ++ strbRefs) do
      let rd := domOf rnm
      if rd != mem.domain then
        throw s!"[CDC VIOLATION] {m.name}.mem.{mem.name} (domain '{mem.domain}') reads '{rnm}' from domain '{rd}'"
  for sub in m.submods do
    for iw in sub.inWires do
      for (rnm, _) in iw.expr.freeRefs do
        let rd := domOf rnm
        if rd != m.domain.name then
          throw s!"[CDC VIOLATION] {m.name}.sub.{sub.instName}.{iw.portName} (domain '{m.domain.name}') reads '{rnm}' from domain '{rd}'"

private def checkRefsInScope (ctx : String) (scope : List (String × HType))
    (refs : List (String × HType)) : Except String Unit := do
  for (name, ty) in refs do
    match scope.find? (fun p => p.1 == name) with
    | none =>
      throw s!"[{ctx}] Undefined signal reference '{name}'"
    | some (_, declTy) =>
      if declTy != ty then
        throw s!"[{ctx}] Type mismatch on '{name}': expected {repr declTy}, got {repr ty}"

/-- Zero-width bitvectors (`bv 0`) and empty vectors (`vec 0 _`) cannot be emitted portably
    (SystemVerilog has no 0-bit logic, FIRRTL `UInt<0>` semantics differ between tools, and the
    backends clamp widths to 1), so they are rejected everywhere. -/
def _root_.LambdaHDL.HType.hasZeroWidth : HType → Bool
  | .bit      => false
  | .bv w     => w == 0
  | .vec n el => n == 0 || el.hasZeroWidth

/-- Does any (sub-)expression of `e` (including its own result type) have zero width? -/
partial def exprHasZeroWidth {t : HType} (e : HExpr t) : Bool :=
  t.hasZeroWidth || (match e with
    | .litBit _ => false
    | .litBV _ => false
    | .ref _ _ => false
    | .bNot a => exprHasZeroWidth a
    | .bvNot a => exprHasZeroWidth a
    | .bvSlice a _ _ => exprHasZeroWidth a
    | .bvZext a _ => exprHasZeroWidth a
    | .bvSext a _ => exprHasZeroWidth a
    | .vecGet a _ => exprHasZeroWidth a
    | .bAnd a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bOr a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bXor a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvAdd a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvSub a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvMul a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvAnd a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvOr a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvXor a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvShl a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvShr a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvAshr a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvEq a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvUlt a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvSlt a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .bvCat a b => exprHasZeroWidth a || exprHasZeroWidth b
    | .mux c a b => exprHasZeroWidth c || exprHasZeroWidth a || exprHasZeroWidth b
    | .vecLit (n := n) elems => (List.finRange n).any fun i => exprHasZeroWidth (elems i)
    | .vecIdx _ v ix => exprHasZeroWidth v || exprHasZeroWidth ix)

/-- Combinational support of a module's outputs: for every output port, the list of input ports
    it depends on WITHOUT crossing a register or `syncBRAM` latch (through wires, `combLUT` reads,
    and recursively through child submodules). Unknown children (or exhausted `fuel`) are treated
    conservatively: every child output depends on every child input.
    Uses `Std.HashMap`/`Std.HashSet`, per-child-module memoization, and Gauss-Seidel early-exit
    fixed-point iteration so large hierarchical designs (e.g. 4-core GPU SoCs) run in milliseconds. -/
def combOutputSupport (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) :
    List (String × List String) := Id.run do
  -- Memoize child module support once per distinct `moduleName`
  let mut childCache : Std.HashMap String (Std.HashMap String (List String)) := {}
  if let fuel' + 1 := fuel then
    for sub in m.submods do
      if !childCache.contains sub.moduleName then
        if let some cm := lookupMod sub.moduleName then
          let sup := combOutputSupport fuel' lookupMod cm
          let mut sm : Std.HashMap String (List String) := {}
          for (o, ps) in sup do sm := sm.insert o ps
          childCache := childCache.insert sub.moduleName sm
  let childSupport (sub : SubModInst) (outPort : String) : List String :=
    match fuel with
    | 0 => sub.inWires.map (·.portName)
    | _ + 1 =>
      match childCache.get? sub.moduleName with
      | none => sub.inWires.map (·.portName)
      | some sm => sm.getD outPort []
  -- node := (name, deduplicated referenced signal names)
  let mut nodes : Array (String × Array String) := #[]
  for w in m.wires do
    nodes := nodes.push (w.name, (w.expr.freeRefs.map (·.1)).eraseDups.toArray)
  for mem in m.mems do
    if mem.kind == .combLUT then
      nodes := nodes.push (mem.name ++ "_rdata", (mem.rAddr.freeRefs.map (·.1)).eraseDups.toArray)
      for rp in mem.extraReads do
        nodes := nodes.push (s!"{mem.name}_{rp.suffix}_rdata", (rp.rAddr.freeRefs.map (·.1)).eraseDups.toArray)
  for sub in m.submods do
    for op in sub.outPorts do
      let ports := childSupport sub op.name
      let refs := (sub.inWires.filter fun iw => ports.contains iw.portName).flatMap fun iw =>
        iw.expr.freeRefs.map (·.1)
      nodes := nodes.push (sub.instName ++ "_" ++ op.name, refs.eraseDups.toArray)
  let mut inputSet : Std.HashSet String := {}
  for p in m.inputs do inputSet := inputSet.insert p.name
  let mut tbl : Std.HashMap String (Std.HashSet String) := {}
  for _ in [0 : nodes.size + 1] do
    let mut changed := false
    for (nm, refs) in nodes do
      let prev := tbl.getD nm {}
      let mut cur := prev
      for r in refs do
        if inputSet.contains r then
          cur := cur.insert r
        else if let some ds := tbl.get? r then
          for d in ds do cur := cur.insert d
      if cur.size != prev.size then
        tbl := tbl.insert nm cur
        changed := true
    if !changed then break
  let mut res : List (String × List String) := []
  for o in m.outputs do
    let mut acc : Std.HashSet String := {}
    for (r, _) in o.expr.freeRefs do
      if inputSet.contains r then
        acc := acc.insert r
      else if let some ds := tbl.get? r then
        for d in ds do acc := acc.insert d
    res := (o.name, acc.toList) :: res
  return res.reverse

/-- Per-port combinational dependency nodes `(<inst>_<out>, referenced parent signals)` of the
    submodule instances of `m` (an output only depends on the inputs in its child's support). -/
def subOutputDeps (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    List (String × List String) := Id.run do
  let mut childCache : Std.HashMap String (Std.HashMap String (List String)) := {}
  if let fuel' + 1 := fuel then
    for sub in m.submods do
      if !childCache.contains sub.moduleName then
        if let some cm := lookupMod sub.moduleName then
          let sup := combOutputSupport fuel' lookupMod cm
          let mut sm : Std.HashMap String (List String) := {}
          for (o, ps) in sup do sm := sm.insert o ps
          childCache := childCache.insert sub.moduleName sm
  let mut out : List (String × List String) := []
  for sub in m.submods do
    for op in sub.outPorts do
      let ports : List String :=
        match fuel with
        | 0 => sub.inWires.map SubInputWire.portName
        | _ + 1 =>
          match childCache.get? sub.moduleName with
          | none => sub.inWires.map SubInputWire.portName
          | some sm => sm.getD op.name []
      let refs := (sub.inWires.filter fun iw => ports.contains iw.portName).flatMap fun iw =>
        iw.expr.freeRefs.map (·.1)
      out := (sub.instName ++ "_" ++ op.name, refs) :: out
  return out.reverse

/-- Boolean topological-order check on a wire list: no wire reads its own name or the name of any
    later wire. Proved equivalent to `DCE.TopSorted` (`DCE.topSortedB_iff`); `checkModule` runs it
    first, so acceptance implies `TopSorted m.wires` (`DCE.checkModule_topSorted`). -/
def topSortedB : List WireDecl → Bool
  | [] => true
  | w :: ws => (w :: ws).all (fun w' => w.expr.freeRefs.all (fun p => p.1 != w'.name)) && topSortedB ws

/-- Error message for the first wire violating `topSortedB` (diagnostics only). -/
def forwardRefMsg (modName : String) : List WireDecl → String
  | [] => s!"[{modName}] Wire list is not topologically sorted"
  | w :: ws =>
    match w.expr.freeRefs.find? (fun p => (w :: ws).any (·.name == p.1)) with
    | some (rnm, _) =>
      s!"[{modName}] Wire '{w.name}' has forward or cyclic reference to '{rnm}' (must declare '{rnm}' first)"
    | none => forwardRefMsg modName ws

/-- Check that combinational wire, `combLUT` read-port, AND submodule output -> input dependencies
    form an acyclic DAG. Submodule outputs are tracked per port using the child's combinational
    support (`combOutputSupport`), so only TRUE combinational cycles are rejected. -/
private def checkWireAcyclic (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    Except String Unit := do
  -- (Forward / self wire references are rejected up front by `topSortedB` in `checkModule`.)
  -- Check combinational acyclicity across wires + `combLUT` read ports + submodule outputs
  let combMemDeps : List (String × List String) :=
    m.mems.flatMap fun mem =>
      match mem.kind with
      | .combLUT =>
        let r0 := (mem.name ++ "_rdata", mem.rAddr.freeRefs.map (·.1))
        let rExtra := mem.extraReads.map fun rp =>
          (s!"{mem.name}_{rp.suffix}_rdata", rp.rAddr.freeRefs.map (·.1))
        r0 :: rExtra
      | .syncBRAM => []
  let rawNodes : List (String × List String) :=
    (m.wires.map fun w => (w.name, w.expr.freeRefs.map (·.1))) ++ combMemDeps ++
      subOutputDeps m lookupMod fuel
  let nodeSet : Std.HashSet String :=
    rawNodes.foldl (fun s (nm, _) => s.insert nm) {}
  let allNodes := rawNodes.map fun (nm, deps) => (nm, (deps.filter nodeSet.contains).eraseDups)
  let rec peel (fuel : Nat) (resolved : Std.HashSet String) (remaining : List (String × List String)) : Except String Unit :=
    match fuel with
    | 0 =>
      if remaining.isEmpty then .ok ()
      else
        let cyc := String.intercalate ", " (remaining.map (·.1))
        .error s!"[{m.name}] Combinational cycle detected involving: {cyc}"
    | fuel' + 1 =>
      if remaining.isEmpty then .ok ()
      else
        let ready := remaining.filter fun (_, deps) => deps.all fun d => resolved.contains d
        if ready.isEmpty then
          let cyc := String.intercalate ", " (remaining.map (·.1))
          .error s!"[{m.name}] Combinational cycle detected involving: {cyc}"
        else
          let resolved' := ready.foldl (fun s (nm, _) => s.insert nm) resolved
          let remaining' := remaining.filter fun (nm, _) => !resolved'.contains nm
          peel fuel' resolved' remaining'
  peel (allNodes.length + 1) {} allNodes

private def isReadOnlyMem (mem : MemDecl) : Bool :=
  match mem.wEn.opt with
  | .litBit false => true
  | _             => false

/-- Reject zero-width types anywhere in a module (ports, state, memories, and every expression). -/
private def checkNoZeroWidth (m : HModule) : Except String Unit := do
  let bad (ctx : String) : Except String Unit :=
    throw s!"[{m.name}] Zero-width type in {ctx} (bv 0 / vec 0 are not supported by the backends)"
  for p in m.inputs do if p.ty.hasZeroWidth then bad s!"input '{p.name}'"
  for o in m.outputs do
    if o.ty.hasZeroWidth || exprHasZeroWidth o.expr then bad s!"output '{o.name}'"
  for r in m.regs do if r.ty.hasZeroWidth then bad s!"register '{r.name}'"
  for w in m.wires do
    if w.ty.hasZeroWidth || exprHasZeroWidth w.expr then bad s!"wire '{w.name}'"
  for mem in m.mems do
    if mem.addrWidth == 0 || mem.dataWidth == 0 then bad s!"memory '{mem.name}' (addrWidth/dataWidth)"
    let strbBad := match mem.wStrb with | some e => exprHasZeroWidth e | none => false
    if exprHasZeroWidth mem.rAddr || exprHasZeroWidth mem.rEn || exprHasZeroWidth mem.wEn ||
       exprHasZeroWidth mem.wAddr || exprHasZeroWidth mem.wData || strbBad ||
       mem.extraReads.any (fun rp => exprHasZeroWidth rp.rAddr || exprHasZeroWidth rp.rEn) then
      bad s!"memory '{mem.name}' port expression"
  for sub in m.submods do
    for iw in sub.inWires do
      if iw.ty.hasZeroWidth || exprHasZeroWidth iw.expr then bad s!"submodule '{sub.instName}.{iw.portName}'"
    for op in sub.outPorts do if op.ty.hasZeroWidth then bad s!"submodule '{sub.instName}.{op.name}'"
  for bb in m.blackboxes do
    for iw in bb.inWires do
      if iw.ty.hasZeroWidth || exprHasZeroWidth iw.expr then bad s!"blackbox '{bb.instName}.{iw.portName}'"
    for op in bb.outPorts do if op.ty.hasZeroWidth then bad s!"blackbox '{bb.instName}.{op.name}'"
  for r in m.rules do
    if exprHasZeroWidth r.guard then bad s!"rule '{r.name}' guard"
    for u in r.updates do
      match u with
      | .setReg _ ty v => if ty.hasZeroWidth || exprHasZeroWidth v then bad s!"rule '{r.name}' update"
      | .setVecElem _ _ _ _ el ix v =>
        if el.hasZeroWidth || exprHasZeroWidth ix || exprHasZeroWidth v then bad s!"rule '{r.name}' update"
  for a in m.asserts do if exprHasZeroWidth a.cond then bad s!"assert '{a.name}'"
  for a in m.assumes do if exprHasZeroWidth a.cond then bad s!"assume '{a.name}'"
  for c in m.covers do if exprHasZeroWidth c.cond then bad s!"cover '{c.name}'"

/-- Names of `m` that must not be SystemVerilog keywords: the module name, its ports and its
    clocks and resets (the interface: renaming them would change the port list, and the direct
    emitter and `firtool` would rename them differently), and the memory and instance names,
    which both SV emitters write verbatim. Wires and registers are not listed: the direct
    emitter escapes them (`Verilog.svIdent`) and they are not visible outside the module. -/
def interfaceNames (m : HModule) : List (String × String) :=
  [("module", m.name)] ++
  m.inputs.map (fun p => ("input port", p.name)) ++
  m.outputs.map (fun o => ("output port", o.name)) ++
  m.mems.map (fun mem => ("memory", mem.name)) ++
  m.submods.map (fun s => ("submodule instance", s.instName)) ++
  m.blackboxes.map (fun b => ("blackbox instance", b.instName)) ++
  m.allDomains.flatMap (fun d => [("clock", d.clkName), ("reset", d.rstName)])

/-- Reject interface, memory and instance names that are SystemVerilog keywords
    (`Keywords.svKeywords`). -/
def checkNoKeywordNames (m : HModule) : Except String Unit := do
  for (kind, nm) in interfaceNames m do
    if Keywords.isSVKeyword nm then
      throw s!"[{m.name}] {kind} '{nm}' is a SystemVerilog keyword; rename it (e.g. '{nm}_i')"

/-- Statically check a single `HModule` for well-formedness. -/
def checkModule (m : HModule) (lookupMod : String → Option HModule := fun _ => none)
    (fuel : Nat := 16) : Except String Unit := do
  -- Reject forward or self wire references so Lean sweeps, SMT2, CppSim, and RTL agree.
  -- This runs first so that `DCE.checkModule_topSorted` can read it off acceptance.
  if !topSortedB m.wires then
    throw (forwardRefMsg m.name m.wires)
  checkNoZeroWidth m
  checkNoKeywordNames m
  let scope := moduleSymbolTable m
  let allNames := scope.map (·.1)
  if let some dup := findDup allNames then
    throw s!"[{m.name}] Duplicate signal declaration '{dup}'"
  let outNames := m.outputs.map (·.name)
  if let some dupOut := findDup outNames then
    throw s!"[{m.name}] Duplicate output port '{dupOut}'"
  for oName in outNames do
    if allNames.contains oName then
      throw s!"[{m.name}] Output port '{oName}' collides with internal signal/input name"
  if let some dupSub := findDup (m.submods.map (·.instName)) then
    throw s!"[{m.name}] Duplicate submodule instance '{dupSub}'"
  -- Check wires & combinational acyclicity
  for w in m.wires do
    checkRefsInScope s!"{m.name}.wire.{w.name}" scope w.expr.freeRefs
  checkWireAcyclic m lookupMod fuel
  -- Check memories (including extra read ports & byte-multiple write strobe invariant)
  for mem in m.mems do
    if mem.wStrb.isSome && (mem.dataWidth < 8 || mem.dataWidth % 8 != 0) then
      throw s!"[{m.name}.mem.{mem.name}] Byte-masked write strobe requires dataWidth >= 8 and divisible by 8 (got {mem.dataWidth})"
    -- `initData` is only portable for read-only ROMs: FIRRTL `mem` has no initializer and CIRCT
    -- lowering would silently drop the contents of a writable RAM.
    if !mem.initData.isEmpty && !isReadOnlyMem mem then
      throw s!"[{m.name}.mem.{mem.name}] initData is only allowed on read-only ROMs (wEn must be constant false)"
    let extraRefs := mem.extraReads.flatMap fun rp => rp.rAddr.freeRefs ++ rp.rEn.freeRefs
    let strbRefs  := match mem.wStrb with | some s => s.freeRefs | none => []
    checkRefsInScope s!"{m.name}.mem.{mem.name}" scope
      (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
       mem.wAddr.freeRefs ++ mem.wData.freeRefs ++ extraRefs ++ strbRefs)
  -- Check submodule & blackbox input expressions
  for sub in m.submods do
    for iw in sub.inWires do
      checkRefsInScope s!"{m.name}.sub.{sub.instName}.{iw.portName}" scope iw.expr.freeRefs
  for bb in m.blackboxes do
    for iw in bb.inWires do
      checkRefsInScope s!"{m.name}.blackbox.{bb.instName}.{iw.portName}" scope iw.expr.freeRefs
  -- Check rules & register targets
  let regTable := m.regs.map fun r => (r.name, r.ty)
  for r in m.rules do
    checkRefsInScope s!"{m.name}.rule.{r.name}.guard" scope r.guard.freeRefs
    for u in r.updates do
      checkRefsInScope s!"{m.name}.rule.{r.name}.upd" scope u.freeRefs
      match u with
      | .setReg rName ty _ =>
        match regTable.find? (fun p => p.1 == rName) with
        | none => throw s!"[{m.name}.rule.{r.name}] Unknown register target '{rName}'"
        | some (_, rTy) =>
          if rTy != ty then
            throw s!"[{m.name}.rule.{r.name}] Register '{rName}' type mismatch: declared {repr rTy}, updated with {repr ty}"
      | .setVecElem rName n _ _ el _ _ =>
        match regTable.find? (fun p => p.1 == rName) with
        | none => throw s!"[{m.name}.rule.{r.name}] Unknown vector register target '{rName}'"
        | some (_, rTy) =>
          if rTy != .vec n el then
            throw s!"[{m.name}.rule.{r.name}] Vector register '{rName}' type mismatch: declared {repr rTy}, expected {repr (HType.vec n el)}"
  -- Check assertions, assumptions, cover points & outputs
  for a in m.asserts do
    checkRefsInScope s!"{m.name}.assert.{a.name}" scope a.cond.freeRefs
  for a in m.assumes do
    checkRefsInScope s!"{m.name}.assume.{a.name}" scope a.cond.freeRefs
  for c in m.covers do
    checkRefsInScope s!"{m.name}.cover.{c.name}" scope c.cond.freeRefs
  for o in m.outputs do
    checkRefsInScope s!"{m.name}.out.{o.name}" scope o.expr.freeRefs
  -- Static multi-clock CDC check (no-op for single-clock modules)
  checkCDC m

/-- Statically check an entire hierarchical `HDesign` (modules, hierarchy, and port ABIs). -/
def checkDesign (d : HDesign) : Except String Unit := do
  if let some dupMod := findDup (d.modules.map (·.name)) then
    throw s!"[Design] Duplicate module name '{dupMod}'"
  if d.findModule d.top |>.isNone then
    throw s!"[Design] Top module '{d.top}' not found"
  -- Blackbox `extmodule` clock/reset ports are named after the FIRST instantiating parent's
  -- domain, so every instantiating parent must use the same clock/reset names.
  let mut bbClk : List (String × (String × String)) := []
  for m in d.modules do
    for bb in m.blackboxes do
      if bb.hasClock then
        match bbClk.find? (·.1 == bb.moduleName) with
        | none => bbClk := (bb.moduleName, (m.domain.clkName, m.domain.rstName)) :: bbClk
        | some (_, (c, r)) =>
          if c != m.domain.clkName || r != m.domain.rstName then
            throw s!"[{m.name}.{bb.instName}] Blackbox '{bb.moduleName}' instantiated with clock/reset '{m.domain.clkName}'/'{m.domain.rstName}' but elsewhere with '{c}'/'{r}'"
  for m in d.modules do
    checkModule m d.findModule (d.modules.length + 1)
    for sub in m.submods do
      match d.findModule sub.moduleName with
      | none =>
        throw s!"[{m.name}] Submodule '{sub.instName}' references unknown module '{sub.moduleName}'"
      | some cm =>
        -- Children are clocked by the parent's PRIMARY domain, connected BY NAME and WITHOUT
        -- polarity adaptation: reject any mismatch instead of mis-wiring clock/reset.
        if !cm.extraDomains.isEmpty then
          throw s!"[{m.name}.{sub.instName}] Child '{cm.name}' has extra clock domains; multi-clock children are not supported as submodules"
        if cm.domain.clkName != m.domain.clkName || cm.domain.rstName != m.domain.rstName then
          throw s!"[{m.name}.{sub.instName}] Child '{cm.name}' clock/reset ports '{cm.domain.clkName}'/'{cm.domain.rstName}' differ from parent '{m.domain.clkName}'/'{m.domain.rstName}'"
        if cm.domain.resetActiveHigh != m.domain.resetActiveHigh then
          throw s!"[{m.name}.{sub.instName}] Child '{cm.name}' reset polarity differs from parent (resetActiveHigh {cm.domain.resetActiveHigh} vs {m.domain.resetActiveHigh})"
        -- Verify every child input is connected with matching type
        for cp in cm.inputs do
          match sub.inWires.find? (fun iw => iw.portName == cp.name) with
          | none =>
            throw s!"[{m.name}.{sub.instName}] Missing connection for input '{cp.name}' of '{cm.name}'"
          | some iw =>
            if iw.ty != cp.ty then
              throw s!"[{m.name}.{sub.instName}.{cp.name}] Input type mismatch: child expects {repr cp.ty}, got {repr iw.ty}"
        -- Verify declared output ports match child module outputs
        for op in sub.outPorts do
          match cm.outputs.find? (fun co => co.name == op.name) with
          | none =>
            throw s!"[{m.name}.{sub.instName}] Output '{op.name}' does not exist on '{cm.name}'"
          | some co =>
            if co.ty != op.ty then
              throw s!"[{m.name}.{sub.instName}.{op.name}] Output type mismatch: child has {repr co.ty}, declared {repr op.ty}"
  -- Check module instantiation graph is strictly acyclic (no recursive submodules!)
  let rec checkNoRecurse (fuel : Nat) (resolved : List String) (remaining : List HModule) : Except String Unit :=
    match fuel with
    | 0 =>
      if remaining.isEmpty then .ok ()
      else .error s!"[Design] Recursive module instantiation cycle involving: {String.intercalate ", " (remaining.map (·.name))}"
    | fuel' + 1 =>
      if remaining.isEmpty then .ok ()
      else
        let ready := remaining.filter fun m => m.submods.all fun s => resolved.contains s.moduleName
        if ready.isEmpty then
          .error s!"[Design] Recursive module instantiation cycle involving: {String.intercalate ", " (remaining.map (·.name))}"
        else
          let resolved' := resolved ++ ready.map (·.name)
          let remaining' := remaining.filter fun m => !resolved'.contains m.name
          checkNoRecurse fuel' resolved' remaining'
  checkNoRecurse (d.modules.length + 1) [] d.modules

end LambdaHDL.Check
