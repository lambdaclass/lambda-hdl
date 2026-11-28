import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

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
  inSyms ++ regSyms ++ wireSyms ++ memSyms ++ subSyms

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
    if !r.cdcAllowed then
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

private def checkRefsInScope (ctx : String) (scope : List (String × HType))
    (refs : List (String × HType)) : Except String Unit := do
  for (name, ty) in refs do
    match scope.find? (fun p => p.1 == name) with
    | none =>
      throw s!"[{ctx}] Undefined signal reference '{name}'"
    | some (_, declTy) =>
      if declTy != ty then
        throw s!"[{ctx}] Type mismatch on '{name}': expected {repr declTy}, got {repr ty}"

/-- Check that combinational wire dependencies form a DAG (no combinational loops). -/
private def checkWireAcyclic (modName : String) (wires : List WireDecl) : Except String Unit := do
  let wireNames := wires.map (·.name)
  let depsOf (w : WireDecl) : List String :=
    (w.expr.freeRefs.map (·.1)).filter (fun n => wireNames.contains n)
  -- Kahn-style peeling: repeatedly remove wires whose wire-deps are already resolved.
  let rec peel (fuel : Nat) (resolved : List String) (remaining : List WireDecl) : Except String Unit :=
    match fuel with
    | 0 =>
      if remaining.isEmpty then .ok ()
      else
        let cyc := String.intercalate ", " (remaining.map (·.name))
        .error s!"[{modName}] Combinational wire cycle detected involving: {cyc}"
    | fuel' + 1 =>
      if remaining.isEmpty then .ok ()
      else
        let ready := remaining.filter fun w => (depsOf w).all fun d => resolved.contains d
        if ready.isEmpty then
          let cyc := String.intercalate ", " (remaining.map (·.name))
          .error s!"[{modName}] Combinational wire cycle detected involving: {cyc}"
        else
          let resolved' := resolved ++ ready.map (·.name)
          let remaining' := remaining.filter fun w => !resolved'.contains w.name
          peel fuel' resolved' remaining'
  peel (wires.length + 1) [] wires

/-- Statically check a single `HModule` for well-formedness. -/
def checkModule (m : HModule) : Except String Unit := do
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
  checkWireAcyclic m.name m.wires
  -- Check memories (including extra read ports & optional byte write strobe)
  for mem in m.mems do
    let extraRefs := mem.extraReads.flatMap fun rp => rp.rAddr.freeRefs ++ rp.rEn.freeRefs
    let strbRefs  := match mem.wStrb with | some s => s.freeRefs | none => []
    checkRefsInScope s!"{m.name}.mem.{mem.name}" scope
      (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
       mem.wAddr.freeRefs ++ mem.wData.freeRefs ++ extraRefs ++ strbRefs)
  -- Check submodule input expressions
  for sub in m.submods do
    for iw in sub.inWires do
      checkRefsInScope s!"{m.name}.sub.{sub.instName}.{iw.portName}" scope iw.expr.freeRefs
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
  -- Check assertions, assumptions & outputs
  for a in m.asserts do
    checkRefsInScope s!"{m.name}.assert.{a.name}" scope a.cond.freeRefs
  for a in m.assumes do
    checkRefsInScope s!"{m.name}.assume.{a.name}" scope a.cond.freeRefs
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
  for m in d.modules do
    checkModule m
    for sub in m.submods do
      match d.findModule sub.moduleName with
      | none =>
        throw s!"[{m.name}] Submodule '{sub.instName}' references unknown module '{sub.moduleName}'"
      | some cm =>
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

end LambdaHDL.Check
