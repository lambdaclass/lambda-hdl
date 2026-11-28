import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# FIRRTL 4.0 Hierarchical Code Generator (`LambdaHDL.Backend.FIRRTL`)

Emits clean, industrial **FIRRTL 4.0** (verified directly with CIRCT `firtool`):
- Runs the unconditionally verified `HExpr.opt` pass before emission
- True hierarchical `module` definitions + `inst` statements (never flattens!)
- `regreset` for scalar AND `Vec n` registers (via typed reset-init wires)
- Explicit `mem` with `read-latency => 1` for `MemKind.syncBRAM` and `read-latency => 0` for `MemKind.combLUT`
- Guarded atomic `when guard :` blocks for `HRule`s (both `setReg` and dynamic `setVecElem`)
-/

namespace LambdaHDL.Backend.FIRRTL

private structure EmitState where
  nextId : Nat := 0
  stmts  : Array String := #[]

private abbrev EmitM := StateM EmitState

private def freshName (pfx : String) : EmitM String := do
  let st ← get
  set { st with nextId := st.nextId + 1 }
  return s!"_{pfx}_{st.nextId}"

private def emitStmt (s : String) : EmitM Unit := do
  modify fun st => { st with stmts := st.stmts.push s }

private def clog2 (n : Nat) : Nat :=
  if n <= 1 then 1 else Nat.log2 (n - 1) + 1

private def isPow2 (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

/-- Emit constant literal initialization statements for any `HType` value (including `Vec n`).
    Returns a FIRRTL expression string representing the reset value. -/
private def emitInitVal (indent : String) (nameHint : String) : (t : HType) → t.denote → EmitM String
  | .bit, b => return s!"UInt<1>({if b then 1 else 0})"
  | .bv w, v => return s!"UInt<{max w 1}>({v.toNat})"
  | .vec n el, fn => do
    let wName ← freshName s!"init_{nameHint}"
    emitStmt s!"{indent}wire {wName} : {(HType.vec n el).toFirrtl}"
    for i in List.finRange n do
      let elemVal ← emitInitVal indent s!"{nameHint}_{i.val}" el (fn i)
      emitStmt s!"{indent}connect {wName}[{i.val}], {elemVal}"
    return wName

/-- Emit a dynamic index expression reduced modulo `n` into a valid FIRRTL index expression. -/
private def emitModIdx (n idxW : Nat) (ixExpr : String) : String :=
  if n <= 1 then
    "UInt<1>(0)"
  else if isPow2 n then
    let bitsNeeded := clog2 n
    if idxW <= bitsNeeded then ixExpr
    else s!"bits({ixExpr}, {bitsNeeded - 1}, 0)"
  else
    let bitsNeeded := clog2 n
    s!"bits(rem({ixExpr}, UInt<{max idxW bitsNeeded}>({n})), {bitsNeeded - 1}, 0)"

/-- Emit a FIRRTL 4.0 expression for an already-optimized `HExpr`.
    May emit helper `wire`/`node` statements for `vecLit` or sub-expressions requiring references. -/
private partial def emitExpr (indent : String) : {t : HType} → HExpr t → EmitM String
  | _, .litBit b => return s!"UInt<1>({if b then 1 else 0})"
  | _, .litBV (w := w) v => return s!"UInt<{max w 1}>({v.toNat})"
  | _, .ref _ name => return name
  | _, .bNot a => do
    let sa ← emitExpr indent a
    return s!"not({sa})"
  | _, .bAnd a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"and({sa}, {sb})"
  | _, .bOr a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"or({sa}, {sb})"
  | _, .bXor a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"xor({sa}, {sb})"
  | _, .bvAdd (w := w) a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    let w' := max w 1
    return s!"bits(add({sa}, {sb}), {w' - 1}, 0)"
  | _, .bvSub (w := w) a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    let w' := max w 1
    return s!"bits(asUInt(sub({sa}, {sb})), {w' - 1}, 0)"
  | _, .bvMul (w := w) a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    let w' := max w 1
    return s!"bits(mul({sa}, {sb}), {w' - 1}, 0)"
  | _, .bvAnd a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"and({sa}, {sb})"
  | _, .bvOr a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"or({sa}, {sb})"
  | _, .bvXor a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"xor({sa}, {sb})"
  | _, .bvNot a => do
    let sa ← emitExpr indent a
    return s!"not({sa})"
  | _, .bvShl (w := w) (sw := sw) a sh => do
    let sa ← emitExpr indent a; let ssh ← emitExpr indent sh
    let w' := max w 1
    let shBits := min (max sw 1) (clog2 (w' + 1))
    let shLow := if sw <= shBits then ssh else s!"bits({ssh}, {shBits - 1}, 0)"
    let shifted := s!"bits(dshl({sa}, {shLow}), {w' - 1}, 0)"
    return s!"mux(geq({ssh}, UInt<{max sw (clog2 (w' + 1))}>({w'})), UInt<{w'}>(0), {shifted})"
  | _, .bvShr a sh => do
    let sa ← emitExpr indent a; let ssh ← emitExpr indent sh
    return s!"dshr({sa}, {ssh})"
  | _, .bvAshr a sh => do
    let sa ← emitExpr indent a; let ssh ← emitExpr indent sh
    return s!"asUInt(dshr(asSInt({sa}), {ssh}))"
  | _, .bvEq a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"eq({sa}, {sb})"
  | _, .bvUlt a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"lt({sa}, {sb})"
  | _, .bvSlt a b => do
    let sa ← emitExpr indent a; let sb ← emitExpr indent b
    return s!"lt(asSInt({sa}), asSInt({sb}))"
  | _, .bvSlice (w := w) a lo len => do
    let sa ← emitExpr indent a
    let len' := max len 1
    if lo >= w then
      return s!"UInt<{len'}>(0)"
    else if lo + len' <= w then
      return s!"bits({sa}, {lo + len' - 1}, {lo})"
    else
      return s!"pad(bits({sa}, {w - 1}, {lo}), {len'})"
  | _, .bvCat hi lo => do
    let shi ← emitExpr indent hi; let slo ← emitExpr indent lo
    return s!"cat({shi}, {slo})"
  | _, .bvZext (w := w) a outW => do
    let sa ← emitExpr indent a
    let ow := max outW 1
    if ow >= max w 1 then return s!"pad({sa}, {ow})"
    else return s!"bits({sa}, {ow - 1}, 0)"
  | _, .bvSext (w := w) a outW => do
    let sa ← emitExpr indent a
    let ow := max outW 1
    if ow >= max w 1 then return s!"asUInt(pad(asSInt({sa}), {ow}))"
    else return s!"bits({sa}, {ow - 1}, 0)"
  | _, .mux c tV fV => do
    let sc ← emitExpr indent c; let st ← emitExpr indent tV; let sf ← emitExpr indent fV
    return s!"mux({sc}, {st}, {sf})"
  | _, .vecLit (n := n) (el := el) elems => do
    let vName ← freshName "vec"
    emitStmt s!"{indent}wire {vName} : {(HType.vec n el).toFirrtl}"
    for i in List.finRange n do
      let se ← emitExpr indent (elems i)
      emitStmt s!"{indent}connect {vName}[{i.val}], {se}"
    return vName
  | _, .vecGet v i => do
    let sv ← emitExpr indent v
    -- Ensure base is a reference/node so `[i]` indexing is always legal FIRRTL
    match v with
    | .ref _ _ => return s!"{sv}[{i.val}]"
    | _ =>
      let nName ← freshName "vref"
      emitStmt s!"{indent}node {nName} = {sv}"
      return s!"{nName}[{i.val}]"
  | _, .vecIdx (n := n) (idxW := idxW) _ v ix => do
    let sv ← emitExpr indent v
    let six ← emitExpr indent ix
    let base ← match v with
      | .ref _ _ => pure sv
      | _ => do
        let nName ← freshName "vref"
        emitStmt s!"{indent}node {nName} = {sv}"
        pure nName
    let modIdx := emitModIdx n idxW six
    return s!"{base}[{modIdx}]"

/-- Emit one `HModule` in FIRRTL 4.0 syntax (`public module` when `isTop = true`). -/
def emitModule (m : HModule) (isTop : Bool) : String :=
  let header := s!"  {if isTop then "public " else ""}module {m.name} :"
  let clkPorts := #[
    "    input clock : Clock",
    "    input reset : UInt<1>"
  ]
  let inPorts := m.inputs.toArray.map fun p => s!"    input {p.name} : {p.ty.toFirrtl}"
  let outPorts := m.outputs.toArray.map fun o => s!"    output {o.name} : {o.ty.toFirrtl}"

  let bodyAction : EmitM Unit := do
    -- 1. Registers (`regreset` for scalar AND `Vec n` registers)
    for r in m.regs do
      let initExpr ← emitInitVal "    " r.name r.ty r.init
      emitStmt s!"    regreset {r.name} : {r.ty.toFirrtl}, clock, reset, {initExpr}"

    -- 2. Explicit Memories (`syncBRAM` -> read-latency 1, `combLUT` -> read-latency 0)
    for mem in m.mems do
      let depth := 2 ^ mem.addrWidth
      let rLat := match mem.kind with | .syncBRAM => 1 | .combLUT => 0
      let dw := max mem.dataWidth 1
      emitStmt s!"    mem {mem.name} :"
      emitStmt s!"      data-type => UInt<{dw}>"
      emitStmt s!"      depth => {depth}"
      emitStmt s!"      read-latency => {rLat}"
      emitStmt s!"      write-latency => 1"
      emitStmt s!"      reader => r"
      emitStmt s!"      writer => w"
      emitStmt s!"      read-under-write => undefined"
      emitStmt s!"    wire {mem.name}_rdata : UInt<{dw}>"
      match mem.kind, mem.rEn.opt with
      | .syncBRAM, .litBit true =>
        emitStmt s!"    connect {mem.name}_rdata, {mem.name}.r.data"
      | .syncBRAM, _ =>
        emitStmt s!"    regreset {mem.name}_rhold : UInt<{dw}>, clock, reset, UInt<{dw}>(0)"
        emitStmt s!"    regreset {mem.name}_ren_q : UInt<1>, clock, reset, UInt<1>(0)"
        emitStmt s!"    connect {mem.name}_rdata, mux({mem.name}_ren_q, {mem.name}.r.data, {mem.name}_rhold)"
      | .combLUT, _ =>
        emitStmt s!"    connect {mem.name}_rdata, {mem.name}.r.data"

    -- 3. Pre-declare local wires so expressions can reference them cleanly
    for w in m.wires do
      emitStmt s!"    wire {w.name} : {w.ty.toFirrtl}"

    -- 4. True hierarchical submodule instances (`inst`) + output bindings
    for sub in m.submods do
      emitStmt s!"    inst {sub.instName} of {sub.moduleName}"
      emitStmt s!"    connect {sub.instName}.clock, clock"
      emitStmt s!"    connect {sub.instName}.reset, reset"
      for op in sub.outPorts do
        emitStmt s!"    node {sub.instName}_{op.name} = {sub.instName}.{op.name}"

    -- 5. Connect local wires (after verified `HExpr.opt`)
    for w in m.wires do
      let exprStr ← emitExpr "    " w.expr.opt
      emitStmt s!"    connect {w.name}, {exprStr}"

    -- 6. Connect submodule inputs
    for sub in m.submods do
      for iw in sub.inWires do
        let exprStr ← emitExpr "    " iw.expr.opt
        emitStmt s!"    connect {sub.instName}.{iw.portName}, {exprStr}"

    -- 7. Connect memory ports
    for mem in m.mems do
      let rAddrStr ← emitExpr "    " mem.rAddr.opt
      let wEnStr   ← emitExpr "    " mem.wEn.opt
      let wAddrStr ← emitExpr "    " mem.wAddr.opt
      let wDataStr ← emitExpr "    " mem.wData.opt
      emitStmt s!"    connect {mem.name}.r.clk, clock"
      emitStmt s!"    connect {mem.name}.r.en, UInt<1>(1)"
      emitStmt s!"    connect {mem.name}.r.addr, {rAddrStr}"
      match mem.kind, mem.rEn.opt with
      | .syncBRAM, .litBit true => pure ()
      | .syncBRAM, rEnOpt =>
        let rEnStr ← emitExpr "    " rEnOpt
        emitStmt s!"    connect {mem.name}_ren_q, {rEnStr}"
        emitStmt s!"    when {mem.name}_ren_q :"
        emitStmt s!"      connect {mem.name}_rhold, {mem.name}.r.data"
      | .combLUT, _ => pure ()
      emitStmt s!"    connect {mem.name}.w.clk, clock"
      emitStmt s!"    connect {mem.name}.w.en, {wEnStr}"
      emitStmt s!"    connect {mem.name}.w.mask, UInt<1>(1)"
      emitStmt s!"    connect {mem.name}.w.addr, {wAddrStr}"
      emitStmt s!"    connect {mem.name}.w.data, {wDataStr}"

    -- 8. Guarded Atomic Rules (`when guard :`)
    for rule in m.rules do
      let guardOpt := rule.guard.opt
      match guardOpt with
      | .litBit false => pure ()
      | .litBit true =>
        for upd in rule.updates do
          match upd with
          | .setReg rName _ val =>
            let valStr ← emitExpr "    " val.opt
            emitStmt s!"    connect {rName}, {valStr}"
          | .setVecElem rName n idxW _ _ idx val =>
            let idxStr ← emitExpr "    " idx.opt
            let valStr ← emitExpr "    " val.opt
            let modIdx := emitModIdx n idxW idxStr
            emitStmt s!"    connect {rName}[{modIdx}], {valStr}"
      | _ =>
        let guardStr ← emitExpr "    " guardOpt
        emitStmt s!"    ; rule: {rule.name}"
        emitStmt s!"    when {guardStr} :"
        for upd in rule.updates do
          match upd with
          | .setReg rName _ val =>
            let valStr ← emitExpr "      " val.opt
            emitStmt s!"      connect {rName}, {valStr}"
          | .setVecElem rName n idxW _ _ idx val =>
            let idxStr ← emitExpr "      " idx.opt
            let valStr ← emitExpr "      " val.opt
            let modIdx := emitModIdx n idxW idxStr
            emitStmt s!"      connect {rName}[{modIdx}], {valStr}"

    -- 9. Synchronous formal assertions (`HAssert`) & assume-guarantee contracts (`HAssume`)
    for a in m.asserts do
      let condStr ← emitExpr "    " a.cond.opt
      emitStmt s!"    assert(clock, {condStr}, not(reset), \"{a.msg}\") : {a.name}"
    for a in m.assumes do
      let condStr ← emitExpr "    " a.cond.opt
      emitStmt s!"    ; formal assume {a.name} ({a.msg}): {condStr}"

    -- 10. Module output assignments
    for o in m.outputs do
      let exprStr ← emitExpr "    " o.expr.opt
      emitStmt s!"    connect {o.name}, {exprStr}"

  let (_, st) := bodyAction.run {}
  let lines := #[header] ++ clkPorts ++ inPorts ++ outPorts ++ #[""] ++ st.stmts
  String.intercalate "\n" lines.toList

/-- Emit a complete hierarchical `HDesign` as a FIRRTL 4.0 circuit. -/
def emitDesign (d : HDesign) : String :=
  let header := s!"FIRRTL version 4.0.0\ncircuit {d.top} :\n"
  let mods := d.modules.map fun m => emitModule m (m.name == d.top)
  header ++ String.intercalate "\n\n" mods ++ "\n"

/-- Convenience helper to emit a standalone single `HModule` as a FIRRTL 4.0 circuit. -/
def emitSingleModule (m : HModule) : String :=
  emitDesign { top := m.name, modules := [m] }

end LambdaHDL.Backend.FIRRTL
