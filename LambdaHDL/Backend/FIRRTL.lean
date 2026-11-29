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
    -- `rem` has width min(idxW, litW); pad to `bitsNeeded` first so `bits` never exceeds it
    s!"bits(pad(rem({ixExpr}, UInt<{max idxW bitsNeeded}>({n})), {bitsNeeded}), {bitsNeeded - 1}, 0)"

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
  | _, .bvShr (w := w) (sw := sw) a sh => do
    -- Saturate like `bvShl`: firtool rejects constant shift amounts >= 2^31
    let sa ← emitExpr indent a; let ssh ← emitExpr indent sh
    let w' := max w 1
    let shBits := min (max sw 1) (clog2 (w' + 1))
    let shLow := if sw <= shBits then ssh else s!"bits({ssh}, {shBits - 1}, 0)"
    return s!"mux(geq({ssh}, UInt<{max sw (clog2 (w' + 1))}>({w'})), UInt<{w'}>(0), dshr({sa}, {shLow}))"
  | _, .bvAshr (w := w) (sw := sw) a sh => do
    let sa ← emitExpr indent a; let ssh ← emitExpr indent sh
    let w' := max w 1
    let shBits := min (max sw 1) (clog2 (w' + 1))
    let shLow := if sw <= shBits then ssh else s!"bits({ssh}, {shBits - 1}, 0)"
    let fill := s!"asUInt(dshr(asSInt({sa}), UInt<{clog2 (w' + 1)}>({w' - 1})))"
    return s!"mux(geq({ssh}, UInt<{max sw (clog2 (w' + 1))}>({w'})), {fill}, asUInt(dshr(asSInt({sa}), {shLow})))"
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

private def concatBytesFirrtl (base : String) (nBytes : Nat) : String :=
  match nBytes with
  | 0 => "UInt<1>(0)"
  | 1 => s!"{base}[0]"
  | n + 1 =>
    (List.range n).foldl (fun acc i => s!"cat({base}[{i + 1}], {acc})") s!"{base}[0]"

private def isPureROM (mem : MemDecl) : Bool :=
  !mem.initData.isEmpty &&
    match mem.wEn.opt with
    | .litBit false => true
    | _             => false

/-- Emit one `HModule` in FIRRTL 4.0 syntax (`public module` when `isTop = true`).
    Supports both single-clock (`clock`/`reset`) and true multi-clock CDC modules (`m.allDomains`),
    2R1W multi-port memories (`extraReads`), byte-masked writes (`wStrb`), and pre-initialized ROMs (`initData`). -/
def emitModule (m : HModule) (isTop : Bool)
    (bbName : BlackBoxInst → String := (·.moduleName)) : String :=
  let header := s!"  {if isTop then "public " else ""}module {m.name} :"
  let clkPorts : Array String :=
    m.allDomains.toArray.flatMap fun dom => #[
      s!"    input {dom.clkName} : Clock",
      s!"    input {dom.rstName} : UInt<1>"
    ]
  let inPorts := m.inputs.toArray.map fun p => s!"    input {p.name} : {p.ty.toFirrtl}"
  let outPorts := m.outputs.toArray.map fun o => s!"    output {o.name} : {o.ty.toFirrtl}"

  let bodyAction : EmitM Unit := do
    -- 1. Registers (`regreset` for scalar AND `Vec n` registers, bound to their clock domain!)
    for r in m.regs do
      let dom := m.findDomain r.domain
      let rstExpr := if dom.resetActiveHigh then dom.rstName else s!"not({dom.rstName})"
      let initExpr ← emitInitVal "    " r.name r.ty r.init
      emitStmt s!"    regreset {r.name} : {r.ty.toFirrtl}, {dom.clkName}, {rstExpr}, {initExpr}"

    -- 2. Explicit Memories (`syncBRAM`, `combLUT`, 2R1W `extraReads`, byte-masked `wStrb`, and `initData` ROMs)
    for mem in m.mems do
      let dom := m.findDomain mem.domain
      let rstExpr := if dom.resetActiveHigh then dom.rstName else s!"not({dom.rstName})"
      let depth := 2 ^ mem.addrWidth
      let dw := max mem.dataWidth 1
      if isPureROM mem then
        emitStmt s!"    wire {mem.name}_rom : UInt<{dw}>[{depth}]"
        for i in [0:depth] do
          let v := mem.initData.getD i 0
          emitStmt s!"    connect {mem.name}_rom[{i}], UInt<{dw}>({v % (2 ^ dw)})"
        emitStmt s!"    wire {mem.name}_rdata : UInt<{dw}>"
        match mem.kind with
        | .syncBRAM =>
          emitStmt s!"    regreset {mem.name}_rdata_r : UInt<{dw}>, {dom.clkName}, {rstExpr}, UInt<{dw}>(0)"
          emitStmt s!"    connect {mem.name}_rdata, {mem.name}_rdata_r"
        | .combLUT => pure ()
        for rp in mem.extraReads do
          emitStmt s!"    wire {mem.name}_{rp.suffix}_rdata : UInt<{dw}>"
          match mem.kind with
          | .syncBRAM =>
            emitStmt s!"    regreset {mem.name}_{rp.suffix}_rdata_r : UInt<{dw}>, {dom.clkName}, {rstExpr}, UInt<{dw}>(0)"
            emitStmt s!"    connect {mem.name}_{rp.suffix}_rdata, {mem.name}_{rp.suffix}_rdata_r"
          | .combLUT => pure ()
      else
        -- Use `read-latency => 0` + explicit output latch register for `.syncBRAM` so CIRCT `firtool`
        -- ALWAYS emits true read-first (`rdata_r <= mem[r_addr]`) matching Lean, SMT2, CppSim, and Direct SV
        -- even on simultaneous same-address read+write collisions!
        let byteMasked := mem.wStrb.isSome && (mem.dataWidth % 8 == 0) && (mem.dataWidth >= 8)
        let nBytes := max (mem.dataWidth / 8) 1
        let dataTyStr := if byteMasked then s!"UInt<8>[{nBytes}]" else s!"UInt<{dw}>"
        emitStmt s!"    mem {mem.name} :"
        emitStmt s!"      data-type => {dataTyStr}"
        emitStmt s!"      depth => {depth}"
        emitStmt s!"      read-latency => 0"
        emitStmt s!"      write-latency => 1"
        emitStmt s!"      reader => r"
        for rp in mem.extraReads do
          emitStmt s!"      reader => r_{rp.suffix}"
        emitStmt s!"      writer => w"
        emitStmt s!"      read-under-write => old"
        let rDataExpr := if byteMasked then concatBytesFirrtl s!"{mem.name}.r.data" nBytes else s!"{mem.name}.r.data"
        emitStmt s!"    wire {mem.name}_rdata : UInt<{dw}>"
        match mem.kind with
        | .syncBRAM =>
          emitStmt s!"    regreset {mem.name}_rdata_r : UInt<{dw}>, {dom.clkName}, {rstExpr}, UInt<{dw}>(0)"
          emitStmt s!"    connect {mem.name}_rdata, {mem.name}_rdata_r"
        | .combLUT =>
          emitStmt s!"    connect {mem.name}_rdata, {rDataExpr}"
        for rp in mem.extraReads do
          let rpExpr := if byteMasked then concatBytesFirrtl s!"{mem.name}.r_{rp.suffix}.data" nBytes
                        else s!"{mem.name}.r_{rp.suffix}.data"
          emitStmt s!"    wire {mem.name}_{rp.suffix}_rdata : UInt<{dw}>"
          match mem.kind with
          | .syncBRAM =>
            emitStmt s!"    regreset {mem.name}_{rp.suffix}_rdata_r : UInt<{dw}>, {dom.clkName}, {rstExpr}, UInt<{dw}>(0)"
            emitStmt s!"    connect {mem.name}_{rp.suffix}_rdata, {mem.name}_{rp.suffix}_rdata_r"
          | .combLUT =>
            emitStmt s!"    connect {mem.name}_{rp.suffix}_rdata, {rpExpr}"

    -- 3. Pre-declare local wires so expressions can reference them cleanly
    for w in m.wires do
      emitStmt s!"    wire {w.name} : {w.ty.toFirrtl}"

    -- 4. True hierarchical submodule instances (`inst`) + external BlackBoxes (`extmodule`)
    for sub in m.submods do
      emitStmt s!"    inst {sub.instName} of {sub.moduleName}"
      emitStmt s!"    connect {sub.instName}.{m.domain.clkName}, {m.domain.clkName}"
      emitStmt s!"    connect {sub.instName}.{m.domain.rstName}, {m.domain.rstName}"
      for op in sub.outPorts do
        emitStmt s!"    node {sub.instName}_{op.name} = {sub.instName}.{op.name}"
    for bb in m.blackboxes do
      emitStmt s!"    inst {bb.instName} of {bbName bb}"
      if bb.hasClock then
        emitStmt s!"    connect {bb.instName}.{m.domain.clkName}, {m.domain.clkName}"
        emitStmt s!"    connect {bb.instName}.{m.domain.rstName}, {m.domain.rstName}"
      for (cp, dName) in bb.clockPorts do
        emitStmt s!"    connect {bb.instName}.{cp}, {(m.findDomain dName).clkName}"
      for op in bb.outPorts do
        emitStmt s!"    node {bb.instName}_{op.name} = {bb.instName}.{op.name}"

    -- 5. Connect local wires (after verified `HExpr.opt`)
    for w in m.wires do
      let exprStr ← emitExpr "    " w.expr.opt
      emitStmt s!"    connect {w.name}, {exprStr}"

    -- 6. Connect submodule & blackbox inputs
    for sub in m.submods do
      for iw in sub.inWires do
        let exprStr ← emitExpr "    " iw.expr.opt
        emitStmt s!"    connect {sub.instName}.{iw.portName}, {exprStr}"
    for bb in m.blackboxes do
      for iw in bb.inWires do
        let exprStr ← emitExpr "    " iw.expr.opt
        emitStmt s!"    connect {bb.instName}.{iw.portName}, {exprStr}"

    -- 7. Connect memory ports
    for mem in m.mems do
      let dom := m.findDomain mem.domain
      let rAddrStr ← emitExpr "    " mem.rAddr.opt
      if isPureROM mem then
        match mem.kind, mem.rEn.opt with
        | .syncBRAM, .litBit true =>
          emitStmt s!"    connect {mem.name}_rdata_r, {mem.name}_rom[{rAddrStr}]"
        | .syncBRAM, rEnOpt =>
          let rEnStr ← emitExpr "    " rEnOpt
          emitStmt s!"    when {rEnStr} :"
          emitStmt s!"      connect {mem.name}_rdata_r, {mem.name}_rom[{rAddrStr}]"
        | .combLUT, _ =>
          emitStmt s!"    connect {mem.name}_rdata, {mem.name}_rom[{rAddrStr}]"
        for rp in mem.extraReads do
          let rpAddrStr ← emitExpr "    " rp.rAddr.opt
          match mem.kind, rp.rEn.opt with
          | .syncBRAM, .litBit true =>
            emitStmt s!"    connect {mem.name}_{rp.suffix}_rdata_r, {mem.name}_rom[{rpAddrStr}]"
          | .syncBRAM, rEnOpt =>
            let rEnStr ← emitExpr "    " rEnOpt
            emitStmt s!"    when {rEnStr} :"
            emitStmt s!"      connect {mem.name}_{rp.suffix}_rdata_r, {mem.name}_rom[{rpAddrStr}]"
          | .combLUT, _ =>
            emitStmt s!"    connect {mem.name}_{rp.suffix}_rdata, {mem.name}_rom[{rpAddrStr}]"
      else
        let wEnStr   ← emitExpr "    " mem.wEn.opt
        let wAddrStr ← emitExpr "    " mem.wAddr.opt
        let wDataStr ← emitExpr "    " mem.wData.opt
        let byteMasked := mem.wStrb.isSome && (mem.dataWidth % 8 == 0) && (mem.dataWidth >= 8)
        let nBytes := max (mem.dataWidth / 8) 1
        emitStmt s!"    connect {mem.name}.r.clk, {dom.clkName}"
        emitStmt s!"    connect {mem.name}.r.en, UInt<1>(1)"
        emitStmt s!"    connect {mem.name}.r.addr, {rAddrStr}"
        let rDataExpr := if byteMasked then concatBytesFirrtl s!"{mem.name}.r.data" nBytes else s!"{mem.name}.r.data"
        match mem.kind, mem.rEn.opt with
        | .syncBRAM, .litBit true =>
          emitStmt s!"    connect {mem.name}_rdata_r, {rDataExpr}"
        | .syncBRAM, rEnOpt =>
          let rEnStr ← emitExpr "    " rEnOpt
          emitStmt s!"    when {rEnStr} :"
          emitStmt s!"      connect {mem.name}_rdata_r, {rDataExpr}"
        | .combLUT, _ => pure ()
        for rp in mem.extraReads do
          let rpAddrStr ← emitExpr "    " rp.rAddr.opt
          let rpExpr := if byteMasked then concatBytesFirrtl s!"{mem.name}.r_{rp.suffix}.data" nBytes
                        else s!"{mem.name}.r_{rp.suffix}.data"
          emitStmt s!"    connect {mem.name}.r_{rp.suffix}.clk, {dom.clkName}"
          emitStmt s!"    connect {mem.name}.r_{rp.suffix}.en, UInt<1>(1)"
          emitStmt s!"    connect {mem.name}.r_{rp.suffix}.addr, {rpAddrStr}"
          match mem.kind, rp.rEn.opt with
          | .syncBRAM, .litBit true =>
            emitStmt s!"    connect {mem.name}_{rp.suffix}_rdata_r, {rpExpr}"
          | .syncBRAM, rEnOpt =>
            let rEnStr ← emitExpr "    " rEnOpt
            emitStmt s!"    when {rEnStr} :"
            emitStmt s!"      connect {mem.name}_{rp.suffix}_rdata_r, {rpExpr}"
          | .combLUT, _ => pure ()
        emitStmt s!"    connect {mem.name}.w.clk, {dom.clkName}"
        emitStmt s!"    connect {mem.name}.w.en, {wEnStr}"
        emitStmt s!"    connect {mem.name}.w.addr, {wAddrStr}"
        match mem.wStrb with
        | some strbExpr =>
          if byteMasked then
            let strbStr ← emitExpr "    " strbExpr.opt
            let wdNode ← freshName s!"{mem.name}_wd"
            let wsNode ← freshName s!"{mem.name}_ws"
            emitStmt s!"    node {wdNode} = {wDataStr}"
            emitStmt s!"    node {wsNode} = {strbStr}"
            for b in [0:nBytes] do
              emitStmt s!"    connect {mem.name}.w.mask[{b}], bits({wsNode}, {b}, {b})"
              emitStmt s!"    connect {mem.name}.w.data[{b}], bits({wdNode}, {b * 8 + 7}, {b * 8})"
          else
            emitStmt s!"    connect {mem.name}.w.mask, UInt<1>(1)"
            emitStmt s!"    connect {mem.name}.w.data, {wDataStr}"
        | none =>
          emitStmt s!"    connect {mem.name}.w.mask, UInt<1>(1)"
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
      -- Enable = "not in reset", respecting reset polarity (active-low: enable = rst_n)
      let enExpr := if m.domain.resetActiveHigh then s!"not({m.domain.rstName})" else m.domain.rstName
      emitStmt s!"    assert({m.domain.clkName}, {condStr}, {enExpr}, \"{a.msg}\") : {a.name}"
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

private def emitExtModule (clkName rstName : String) (bb : BlackBoxInst) (firName : String) : String := Id.run do
  let mut lines : Array String := #[s!"  extmodule {firName} :"]
  if bb.hasClock then
    lines := lines.push s!"    input {clkName} : Clock"
    lines := lines.push s!"    input {rstName} : UInt<1>"
  for (cp, _) in bb.clockPorts do
    lines := lines.push s!"    input {cp} : Clock"
  for iw in bb.inWires do
    lines := lines.push s!"    input {iw.portName} : {iw.ty.toFirrtl}"
  for op in bb.outPorts do
    lines := lines.push s!"    output {op.name} : {op.ty.toFirrtl}"
  lines := lines.push s!"    defname = {bb.moduleName}"
  for (pk, pv) in bb.params do
    lines := lines.push s!"    parameter {pk} = {pv}"
  String.intercalate "\n" lines.toList

/-- Emit a complete hierarchical `HDesign` as a FIRRTL 4.0 circuit (including `extmodule` BlackBoxes!). -/
def emitDesign (d : HDesign) : String :=
  let header := s!"FIRRTL version 4.0.0\ncircuit {d.top} :\n"
  -- One `extmodule` per DISTINCT (primitive, parameter set): FIRRTL parameters live on the
  -- extmodule, so instances with different parameters need different FIRRTL names (all with
  -- `defname = <primitive>`); the first parameter set keeps the plain primitive name.
  let (keys, extMods) := d.modules.foldl (fun (acc : List ((String × List (String × String)) × String) × List String) m =>
    m.blackboxes.foldl (fun (seen, out) bb =>
      let key := (bb.moduleName, bb.params)
      if seen.any (·.1 == key) then (seen, out)
      else
        let k := (seen.filter (·.1.1 == bb.moduleName)).length
        let firName := if k == 0 then bb.moduleName else s!"{bb.moduleName}_lhdl_p{k}"
        (seen ++ [(key, firName)], out ++ [emitExtModule m.domain.clkName m.domain.rstName bb firName])) acc) ([], [])
  let bbName (bb : BlackBoxInst) : String :=
    ((keys.find? (·.1 == (bb.moduleName, bb.params))).map (·.2)).getD bb.moduleName
  let mods := d.modules.map fun m => emitModule m (m.name == d.top) bbName
  header ++ String.intercalate "\n\n" (extMods ++ mods) ++ "\n"

/-- Convenience helper to emit a standalone single `HModule` as a FIRRTL 4.0 circuit. -/
def emitSingleModule (m : HModule) : String :=
  emitDesign { top := m.name, modules := [m] }

end LambdaHDL.Backend.FIRRTL
