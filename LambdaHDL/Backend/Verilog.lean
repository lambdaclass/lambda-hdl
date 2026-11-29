import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Standalone Hierarchical SystemVerilog Emitter (`LambdaHDL.Backend.Verilog`)

Emits clean, synthesizable, hierarchical SystemVerilog directly from `LambdaHDL` IR
(without requiring external tools, compatible with Verilator, Yosys `synth_xilinx`,
and iverilog):
- Runs the unconditionally verified `HExpr.opt` pass before emission
- True hierarchical module definitions + `ChildMod u_inst (...)` instantiations
- Flattens `Vec n` module ports (`port_0`, `port_1`, ...) to match `firtool` port ABI
  and maximize Yosys/Verilator compatibility, while using clean unpacked arrays internally
- Xilinx/FPGA-ready `syncBRAM` (no reset on memory array -> infers `RAMB18E1`)
  and `combLUT` (combinational read -> distributed LUTRAM)
- Guarded atomic `if (guard) begin ... end` blocks inside `always_ff @(posedge clock)`
-/

namespace LambdaHDL.Backend.Verilog

private structure EmitState where
  nextId : Nat := 0
  decls  : Array String := #[]
  assigns : Array String := #[]

private abbrev EmitM := StateM EmitState

private def freshName (pfx : String) : EmitM String := do
  let st ← get
  set { st with nextId := st.nextId + 1 }
  return s!"_{pfx}_{st.nextId}"

private def emitDecl (s : String) : EmitM Unit :=
  modify fun st => { st with decls := st.decls.push s }

private def emitAssign (s : String) : EmitM Unit :=
  modify fun st => { st with assigns := st.assigns.push s }

private def clog2 (n : Nat) : Nat :=
  if n <= 1 then 1 else Nat.log2 (n - 1) + 1

private def isPow2 (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

private def svReservedKeywords : List String :=
  ["buf", "bufif0", "bufif1", "not", "notif0", "notif1", "and", "nand", "or", "nor",
   "xor", "xnor", "wire", "reg", "logic", "bit", "byte", "int", "integer", "signed",
   "unsigned", "input", "output", "inout", "module", "endmodule", "assign", "always",
   "always_ff", "always_comb", "initial", "begin", "end", "if", "else", "case",
   "default", "for", "while", "repeat", "forever", "function", "task", "return",
   "parameter", "localparam", "genvar", "generate", "endgenerate", "struct", "enum",
   "typedef", "union", "package", "import", "export", "interface", "class", "void",
   "string", "const", "static", "automatic", "ref", "var", "type", "edge", "posedge",
   "negedge", "time", "real", "event", "table", "primitive", "config", "assert"]

/-- Escape SystemVerilog reserved keywords (such as `buf`, `not`, `and`) safely. -/
def svIdent (name : String) : String :=
  if svReservedKeywords.contains name then s!"_sv_{name}" else name

/-- Flattened scalar port declarations for any `HType` (matches `firtool` `_0`, `_1`, ... ABI). -/
private def flattenPorts (dir : String) (baseName : String) : HType → List String
  | .bit => [s!"  {dir} logic {svIdent baseName}"]
  | .bv w =>
    let tyStr := if w <= 1 then "logic" else s!"logic [{w - 1}:0]"
    [s!"  {dir} {tyStr} {svIdent baseName}"]
  | .vec n el =>
    (List.range n).flatMap fun i => flattenPorts dir s!"{baseName}_{i}" el

/-- Declare a local SystemVerilog variable/array for an `HType`. -/
private def svVarDecl (name : String) : HType → String
  | .bit      => s!"  logic {svIdent name};"
  | .bv w     => if w <= 1 then s!"  logic {svIdent name};" else s!"  logic [{w - 1}:0] {svIdent name};"
  | .vec n el =>
    let dims := collectDims (.vec n el)
    s!"  {el.toSVScalar} {svIdent name} {dims};"
where
  collectDims : HType → String
    | .vec n el =>
      let rest := collectDims el
      if rest.isEmpty then s!"[0:{n - 1}]" else s!"[0:{n - 1}]{rest}"
    | _ => ""

/-- Declare an internal temporary that is ALWAYS a packed vector (`logic [w-1:0]`, even for
    `w = 1`) so part-selects such as `tmp[0:0]` on it are legal SystemVerilog. -/
private def svTmpDecl (name : String) (w : Nat) : String :=
  s!"  logic [{max w 1 - 1}:0] {svIdent name};"

/-- Emit reset assignment lines for any `HType` value (scalar or `Vec n`). -/
private def emitResetAssigns (indent : String) (lhs : String) : (t : HType) → t.denote → List String
  | .bit, b  => [s!"{indent}{lhs} <= 1'b{if b then 1 else 0};"]
  | .bv w, v => [s!"{indent}{lhs} <= {max w 1}'d{v.toNat};"]
  | .vec n el, fn =>
    (List.finRange n).flatMap fun i =>
      emitResetAssigns indent s!"{lhs}[{i.val}]" el (fn i)

/-- Emit index modulo `n` in SystemVerilog (always binds wide expressions to a temp wire so
    part-selects are 100% valid IEEE 1800-2017 SystemVerilog in Yosys and Verilator!). -/
private def emitModIdx (n idxW : Nat) (ixExpr : String) : EmitM String := do
  -- The returned index is ALWAYS exactly `clog2 n` bits wide (lint-clean: no WIDTH warnings).
  let idxW := max idxW 1
  if n <= 1 then
    return "1'b0"
  else if isPow2 n then
    let b := clog2 n
    let tmp ← freshName "mi"
    emitDecl (svTmpDecl tmp idxW)
    emitAssign s!"  assign {tmp} = {ixExpr};"
    if idxW == b then return tmp
    else if idxW > b then return s!"{tmp}[{b - 1}:0]"
    else return s!"\{{b - idxW}'d0, {tmp}}"
  else
    -- Bind the index to an `idxW`-wide temp FIRST so carries of e.g. `a + b` are truncated to
    -- `idxW` bits (as in Lean `BitVec` semantics), then reduce `% n` at a fixed width.
    let b := clog2 n
    let cw := max idxW b
    let tmp ← freshName "mi"
    emitDecl (svTmpDecl tmp idxW)
    emitAssign s!"  assign {tmp} = {ixExpr};"
    let ext := if cw == idxW then tmp else s!"\{{cw - idxW}'d0, {tmp}}"
    let rem ← freshName "mr"
    emitDecl (svTmpDecl rem cw)
    emitAssign s!"  assign {rem} = {ext} % {cw}'d{n};"
    if cw == b then return rem else return s!"{rem}[{b - 1}:0]"

private def resetCond (dom : ClockDomain) : String :=
  if dom.resetActiveHigh then dom.rstName else s!"!{dom.rstName}"

private def notResetCond (dom : ClockDomain) : String :=
  if dom.resetActiveHigh then s!"!{dom.rstName}" else dom.rstName

/-- Emit a SystemVerilog expression for an already-optimized `HExpr`. -/
private partial def emitExpr : {t : HType} → HExpr t → EmitM String
  | _, .litBit b => return if b then "1'b1" else "1'b0"
  | _, .litBV (w := w) v => return s!"{max w 1}'d{v.toNat}"
  | _, .ref _ name => return svIdent name
  | _, .bNot a => do return s!"(!({← emitExpr a}))"
  | _, .bAnd a b => do return s!"(({← emitExpr a}) & ({← emitExpr b}))"
  | _, .bOr a b => do return s!"(({← emitExpr a}) | ({← emitExpr b}))"
  | _, .bXor a b => do return s!"(({← emitExpr a}) ^ ({← emitExpr b}))"
  | _, .bvAdd a b => do return s!"(({← emitExpr a}) + ({← emitExpr b}))"
  | _, .bvSub a b => do return s!"(({← emitExpr a}) - ({← emitExpr b}))"
  | _, .bvMul a b => do return s!"(({← emitExpr a}) * ({← emitExpr b}))"
  | _, .bvAnd a b => do return s!"(({← emitExpr a}) & ({← emitExpr b}))"
  | _, .bvOr a b => do return s!"(({← emitExpr a}) | ({← emitExpr b}))"
  | _, .bvXor a b => do return s!"(({← emitExpr a}) ^ ({← emitExpr b}))"
  | _, .bvNot a => do return s!"(~({← emitExpr a}))"
  | _, .bvShl a sh => do return s!"(({← emitExpr a}) << ({← emitExpr sh}))"
  | _, .bvShr a sh => do return s!"(({← emitExpr a}) >> ({← emitExpr sh}))"
  | _, .bvAshr a sh => do return s!"($unsigned($signed({← emitExpr a}) >>> ({← emitExpr sh})))"
  | _, .bvEq a b => do return s!"(({← emitExpr a}) == ({← emitExpr b}))"
  | _, .bvUlt a b => do return s!"(({← emitExpr a}) < ({← emitExpr b}))"
  | _, .bvSlt a b => do return s!"($signed({← emitExpr a}) < $signed({← emitExpr b}))"
  | _, .bvSlice (w := w) a lo len => do
    let sa ← emitExpr a
    let len' := max len 1
    if lo >= w then
      return s!"{len'}'d0"
    else if lo + len' <= w then
      -- Bind non-identifier expression to a temporary wire so part-select is always valid SV
      let tmp ← freshName "sl"
      emitDecl (svTmpDecl tmp w)
      emitAssign s!"  assign {tmp} = {sa};"
      return s!"{tmp}[{lo + len' - 1}:{lo}]"
    else
      let tmp ← freshName "sl"
      emitDecl (svTmpDecl tmp w)
      emitAssign s!"  assign {tmp} = {sa};"
      let padW := lo + len' - w
      return s!"\{{padW}'d0, {tmp}[{w - 1}:{lo}]}"
  | _, .bvCat hi lo => do
    let shi ← emitExpr hi; let slo ← emitExpr lo
    return s!"\{{shi}, {slo}}"
  | _, .bvZext (w := w) a outW => do
    let sa ← emitExpr a
    let w' := max w 1
    let ow := max outW 1
    if ow == w' then return sa
    else if ow > w' then return s!"\{{ow - w'}'d0, {sa}}"
    else
      let tmp ← freshName "zx"
      emitDecl (svTmpDecl tmp w')
      emitAssign s!"  assign {tmp} = {sa};"
      return s!"{tmp}[{ow - 1}:0]"
  | _, .bvSext (w := w) a outW => do
    let sa ← emitExpr a
    let w' := max w 1
    let ow := max outW 1
    if ow == w' then return sa
    else if ow > w' then
      let tmp ← freshName "sx"
      emitDecl (svTmpDecl tmp w')
      emitAssign s!"  assign {tmp} = {sa};"
      let rep := ow - w'
      return s!"\{\{{rep}\{{tmp}[{w' - 1}]}}, {tmp}}"
    else
      let tmp ← freshName "sx"
      emitDecl (svTmpDecl tmp w')
      emitAssign s!"  assign {tmp} = {sa};"
      return s!"{tmp}[{ow - 1}:0]"
  | _, .mux (t := t) c tV fV => do
    let sc ← emitExpr c; let st ← emitExpr tV; let sf ← emitExpr fV
    match t with
    | .vec n el =>
      let tmp ← freshName "vmux"
      emitDecl (svVarDecl tmp (.vec n el))
      for i in [0:n] do
        emitAssign s!"  assign {tmp}[{i}] = ({sc}) ? ({st}[{i}]) : ({sf}[{i}]);"
      return tmp
    | _ => return s!"(({sc}) ? ({st}) : ({sf}))"
  | _, .vecLit (n := n) (el := el) elems => do
    let tmp ← freshName "vec"
    emitDecl (svVarDecl tmp (.vec n el))
    for i in List.finRange n do
      let se ← emitExpr (elems i)
      emitAssign s!"  assign {tmp}[{i.val}] = {se};"
    return tmp
  | _, .vecGet v i => do
    let sv ← emitExpr v
    return s!"{sv}[{i.val}]"
  | _, .vecIdx (n := n) (idxW := idxW) _ v ix => do
    let sv ← emitExpr v
    let six ← emitExpr ix
    let modIdx ← emitModIdx n idxW six
    return s!"{sv}[{modIdx}]"

/-- Emit flattened port connections for a submodule instantiation. -/
private def flattenPortConns (portName : String) (exprName : String) : HType → List String
  | .bit  => [s!"    .{portName}({exprName})"]
  | .bv _ => [s!"    .{portName}({exprName})"]
  | .vec n el =>
    (List.range n).flatMap fun i =>
      flattenPortConns s!"{portName}_{i}" s!"{exprName}[{i}]" el

/-- Emit internal array bridge assignments for `Vec` input ports (`arr[i] = port_i`). -/
private def emitVecInputBridge (arrExpr : String) (portName : String) : HType → List String
  | .bit  => [s!"  assign {arrExpr} = {portName};"]
  | .bv _ => [s!"  assign {arrExpr} = {portName};"]
  | .vec n el =>
    (List.range n).flatMap fun i =>
      emitVecInputBridge s!"{arrExpr}[{i}]" s!"{portName}_{i}" el

/-- Emit internal array bridge assignments for `Vec` output ports (`port_i = arr[i]`). -/
private def emitVecOutputBridge (portName : String) (arrExpr : String) : HType → List String
  | .bit  => [s!"  assign {portName} = {arrExpr};"]
  | .bv _ => [s!"  assign {portName} = {arrExpr};"]
  | .vec n el =>
    (List.range n).flatMap fun i =>
      emitVecOutputBridge s!"{portName}_{i}" s!"{arrExpr}[{i}]" el

private def isPureROM (mem : MemDecl) : Bool :=
  !mem.initData.isEmpty &&
    match mem.wEn.opt with
    | .litBit false => true
    | _             => false

/-- Emit a single `HModule` as synthesizable SystemVerilog (supports single-clock AND true
    multi-clock CDC domains with `ASYNC_REG`, 2R1W memories, byte-masked writes, and ROMs!). -/
def emitModule (m : HModule) : String :=
  let clkPorts := m.allDomains.flatMap fun dom => [
    s!"  input  logic {dom.clkName}",
    s!"  input  logic {dom.rstName}"
  ]
  let inPorts  := m.inputs.flatMap fun p => flattenPorts "input " p.name p.ty
  let outPorts := m.outputs.flatMap fun o => flattenPorts "output" o.name o.ty
  let allPorts := clkPorts ++ inPorts ++ outPorts
  let header   := s!"module {m.name} (\n" ++ String.intercalate ",\n" allPorts ++ "\n);"

  let bodyAction : EmitM (Array String) := do
    let mut seqLines : Array String := #[]
    let mut subLines : Array String := #[]
    let mut memLines : Array String := #[]

    -- 1. Internal array adapters for `Vec` input ports
    for p in m.inputs do
      match p.ty with
      | .vec _ _ =>
        emitDecl (svVarDecl p.name p.ty)
        for l in emitVecInputBridge p.name p.name p.ty do
          emitAssign l
      | _ => pure ()

    -- 2. Register declarations (annotating explicit CDC synchronizer flops with `ASYNC_REG`!)
    for r in m.regs do
      if r.cdcSync then
        emitDecl s!"  (* ASYNC_REG = \"TRUE\" *) {(svVarDecl r.name r.ty).trimAscii.toString}"
      else
        emitDecl (svVarDecl r.name r.ty)

    -- 3. Local wire declarations
    for w in m.wires do
      emitDecl (svVarDecl w.name w.ty)

    -- 4. Memory declarations + optional ROM `initial` contents + multi-port read registers
    for mem in m.mems do
      let depth := 2 ^ mem.addrWidth
      let dw := max mem.dataWidth 1
      emitDecl s!"  logic [{dw - 1}:0] {mem.name} [0:{depth - 1}];"
      emitDecl s!"  logic [{dw - 1}:0] {mem.name}_rdata;"
      for rp in mem.extraReads do
        emitDecl s!"  logic [{dw - 1}:0] {mem.name}_{rp.suffix}_rdata;"
      if !mem.initData.isEmpty then
        memLines := memLines.push "  initial begin"
        for i in [0:depth] do
          let v := mem.initData.getD i 0
          memLines := memLines.push s!"    {mem.name}[{i}] = {dw}'d{v % (2 ^ dw)};"
        memLines := memLines.push "  end"

    -- 5. Submodule & external BlackBox output wires + hierarchical instantiations
    for sub in m.submods do
      for op in sub.outPorts do
        emitDecl (svVarDecl s!"{sub.instName}_{op.name}" op.ty)
      let mut conns : List String := [
        s!"    .{m.domain.clkName}({m.domain.clkName})",
        s!"    .{m.domain.rstName}({m.domain.rstName})"
      ]
      for iw in sub.inWires do
        let exprStr ← emitExpr iw.expr.opt
        conns := conns ++ flattenPortConns iw.portName exprStr iw.ty
      for op in sub.outPorts do
        conns := conns ++ flattenPortConns op.name s!"{sub.instName}_{op.name}" op.ty
      subLines := subLines.push s!"  {sub.moduleName} {sub.instName} (\n{String.intercalate ",\n" conns}\n  );"
    for bb in m.blackboxes do
      for op in bb.outPorts do
        emitDecl (svVarDecl s!"{bb.instName}_{op.name}" op.ty)
      let mut conns : List String :=
        if bb.hasClock then [
          s!"    .{m.domain.clkName}({m.domain.clkName})",
          s!"    .{m.domain.rstName}({m.domain.rstName})"
        ] else []
      for (cp, dName) in bb.clockPorts do
        conns := conns ++ [s!"    .{cp}({(m.findDomain dName).clkName})"]
      for iw in bb.inWires do
        let exprStr ← emitExpr iw.expr.opt
        conns := conns ++ flattenPortConns iw.portName exprStr iw.ty
      for op in bb.outPorts do
        conns := conns ++ flattenPortConns op.name s!"{bb.instName}_{op.name}" op.ty
      let paramStr :=
        if bb.params.isEmpty then ""
        else
          let ps := bb.params.map fun (k, v) => s!".{k}({v})"
          s!" #({String.intercalate ", " ps})"
      subLines := subLines.push s!"  {bb.moduleName}{paramStr} {bb.instName} (\n{String.intercalate ",\n" conns}\n  );"

    -- 6. Local wire assignments
    for w in m.wires do
      let exprStr ← emitExpr w.expr.opt
      let wId := svIdent w.name
      match w.ty with
      | .vec n _ =>
        for i in [0:n] do
          emitAssign s!"  assign {wId}[{i}] = {exprStr}[{i}];"
      | _ =>
        emitAssign s!"  assign {wId} = {exprStr};"

    -- 7. Memory read/write logic (supports 2R1W `extraReads`, byte-masked `wStrb`, and `initData` ROMs!)
    for mem in m.mems do
      let dom := m.findDomain mem.domain
      let dw := max mem.dataWidth 1
      let rAddrStr ← emitExpr mem.rAddr.opt
      let rEnStr   ← emitExpr mem.rEn.opt
      let wEnStr   ← emitExpr mem.wEn.opt
      let wAddrStr ← emitExpr mem.wAddr.opt
      let wDataStr ← emitExpr mem.wData.opt
      let romOnly  := isPureROM mem
      let nBytes   := max (mem.dataWidth / 8) 1
      let byteMasked := mem.wStrb.isSome && (mem.dataWidth % 8 == 0) && (mem.dataWidth >= 8)
      let mut strbTmp := ""
      let mut wdTmp := wDataStr
      if byteMasked then
        if let some strbExpr := mem.wStrb then
          let sStr ← emitExpr strbExpr.opt
          strbTmp ← freshName s!"{mem.name}_ws"
          emitDecl (svTmpDecl strbTmp nBytes)
          emitAssign s!"  assign {strbTmp} = {sStr};"
          wdTmp ← freshName s!"{mem.name}_wd"
          emitDecl (svTmpDecl wdTmp dw)
          emitAssign s!"  assign {wdTmp} = {wDataStr};"
      match mem.kind with
      | .syncBRAM =>
        memLines := memLines.push s!"  always_ff @(posedge {dom.clkName}) begin"
        if romOnly then
          memLines := memLines.push s!"    if ({resetCond dom}) begin"
          memLines := memLines.push s!"      {mem.name}_rdata <= {dw}'d0;"
          for rp in mem.extraReads do
            memLines := memLines.push s!"      {mem.name}_{rp.suffix}_rdata <= {dw}'d0;"
          memLines := memLines.push "    end else begin"
          match mem.rEn.opt with
          | .litBit true =>
            memLines := memLines.push s!"      {mem.name}_rdata <= {mem.name}[{rAddrStr}];"
          | _ =>
            memLines := memLines.push s!"      if ({rEnStr}) {mem.name}_rdata <= {mem.name}[{rAddrStr}];"
          for rp in mem.extraReads do
            let rpAddr ← emitExpr rp.rAddr.opt
            match rp.rEn.opt with
            | .litBit true =>
              memLines := memLines.push s!"      {mem.name}_{rp.suffix}_rdata <= {mem.name}[{rpAddr}];"
            | _ =>
              let rpEn ← emitExpr rp.rEn.opt
              memLines := memLines.push s!"      if ({rpEn}) {mem.name}_{rp.suffix}_rdata <= {mem.name}[{rpAddr}];"
          memLines := memLines.push "    end"
        else
          memLines := memLines.push s!"    if ({wEnStr}) begin"
          if byteMasked then
            for b in [0:nBytes] do
              memLines := memLines.push s!"      if ({strbTmp}[{b}]) {mem.name}[{wAddrStr}][{b * 8 + 7}:{b * 8}] <= {wdTmp}[{b * 8 + 7}:{b * 8}];"
          else
            memLines := memLines.push s!"      {mem.name}[{wAddrStr}] <= {wDataStr};"
          memLines := memLines.push "    end"
          -- Registered read outputs are cleared by reset (Lean/CppSim/SMT2: latch starts at 0)
          memLines := memLines.push s!"    if ({resetCond dom}) begin"
          memLines := memLines.push s!"      {mem.name}_rdata <= {dw}'d0;"
          for rp in mem.extraReads do
            memLines := memLines.push s!"      {mem.name}_{rp.suffix}_rdata <= {dw}'d0;"
          memLines := memLines.push "    end else begin"
          match mem.rEn.opt with
          | .litBit true =>
            memLines := memLines.push s!"      {mem.name}_rdata <= {mem.name}[{rAddrStr}];"
          | _ =>
            memLines := memLines.push s!"      if ({rEnStr}) {mem.name}_rdata <= {mem.name}[{rAddrStr}];"
          for rp in mem.extraReads do
            let rpAddr ← emitExpr rp.rAddr.opt
            match rp.rEn.opt with
            | .litBit true =>
              memLines := memLines.push s!"      {mem.name}_{rp.suffix}_rdata <= {mem.name}[{rpAddr}];"
            | _ =>
              let rpEn ← emitExpr rp.rEn.opt
              memLines := memLines.push s!"      if ({rpEn}) {mem.name}_{rp.suffix}_rdata <= {mem.name}[{rpAddr}];"
          memLines := memLines.push "    end"
        memLines := memLines.push "  end"
      | .combLUT =>
        if !romOnly then
          memLines := memLines.push s!"  always_ff @(posedge {dom.clkName}) begin"
          memLines := memLines.push s!"    if ({wEnStr}) begin"
          if byteMasked then
            for b in [0:nBytes] do
              memLines := memLines.push s!"      if ({strbTmp}[{b}]) {mem.name}[{wAddrStr}][{b * 8 + 7}:{b * 8}] <= {wdTmp}[{b * 8 + 7}:{b * 8}];"
          else
            memLines := memLines.push s!"      {mem.name}[{wAddrStr}] <= {wDataStr};"
          memLines := memLines.push "    end"
          memLines := memLines.push "  end"
        emitAssign s!"  assign {mem.name}_rdata = {mem.name}[{rAddrStr}];"
        for rp in mem.extraReads do
          let rpAddr ← emitExpr rp.rAddr.opt
          emitAssign s!"  assign {mem.name}_{rp.suffix}_rdata = {mem.name}[{rpAddr}];"

    -- 8. Sequential blocks: ONE `always_ff @(posedge dom.clkName)` per clock domain!
    for dom in m.allDomains do
      let domRegs  := m.regs.filter  fun r => (m.findDomain r.domain).name == dom.name
      let domRules := m.rules.filter fun r => (m.findDomain r.domain).name == dom.name
      if !domRegs.isEmpty then
        seqLines := seqLines.push s!"  always_ff @(posedge {dom.clkName}) begin"
        seqLines := seqLines.push s!"    if ({resetCond dom}) begin"
        for r in domRegs do
          for l in emitResetAssigns "      " (svIdent r.name) r.ty r.init do
            seqLines := seqLines.push l
        seqLines := seqLines.push "    end else begin"
        for rule in domRules do
          let gOpt := rule.guard.opt
          match gOpt with
          | .litBit false => pure ()
          | .litBit true =>
            seqLines := seqLines.push s!"      // rule: {rule.name}"
            for upd in rule.updates do
              match upd with
              | .setReg rName ty val =>
                let vStr ← emitExpr val.opt
                let rId := svIdent rName
                match ty with
                | .vec n _ =>
                  for i in [0:n] do
                    seqLines := seqLines.push s!"      {rId}[{i}] <= {vStr}[{i}];"
                | _ =>
                  seqLines := seqLines.push s!"      {rId} <= {vStr};"
              | .setVecElem rName n idxW _ _ idx val =>
                let iStr ← emitExpr idx.opt
                let vStr ← emitExpr val.opt
                let modIdx ← emitModIdx n idxW iStr
                seqLines := seqLines.push s!"      {svIdent rName}[{modIdx}] <= {vStr};"
          | _ =>
            let gStr ← emitExpr gOpt
            seqLines := seqLines.push s!"      // rule: {rule.name}"
            seqLines := seqLines.push s!"      if ({gStr}) begin"
            for upd in rule.updates do
              match upd with
              | .setReg rName ty val =>
                let vStr ← emitExpr val.opt
                let rId := svIdent rName
                match ty with
                | .vec n _ =>
                  for i in [0:n] do
                    seqLines := seqLines.push s!"        {rId}[{i}] <= {vStr}[{i}];"
                | _ =>
                  seqLines := seqLines.push s!"        {rId} <= {vStr};"
              | .setVecElem rName n idxW _ _ idx val =>
                let iStr ← emitExpr idx.opt
                let vStr ← emitExpr val.opt
                let modIdx ← emitModIdx n idxW iStr
                seqLines := seqLines.push s!"        {svIdent rName}[{modIdx}] <= {vStr};"
            seqLines := seqLines.push "      end"
        seqLines := seqLines.push "    end"
        seqLines := seqLines.push "  end"

    -- 9. Synchronous formal assertions (`HAssert`) & assumptions (`HAssume`)
    if !m.asserts.isEmpty then
      seqLines := seqLines.push "  `ifndef SYNTHESIS"
      -- Simulation-only checker: plain `always` (not `always_ff`), since `$fatal` is not a
      -- synthesizable statement and some simulators warn about it inside `always_ff`.
      seqLines := seqLines.push s!"  always @(posedge {m.domain.clkName}) begin"
      seqLines := seqLines.push s!"    if ({notResetCond m.domain}) begin"
      for a in m.asserts do
        let condStr ← emitExpr a.cond.opt
        seqLines := seqLines.push s!"      if (!({condStr})) begin"
        seqLines := seqLines.push s!"        $fatal(1, \"[LambdaHDL ASSERT FAIL] {m.name}.{a.name}: {a.msg}\");"
        seqLines := seqLines.push "      end"
      seqLines := seqLines.push "    end"
      seqLines := seqLines.push "  end"
      seqLines := seqLines.push "  `endif"
    if !m.assumes.isEmpty then
      seqLines := seqLines.push "  `ifdef FORMAL"
      seqLines := seqLines.push s!"  always_ff @(posedge {m.domain.clkName}) begin"
      seqLines := seqLines.push s!"    if ({notResetCond m.domain}) begin"
      for a in m.assumes do
        let condStr ← emitExpr a.cond.opt
        seqLines := seqLines.push s!"      // assume {a.name}: {a.msg}"
        seqLines := seqLines.push s!"      assume ({condStr});"
      seqLines := seqLines.push "    end"
      seqLines := seqLines.push "  end"
      seqLines := seqLines.push "  `endif"

    -- 10. Output assignments
    for o in m.outputs do
      let exprStr ← emitExpr o.expr.opt
      let oId := svIdent o.name
      match o.ty with
      | .vec _ _ =>
        for l in emitVecOutputBridge oId exprStr o.ty do
          emitAssign l
      | _ =>
        emitAssign s!"  assign {oId} = {exprStr};"

    return subLines ++ memLines ++ seqLines

  let (extraBlocks, st) := bodyAction.run {}
  let sections := #[header] ++ st.decls ++ st.assigns ++ extraBlocks ++ #["endmodule"]
  String.intercalate "\n" sections.toList

/-- Emit a complete hierarchical `HDesign` as SystemVerilog (preserving child modules). -/
def emitDesign (d : HDesign) : String :=
  let banner := "// Generated by LambdaHDL v0.1 (clean-sheet formally verified Lean 4 HDL)\n\n"
  banner ++ String.intercalate "\n\n" (d.modules.map emitModule) ++ "\n"

/-- Convenience helper to emit a standalone single `HModule` as SystemVerilog. -/
def emitSingleModule (m : HModule) : String :=
  emitDesign { top := m.name, modules := [m] }

/-- Clock domain of a signal name in `m` (registers, inputs, wires, memory read data). -/
private def signalDomain (m : HModule) (nm : String) : String :=
  match m.regs.find? (·.name == nm) with
  | some r => (m.findDomain r.domain).name
  | none =>
    match m.inputs.find? (·.name == nm) with
    | some p => (m.findDomain p.domain).name
    | none =>
      match m.wires.find? (·.name == nm) with
      | some w => (m.findDomain w.domain).name
      | none =>
        match m.mems.find? (fun mem => nm.startsWith (mem.name ++ "_") && nm.endsWith "_rdata") with
        | some mem => (m.findDomain mem.domain).name
        | none => m.domain.name

/-- A `cdcSync` register is a FIRST synchronizer stage iff some update of it reads a signal from a
    different clock domain (the asynchronous capture). Later stages (e.g. `_s2 <= _s1`) only read
    same-domain synchronizer flops and MUST stay timed. -/
private def isFirstSyncStage (m : HModule) (r : RegDecl) : Bool :=
  let rd := (m.findDomain r.domain).name
  m.rules.any fun rule => rule.updates.any fun u =>
    u.targetName == r.name && u.freeRefs.any fun (nm, _) => signalDomain m nm != rd

/-- Emit standard Synopsys `.sdc` timing & CDC false-path constraints for a multi-clock `HModule`. -/
def emitSDCConstraints (m : HModule) (defaultPeriodNs : String := "10.0") : String := Id.run do
  let mut lines : Array String := #[
    s!"# Auto-generated by LambdaHDL v0.13 SDC Constraint Emitter for {m.name}",
    ""
  ]
  for dom in m.allDomains do
    lines := lines.push s!"create_clock -name {dom.clkName} -period {defaultPeriodNs} [get_ports {dom.clkName}]"
  if m.allDomains.length > 1 then
    let groups := m.allDomains.map fun d => s!"-group [get_clocks {d.clkName}]"
    lines := lines.push s!"set_clock_groups -asynchronous {String.intercalate " " groups}"
  -- Only the asynchronous path INTO each first synchronizer stage is a false path;
  -- stage1 -> stage2 (and later) paths stay fully timed.
  for r in m.regs do
    if r.cdcSync && isFirstSyncStage m r then
      lines := lines.push s!"set_false_path -to [get_pins -hier *{svIdent r.name}_reg*/D]"
  String.intercalate "\n" lines.toList ++ "\n"

/-- Emit Xilinx Vivado `.xdc` timing, `ASYNC_REG`, and stage-1 CDC false-path constraints for an `HModule`. -/
def emitXDCConstraints (m : HModule) (defaultPeriodNs : String := "10.0") : String := Id.run do
  let mut lines : Array String := #[
    s!"# Auto-generated by LambdaHDL v0.15 Xilinx XDC Constraint Emitter for {m.name}",
    ""
  ]
  for dom in m.allDomains do
    lines := lines.push s!"create_clock -name {dom.clkName} -period {defaultPeriodNs} [get_ports {dom.clkName}]"
  if m.allDomains.length > 1 then
    let groups := m.allDomains.map fun d => s!"-group [get_clocks {d.clkName}]"
    lines := lines.push s!"set_clock_groups -asynchronous {String.intercalate " " groups}"
  -- ASYNC_REG on EVERY synchronizer stage; false path ONLY into the first stage's D pins
  -- (the stage1 -> stage2 metastability-settling path must remain timed).
  for r in m.regs do
    if r.cdcSync then
      lines := lines.push s!"set_property ASYNC_REG TRUE [get_cells -hier -filter \{NAME =~ *{svIdent r.name}_reg*}]"
      if isFirstSyncStage m r then
        lines := lines.push s!"set_false_path -to [get_pins -hier *{svIdent r.name}_reg*/D]"
  String.intercalate "\n" lines.toList ++ "\n"

end LambdaHDL.Backend.Verilog
