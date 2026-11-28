import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Native Cycle-Accurate C++17 Simulator Backend (`LambdaHDL.Backend.CppSim`)

Emits a standalone, zero-dependency, high-speed C++17 cycle-accurate simulator
header (`Sim_<Top>.hpp`) directly from `LambdaHDL` IR — matching and superseding
Sparkle's `CppSim` backend while supporting:
- First-class `Vec n` arrays (`std::array`)
- Explicit `MemKind.syncBRAM` (with `rEn`) AND `MemKind.combLUT`
- True hierarchical submodule instances (member structs!)
- Guarded atomic rules (`if (guard) { next_reg = ...; }`)
- Formal hardware assertions (`HAssert` -> runtime `fprintf` + abort check!)
- Bitwidths up to 64 bits cleanly using `uint64_t` with exact bit-masking!
-/

namespace LambdaHDL.Backend.CppSim

open LambdaHDL

private def cppMask (w : Nat) : String :=
  if w == 0 then "0ULL"
  else if w >= 64 then "0xFFFFFFFFFFFFFFFFULL"
  else s!"((1ULL << {w}) - 1ULL)"

private def cppType : HType → String
  | .bit => "bool"
  | .bv _ => "uint64_t"
  | .vec n el => s!"std::array<{cppType el}, {n}>"

private def cppIdent (name : String) : String :=
  let reserved := ["and", "or", "not", "xor", "bool", "int", "float", "double", "struct",
                   "class", "return", "if", "else", "for", "while", "switch", "case", "default",
                   "new", "delete", "void", "const", "static", "extern", "register", "signed", "unsigned"]
  if reserved.contains name then s!"_cpp_{name}" else name

private def emitInitCpp (indent : String) (lhs : String) : (t : HType) → t.denote → List String
  | .bit, b => [s!"{indent}{lhs} = {if b then "true" else "false"};"]
  | .bv _, v => [s!"{indent}{lhs} = {v.toNat}ULL;"]
  | .vec n el, f =>
    (List.finRange n).flatMap fun i =>
      emitInitCpp indent s!"{lhs}[{i.val}]" el (f i)

private def cppSext (expr : String) (inW outW : Nat) : String :=
  if outW <= inW then s!"(({expr}) & {cppMask outW})"
  else
    let signBit := if inW == 0 then 0 else inW - 1
    s!"((({expr}) & (1ULL << {signBit})) ? ((({expr}) | (~{cppMask inW})) & {cppMask outW}) : (({expr}) & {cppMask inW}))"

private partial def emitExpr : {t : HType} → HExpr t → String
  | _, .litBit b => if b then "true" else "false"
  | _, .litBV (w := w) v => s!"({v.toNat}ULL & {cppMask w})"
  | _, .ref _ name => cppIdent name
  | _, .bNot a => s!"(!({emitExpr a}))"
  | _, .bAnd a b => s!"(({emitExpr a}) && ({emitExpr b}))"
  | _, .bOr a b => s!"(({emitExpr a}) || ({emitExpr b}))"
  | _, .bXor a b => s!"(({emitExpr a}) != ({emitExpr b}))"
  | _, .bvAdd (w := w) a b => s!"((({emitExpr a}) + ({emitExpr b})) & {cppMask w})"
  | _, .bvSub (w := w) a b => s!"((({emitExpr a}) - ({emitExpr b})) & {cppMask w})"
  | _, .bvMul (w := w) a b => s!"((({emitExpr a}) * ({emitExpr b})) & {cppMask w})"
  | _, .bvAnd (w := w) a b => s!"((({emitExpr a}) & ({emitExpr b})) & {cppMask w})"
  | _, .bvOr  (w := w) a b => s!"((({emitExpr a}) | ({emitExpr b})) & {cppMask w})"
  | _, .bvXor (w := w) a b => s!"((({emitExpr a}) ^ ({emitExpr b})) & {cppMask w})"
  | _, .bvNot (w := w) a => s!"((~({emitExpr a})) & {cppMask w})"
  | _, .bvShl (w := w) a sh =>
    s!"((({emitExpr sh}) >= {w}ULL) ? 0ULL : ((({emitExpr a}) << ({emitExpr sh})) & {cppMask w}))"
  | _, .bvShr (w := w) a sh =>
    s!"((({emitExpr sh}) >= {w}ULL) ? 0ULL : ((({emitExpr a}) >> ({emitExpr sh})) & {cppMask w}))"
  | _, .bvAshr (w := w) a sh =>
    let sext64 := cppSext (emitExpr a) w 64
    s!"((({emitExpr sh}) >= 64ULL) ? ((((int64_t)({sext64})) < 0 ? {cppMask w} : 0ULL)) : (((uint64_t)(((int64_t)({sext64})) >> ({emitExpr sh}))) & {cppMask w}))"
  | _, .bvEq a b => s!"(({emitExpr a}) == ({emitExpr b}))"
  | _, .bvUlt a b => s!"(({emitExpr a}) < ({emitExpr b}))"
  | _, .bvSlt (w := w) a b =>
    s!"(((int64_t)({cppSext (emitExpr a) w 64})) < ((int64_t)({cppSext (emitExpr b) w 64})))"
  | _, .bvSlice (w := w) a lo len =>
    if lo >= w then "0ULL"
    else s!"(((({emitExpr a}) >> {lo}ULL)) & {cppMask len})"
  | _, .bvCat (w1 := w1) (w2 := w2) hi lo =>
    s!"((((({emitExpr hi}) & {cppMask w1}) << {w2}ULL) | (({emitExpr lo}) & {cppMask w2})) & {cppMask (w1 + w2)})"
  | _, .bvZext a outW => s!"(({emitExpr a}) & {cppMask outW})"
  | _, .bvSext (w := w) a outW => cppSext (emitExpr a) w outW
  | _, .mux c tV fV => s!"(({emitExpr c}) ? ({emitExpr tV}) : ({emitExpr fV}))"
  | _, .vecLit (n := n) (el := el) elems =>
    let vals := (List.finRange n).map fun i => emitExpr (elems i)
    s!"{cppType (.vec n el)}\{{String.intercalate ", " vals}}"
  | _, .vecGet v i => s!"({emitExpr v})[{i.val}]"
  | _, .vecIdx (n := n) _ v ix => s!"({emitExpr v})[({emitExpr ix}) % {n}ULL]"

private def emitModuleStruct (m : HModule) : String := Id.run do
  let structName := s!"Sim_{m.name}"
  let mut lines : Array String := #[s!"struct {structName} \{"]
  -- Inputs
  for p in m.inputs do
    lines := lines.push s!"  {cppType p.ty} {cppIdent p.name}\{};"
  -- Outputs
  for o in m.outputs do
    lines := lines.push s!"  {cppType o.ty} {cppIdent o.name}\{};"
  -- Registers
  for r in m.regs do
    lines := lines.push s!"  {cppType r.ty} {cppIdent r.name}\{};"
  -- Local wires
  for w in m.wires do
    lines := lines.push s!"  {cppType w.ty} {cppIdent w.name}\{};"
  -- Memories (supports 2R1W `extraReads`, byte-masked `wStrb`, and `initData` ROMs!)
  for mem in m.mems do
    let depth := 2 ^ mem.addrWidth
    lines := lines.push s!"  std::vector<uint64_t> {cppIdent mem.name} = std::vector<uint64_t>({depth}, 0ULL);"
    lines := lines.push s!"  uint64_t {cppIdent (mem.name ++ "_rdata")} = 0ULL;"
    for rp in mem.extraReads do
      lines := lines.push s!"  uint64_t {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = 0ULL;"
  -- Submodules & their output mirrors
  for sub in m.submods do
    lines := lines.push s!"  Sim_{sub.moduleName} {cppIdent sub.instName};"
    for op in sub.outPorts do
      lines := lines.push s!"  {cppType op.ty} {cppIdent (sub.instName ++ "_" ++ op.name)}\{};"

  -- reset()
  lines := lines.push ""
  lines := lines.push "  void reset() {"
  for r in m.regs do
    for l in emitInitCpp "    " (cppIdent r.name) r.ty r.init do
      lines := lines.push l
  for mem in m.mems do
    lines := lines.push s!"    std::fill({cppIdent mem.name}.begin(), {cppIdent mem.name}.end(), 0ULL);"
    if !mem.initData.isEmpty then
      let depth := 2 ^ mem.addrWidth
      for i in [0:min depth mem.initData.size] do
        let v := mem.initData.getD i 0
        lines := lines.push s!"    {cppIdent mem.name}[{i}] = ({v}ULL & {cppMask mem.dataWidth});"
    lines := lines.push s!"    {cppIdent (mem.name ++ "_rdata")} = 0ULL;"
    for rp in mem.extraReads do
      lines := lines.push s!"    {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = 0ULL;"
  for sub in m.submods do
    lines := lines.push s!"    {cppIdent sub.instName}.reset();"
  lines := lines.push "    eval();"
  lines := lines.push "  }"

  -- eval() (combinational pass matching `stepModule` stages 3-7)
  lines := lines.push ""
  lines := lines.push "  void eval() {"
  for w in m.wires do
    lines := lines.push s!"    {cppIdent w.name} = {emitExpr w.expr.opt};"
  for mem in m.mems do
    match mem.kind with
    | .combLUT =>
      let depth := 2 ^ mem.addrWidth
      lines := lines.push s!"    {cppIdent (mem.name ++ "_rdata")} = {cppIdent mem.name}[({emitExpr mem.rAddr.opt}) % {depth}ULL] & {cppMask mem.dataWidth};"
      for rp in mem.extraReads do
        lines := lines.push s!"    {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = {cppIdent mem.name}[({emitExpr rp.rAddr.opt}) % {depth}ULL] & {cppMask mem.dataWidth};"
    | .syncBRAM => pure ()
  for sub in m.submods do
    for iw in sub.inWires do
      lines := lines.push s!"    {cppIdent sub.instName}.{cppIdent iw.portName} = {emitExpr iw.expr.opt};"
    lines := lines.push s!"    {cppIdent sub.instName}.eval();"
    for op in sub.outPorts do
      lines := lines.push s!"    {cppIdent (sub.instName ++ "_" ++ op.name)} = {cppIdent sub.instName}.{cppIdent op.name};"
  for w in m.wires do
    lines := lines.push s!"    {cppIdent w.name} = {emitExpr w.expr.opt};"
  for o in m.outputs do
    lines := lines.push s!"    {cppIdent o.name} = {emitExpr o.expr.opt};"
  lines := lines.push "  }"

  -- tick() (atomic edge update matching `stepModule` stages 8-9 + assertions)
  lines := lines.push ""
  lines := lines.push "  void tick() {"
  lines := lines.push "    eval();"
  for a in m.asserts do
    lines := lines.push s!"    if (!({emitExpr a.cond.opt})) \{"
    lines := lines.push s!"      std::fprintf(stderr, \"[LambdaHDL ASSERT FAIL] {m.name}.{a.name}: {a.msg}\\n\");"
    lines := lines.push "      std::abort();"
    lines := lines.push "    }"
  -- Snapshot next registers
  for r in m.regs do
    lines := lines.push s!"    auto _next_{cppIdent r.name} = {cppIdent r.name};"
  for rule in m.rules do
    let gOpt := rule.guard.opt
    match gOpt with
    | .litBit false => pure ()
    | _ =>
      lines := lines.push s!"    if ({emitExpr gOpt}) \{"
      for u in rule.updates do
        match u with
        | .setReg rName _ val =>
          lines := lines.push s!"      _next_{cppIdent rName} = {emitExpr val.opt};"
        | .setVecElem rName n _ _ _ idx val =>
          lines := lines.push s!"      _next_{cppIdent rName}[({emitExpr idx.opt}) % {n}ULL] = {emitExpr val.opt};"
      lines := lines.push "    }"
  -- Snapshot next memory updates (read-first sync latches + byte-masked writes!)
  for mem in m.mems do
    let depth := 2 ^ mem.addrWidth
    let mn := cppIdent mem.name
    lines := lines.push s!"    uint64_t _raddr_{mn} = ({emitExpr mem.rAddr.opt}) % {depth}ULL;"
    lines := lines.push s!"    bool _ren_{mn} = ({emitExpr mem.rEn.opt});"
    lines := lines.push s!"    bool _wen_{mn} = ({emitExpr mem.wEn.opt});"
    lines := lines.push s!"    uint64_t _waddr_{mn} = ({emitExpr mem.wAddr.opt}) % {depth}ULL;"
    lines := lines.push s!"    uint64_t _wdata_{mn} = ({emitExpr mem.wData.opt}) & {cppMask mem.dataWidth};"
    if let some strbExpr := mem.wStrb then
      lines := lines.push s!"    uint64_t _wstrb_{mn} = ({emitExpr strbExpr.opt});"
    match mem.kind with
    | .syncBRAM =>
      lines := lines.push s!"    uint64_t _next_rdata_{mn} = _ren_{mn} ? ({mn}[_raddr_{mn}] & {cppMask mem.dataWidth}) : {cppIdent (mem.name ++ "_rdata")};"
      for rp in mem.extraReads do
        let rpn := cppIdent s!"{mem.name}_{rp.suffix}"
        lines := lines.push s!"    uint64_t _raddr_{rpn} = ({emitExpr rp.rAddr.opt}) % {depth}ULL;"
        lines := lines.push s!"    bool _ren_{rpn} = ({emitExpr rp.rEn.opt});"
        lines := lines.push s!"    uint64_t _next_rdata_{rpn} = _ren_{rpn} ? ({mn}[_raddr_{rpn}] & {cppMask mem.dataWidth}) : {cppIdent s!"{mem.name}_{rp.suffix}_rdata"};"
    | .combLUT => pure ()
  -- Tick children
  for sub in m.submods do
    lines := lines.push s!"    {cppIdent sub.instName}.tick();"
  -- Commit registers & memories
  for r in m.regs do
    lines := lines.push s!"    {cppIdent r.name} = _next_{cppIdent r.name};"
  for mem in m.mems do
    let mn := cppIdent mem.name
    match mem.wStrb with
    | some _ =>
      let nBytes := max (mem.dataWidth / 8) 1
      lines := lines.push s!"    if (_wen_{mn}) \{"
      lines := lines.push s!"      uint64_t _cur = {mn}[_waddr_{mn}];"
      lines := lines.push s!"      for (int _b = 0; _b < {nBytes}; ++_b) \{"
      lines := lines.push s!"        if ((_wstrb_{mn} >> _b) & 1ULL) \{"
      lines := lines.push s!"          uint64_t _bm = 0xFFULL << (_b * 8);"
      lines := lines.push s!"          _cur = (_cur & ~_bm) | (_wdata_{mn} & _bm);"
      lines := lines.push "        }"
      lines := lines.push "      }"
      lines := lines.push s!"      {mn}[_waddr_{mn}] = _cur & {cppMask mem.dataWidth};"
      lines := lines.push "    }"
    | none =>
      lines := lines.push s!"    if (_wen_{mn}) {mn}[_waddr_{mn}] = _wdata_{mn};"
    match mem.kind with
    | .syncBRAM =>
      lines := lines.push s!"    {cppIdent (mem.name ++ "_rdata")} = _next_rdata_{mn};"
      for rp in mem.extraReads do
        let rpn := cppIdent s!"{mem.name}_{rp.suffix}"
        lines := lines.push s!"    {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = _next_rdata_{rpn};"
    | .combLUT => pure ()
  lines := lines.push "    eval();"
  lines := lines.push "  }"
  lines := lines.push "};"
  String.intercalate "\n" lines.toList

/-- Emit a complete standalone C++17 cycle-accurate simulator header for an `HDesign`. -/
def emitDesign (d : HDesign) : String :=
  let hdr := [
    "// Generated by LambdaHDL v0.2 Native C++17 Simulator Backend",
    "#pragma once",
    "#include <array>",
    "#include <cstdint>",
    "#include <cstdio>",
    "#include <cstdlib>",
    "#include <vector>",
    "#include <algorithm>",
    ""
  ]
  let structs := d.modules.map emitModuleStruct
  String.intercalate "\n" hdr ++ String.intercalate "\n\n" structs ++ "\n"

end LambdaHDL.Backend.CppSim
