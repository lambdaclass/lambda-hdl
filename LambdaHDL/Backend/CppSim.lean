import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Native Cycle-Accurate C++17 Simulator Backend (`LambdaHDL.Backend.CppSim`)

Emits a standalone, zero-dependency, high-speed C++17 cycle-accurate simulator
header (`Sim_<Top>.hpp`) directly from `LambdaHDL` IR, supporting:
- Native `uint64_t` for `<= 64-bit` signals AND arbitrary-width `WideBV<W>` for `> 64-bit`
  signals (128-bit AXI4 buses, 256-bit SIMD, 512-bit crypto datapaths!)
- First-class `Vec n` arrays (`std::array`)
- Explicit `MemKind.syncBRAM` (1R1W, 2R1W `extraReads`, byte-masked `wStrb`, pre-initialized ROMs)
  AND `MemKind.combLUT`
- True hierarchical submodule instances (member structs!)
- Per-domain `tick_<dom>()` methods for true multi-clock async ratio simulation!
- Guarded atomic rules (`if (guard) { next_reg = ...; }`)
- Formal hardware assertions (`HAssert` -> runtime `fprintf` + abort check!)
-/

namespace LambdaHDL.Backend.CppSim

open LambdaHDL

private def cppMask (w : Nat) : String :=
  if w == 0 then "0ULL"
  else if w >= 64 then "0xFFFFFFFFFFFFFFFFULL"
  else s!"((1ULL << {w}) - 1ULL)"

private def cppType : HType → String
  | .bit => "bool"
  | .bv w => if w <= 64 then "uint64_t" else s!"WideBV<{w}>"
  | .vec n el => s!"std::array<{cppType el}, {n}>"

private def cppIdent (name : String) : String :=
  let reserved := ["and", "or", "not", "xor", "bool", "int", "float", "double", "struct",
                   "class", "return", "if", "else", "for", "while", "switch", "case", "default",
                   "new", "delete", "void", "const", "static", "extern", "register", "signed", "unsigned"]
  if reserved.contains name then s!"_cpp_{name}" else name

private def emitWideLit (w : Nat) (val : Nat) : String :=
  let nWords := (w + 63) / 64
  let words := (List.range nWords).map fun i =>
    let chunk := (val >>> (i * 64)) &&& 0xFFFFFFFFFFFFFFFF
    s!"{chunk}ULL"
  s!"WideBV<{w}>::from_words(\{{String.intercalate ", " words}})"

private def emitInitCpp (indent : String) (lhs : String) : (t : HType) → t.denote → List String
  | .bit, b => [s!"{indent}{lhs} = {if b then "true" else "false"};"]
  | .bv w, v =>
    if w <= 64 then [s!"{indent}{lhs} = {v.toNat}ULL;"]
    else [s!"{indent}{lhs} = {emitWideLit w v.toNat};"]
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
  | _, .litBV (w := w) v =>
    if w <= 64 then s!"({v.toNat}ULL & {cppMask w})"
    else emitWideLit w v.toNat
  | _, .ref _ name => cppIdent name
  | _, .bNot a => s!"(!({emitExpr a}))"
  | _, .bAnd a b => s!"(({emitExpr a}) && ({emitExpr b}))"
  | _, .bOr a b => s!"(({emitExpr a}) || ({emitExpr b}))"
  | _, .bXor a b => s!"(({emitExpr a}) != ({emitExpr b}))"
  | _, .bvAdd (w := w) a b =>
    if w <= 64 then s!"((({emitExpr a}) + ({emitExpr b})) & {cppMask w})"
    else s!"(({emitExpr a}) + ({emitExpr b}))"
  | _, .bvSub (w := w) a b =>
    if w <= 64 then s!"((({emitExpr a}) - ({emitExpr b})) & {cppMask w})"
    else s!"(({emitExpr a}) - ({emitExpr b}))"
  | _, .bvMul (w := w) a b =>
    if w <= 64 then s!"((({emitExpr a}) * ({emitExpr b})) & {cppMask w})"
    else s!"(({emitExpr a}) * ({emitExpr b}))"
  | _, .bvAnd (w := w) a b =>
    if w <= 64 then s!"((({emitExpr a}) & ({emitExpr b})) & {cppMask w})"
    else s!"(({emitExpr a}) & ({emitExpr b}))"
  | _, .bvOr (w := w) a b =>
    if w <= 64 then s!"((({emitExpr a}) | ({emitExpr b})) & {cppMask w})"
    else s!"(({emitExpr a}) | ({emitExpr b}))"
  | _, .bvXor (w := w) a b =>
    if w <= 64 then s!"((({emitExpr a}) ^ ({emitExpr b})) & {cppMask w})"
    else s!"(({emitExpr a}) ^ ({emitExpr b}))"
  | _, .bvNot (w := w) a =>
    if w <= 64 then s!"((~({emitExpr a})) & {cppMask w})"
    else s!"(~({emitExpr a}))"
  | _, .bvShl (w := w) (sw := sw) a sh =>
    let sh64 := if sw <= 64 then emitExpr sh else s!"({emitExpr sh}).shift_count()"
    if w <= 64 then s!"((({sh64}) >= {w}ULL) ? 0ULL : ((({emitExpr a}) << ({sh64})) & {cppMask w}))"
    else s!"(({emitExpr a}).shl({sh64}))"
  | _, .bvShr (w := w) (sw := sw) a sh =>
    let sh64 := if sw <= 64 then emitExpr sh else s!"({emitExpr sh}).shift_count()"
    if w <= 64 then s!"((({sh64}) >= {w}ULL) ? 0ULL : ((({emitExpr a}) >> ({sh64})) & {cppMask w}))"
    else s!"(({emitExpr a}).shr({sh64}))"
  | _, .bvAshr (w := w) (sw := sw) a sh =>
    let sh64 := if sw <= 64 then emitExpr sh else s!"({emitExpr sh}).shift_count()"
    if w <= 64 then
      let sext64 := cppSext (emitExpr a) w 64
      s!"((({sh64}) >= 64ULL) ? ((((int64_t)({sext64})) < 0 ? {cppMask w} : 0ULL)) : (((uint64_t)(((int64_t)({sext64})) >> ({sh64}))) & {cppMask w}))"
    else s!"(({emitExpr a}).ashr({sh64}))"
  | _, .bvEq a b => s!"(({emitExpr a}) == ({emitExpr b}))"
  | _, .bvUlt a b => s!"(({emitExpr a}) < ({emitExpr b}))"
  | _, .bvSlt (w := w) a b =>
    if w <= 64 then
      s!"(((int64_t)({cppSext (emitExpr a) w 64})) < ((int64_t)({cppSext (emitExpr b) w 64})))"
    else s!"WideBV<{w}>::slt({emitExpr a}, {emitExpr b})"
  | _, .bvSlice (w := w) a lo len =>
    if w <= 64 && len <= 64 then
      if lo >= w then "0ULL"
      else s!"(((({emitExpr a}) >> {lo}ULL)) & {cppMask len})"
    else if w <= 64 then
      if lo >= w then s!"WideBV<{len}>\{}"
      else s!"WideBV<{len}>::from_u64((({emitExpr a}) >> {lo}ULL))"
    else if len <= 64 then
      s!"({emitExpr a}).template slice_u64<{lo}, {len}>()"
    else
      s!"({emitExpr a}).template slice_wide<{lo}, {len}>()"
  | _, .bvCat (w1 := w1) (w2 := w2) hi lo =>
    if w1 + w2 <= 64 then
      s!"((((({emitExpr hi}) & {cppMask w1}) << {w2}ULL) | (({emitExpr lo}) & {cppMask w2})) & {cppMask (w1 + w2)})"
    else
      s!"wide_cat<{w1}, {w2}>({emitExpr hi}, {emitExpr lo})"
  | _, .bvZext (w := w) a outW =>
    if w <= 64 && outW <= 64 then s!"(({emitExpr a}) & {cppMask outW})"
    else if w <= 64 then s!"WideBV<{outW}>::from_u64(({emitExpr a}) & {cppMask w})"
    else if outW <= 64 then s!"(({emitExpr a}).lo64() & {cppMask outW})"
    else s!"({emitExpr a}).template zext<{outW}>()"
  | _, .bvSext (w := w) a outW =>
    if w <= 64 && outW <= 64 then cppSext (emitExpr a) w outW
    else if w <= 64 then s!"WideBV<{outW}>::sext_from_u64({emitExpr a}, {w})"
    else if outW <= 64 then s!"(({emitExpr a}).lo64() & {cppMask outW})"
    else s!"({emitExpr a}).template sext<{outW}>()"
  | _, .mux c tV fV => s!"(({emitExpr c}) ? ({emitExpr tV}) : ({emitExpr fV}))"
  | _, .vecLit (n := n) (el := el) elems =>
    let vals := (List.finRange n).map fun i => emitExpr (elems i)
    s!"{cppType (.vec n el)}\{{String.intercalate ", " vals}}"
  | _, .vecGet v i => s!"({emitExpr v})[{i.val}]"
  | _, .vecIdx (n := n) (idxW := iw) _ v ix =>
    let idxMod := if iw <= 64 then s!"(({emitExpr ix}) % {n}ULL)" else s!"({emitExpr ix}).mod_u64({n}ULL)"
    s!"({emitExpr v})[{idxMod}]"

private def emitTickBody (m : HModule) (domFilter : Option String) : Array String := Id.run do
  let mut lines : Array String := #["    eval();"]
  for a in m.asserts do
    lines := lines.push s!"    if (!({emitExpr a.cond.opt})) \{"
    lines := lines.push s!"      std::fprintf(stderr, \"[LambdaHDL ASSERT FAIL] {m.name}.{a.name}: {a.msg}\\n\");"
    lines := lines.push "      std::abort();"
    lines := lines.push "    }"
  let activeRegs := match domFilter with
    | none => m.regs
    | some dn => m.regs.filter fun r => (m.findDomain r.domain).name == dn
  let activeRules := match domFilter with
    | none => m.rules
    | some dn => m.rules.filter fun r => (m.findDomain r.domain).name == dn
  let activeMems := match domFilter with
    | none => m.mems
    | some dn => m.mems.filter fun mem => (m.findDomain mem.domain).name == dn
  for r in activeRegs do
    lines := lines.push s!"    auto _next_{cppIdent r.name} = {cppIdent r.name};"
  for rule in activeRules do
    let gOpt := rule.guard.opt
    match gOpt with
    | .litBit false => pure ()
    | _ =>
      lines := lines.push s!"    if (static_cast<bool>({emitExpr gOpt})) \{"
      for u in rule.updates do
        match u with
        | .setReg rName _ val =>
          lines := lines.push s!"      _next_{cppIdent rName} = {emitExpr val.opt};"
        | .setVecElem rName n iw _ _ idx val =>
          let idxMod := if iw <= 64 then s!"(({emitExpr idx.opt}) % {n}ULL)" else s!"({emitExpr idx.opt}).mod_u64({n}ULL)"
          lines := lines.push s!"      _next_{cppIdent rName}[{idxMod}] = {emitExpr val.opt};"
      lines := lines.push "    }"
  for mem in activeMems do
    let depth := 2 ^ mem.addrWidth
    let mn := cppIdent mem.name
    let wide := mem.dataWidth > 64
    let memTy := cppType (.bv mem.dataWidth)
    let rAddrExpr := if mem.addrWidth <= 64 then s!"(({emitExpr mem.rAddr.opt}) % {depth}ULL)" else s!"({emitExpr mem.rAddr.opt}).mod_u64({depth}ULL)"
    let wAddrExpr := if mem.addrWidth <= 64 then s!"(({emitExpr mem.wAddr.opt}) % {depth}ULL)" else s!"({emitExpr mem.wAddr.opt}).mod_u64({depth}ULL)"
    -- read address / enable latches only exist for syncBRAM (combLUT reads are combinational in eval())
    if mem.kind == .syncBRAM then
      lines := lines.push s!"    uint64_t _raddr_{mn} = {rAddrExpr};"
      lines := lines.push s!"    bool _ren_{mn} = ({emitExpr mem.rEn.opt});"
    lines := lines.push s!"    bool _wen_{mn} = ({emitExpr mem.wEn.opt});"
    lines := lines.push s!"    uint64_t _waddr_{mn} = {wAddrExpr};"
    if wide then
      lines := lines.push s!"    {memTy} _wdata_{mn} = ({emitExpr mem.wData.opt});"
    else
      lines := lines.push s!"    uint64_t _wdata_{mn} = ({emitExpr mem.wData.opt}) & {cppMask mem.dataWidth};"
    if let some strbExpr := mem.wStrb then
      let strbW := max (mem.dataWidth / 8) 1
      lines := lines.push s!"    {cppType (.bv strbW)} _wstrb_{mn} = ({emitExpr strbExpr.opt});"
    match mem.kind with
    | .syncBRAM =>
      if wide then
        lines := lines.push s!"    {memTy} _next_rdata_{mn} = _ren_{mn} ? {mn}[_raddr_{mn}] : {cppIdent (mem.name ++ "_rdata")};"
      else
        lines := lines.push s!"    uint64_t _next_rdata_{mn} = _ren_{mn} ? ({mn}[_raddr_{mn}] & {cppMask mem.dataWidth}) : {cppIdent (mem.name ++ "_rdata")};"
      for rp in mem.extraReads do
        let rpn := cppIdent s!"{mem.name}_{rp.suffix}"
        let rpAddrExpr := if mem.addrWidth <= 64 then s!"(({emitExpr rp.rAddr.opt}) % {depth}ULL)" else s!"({emitExpr rp.rAddr.opt}).mod_u64({depth}ULL)"
        lines := lines.push s!"    uint64_t _raddr_{rpn} = {rpAddrExpr};"
        lines := lines.push s!"    bool _ren_{rpn} = ({emitExpr rp.rEn.opt});"
        if wide then
          lines := lines.push s!"    {memTy} _next_rdata_{rpn} = _ren_{rpn} ? {mn}[_raddr_{rpn}] : {cppIdent s!"{mem.name}_{rp.suffix}_rdata"};"
        else
          lines := lines.push s!"    uint64_t _next_rdata_{rpn} = _ren_{rpn} ? ({mn}[_raddr_{rpn}] & {cppMask mem.dataWidth}) : {cppIdent s!"{mem.name}_{rp.suffix}_rdata"};"
    | .combLUT => pure ()
  if domFilter.isNone then
    for sub in m.submods do
      lines := lines.push s!"    {cppIdent sub.instName}.tick();"
  for r in activeRegs do
    lines := lines.push s!"    {cppIdent r.name} = _next_{cppIdent r.name};"
  for mem in activeMems do
    let mn := cppIdent mem.name
    let wide := mem.dataWidth > 64
    match mem.wStrb with
    | some _ =>
      let nBytes := max (mem.dataWidth / 8) 1
      lines := lines.push s!"    if (_wen_{mn}) \{"
      if wide then
        let strbBit (b : String) := if nBytes <= 64 then s!"((_wstrb_{mn} >> {b}) & 1ULL)" else s!"_wstrb_{mn}.bit({b})"
        lines := lines.push s!"      auto _cur = {mn}[_waddr_{mn}];"
        lines := lines.push s!"      for (size_t _b = 0; _b < {nBytes}; ++_b) \{"
        lines := lines.push s!"        if ({strbBit "_b"}) _cur.set_byte(_b, _wdata_{mn}.get_byte(_b));"
        lines := lines.push "      }"
        lines := lines.push s!"      _cur.norm(); {mn}[_waddr_{mn}] = _cur;"
      else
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
  lines

private def emitModuleStructBody (m : HModule) : String := Id.run do
  let structName := s!"Sim_{m.name}"
  let mut lines : Array String := #[s!"struct {structName} \{"]
  for p in m.inputs do
    lines := lines.push s!"  {cppType p.ty} {cppIdent p.name}\{};"
  for o in m.outputs do
    lines := lines.push s!"  {cppType o.ty} {cppIdent o.name}\{};"
  for r in m.regs do
    lines := lines.push s!"  {cppType r.ty} {cppIdent r.name}\{};"
  for w in m.wires do
    lines := lines.push s!"  {cppType w.ty} {cppIdent w.name}\{};"
  for mem in m.mems do
    let depth := 2 ^ mem.addrWidth
    let memTy := cppType (.bv mem.dataWidth)
    lines := lines.push s!"  std::vector<{memTy}> {cppIdent mem.name} = std::vector<{memTy}>({depth}, {memTy}\{});"
    lines := lines.push s!"  {memTy} {cppIdent (mem.name ++ "_rdata")}\{};"
    for rp in mem.extraReads do
      lines := lines.push s!"  {memTy} {cppIdent s!"{mem.name}_{rp.suffix}_rdata"}\{};"
  for sub in m.submods do
    lines := lines.push s!"  Sim_{sub.moduleName} {cppIdent sub.instName};"
    for op in sub.outPorts do
      lines := lines.push s!"  {cppType op.ty} {cppIdent (sub.instName ++ "_" ++ op.name)}\{};"

  lines := lines.push ""
  lines := lines.push "  void reset() {"
  for r in m.regs do
    for l in emitInitCpp "    " (cppIdent r.name) r.ty r.init do
      lines := lines.push l
  for mem in m.mems do
    let memTy := cppType (.bv mem.dataWidth)
    lines := lines.push s!"    std::fill({cppIdent mem.name}.begin(), {cppIdent mem.name}.end(), {memTy}\{});"
    if !mem.initData.isEmpty then
      let depth := 2 ^ mem.addrWidth
      for i in [0:min depth mem.initData.size] do
        let v := mem.initData.getD i 0
        if mem.dataWidth <= 64 then
          lines := lines.push s!"    {cppIdent mem.name}[{i}] = ({v}ULL & {cppMask mem.dataWidth});"
        else
          lines := lines.push s!"    {cppIdent mem.name}[{i}] = {emitWideLit mem.dataWidth v};"
    lines := lines.push s!"    {cppIdent (mem.name ++ "_rdata")} = {memTy}\{};"
    for rp in mem.extraReads do
      lines := lines.push s!"    {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = {memTy}\{};"
  for sub in m.submods do
    lines := lines.push s!"    {cppIdent sub.instName}.reset();"
  lines := lines.push "    eval();"
  lines := lines.push "  }"

  lines := lines.push ""
  lines := lines.push "  void eval() {"
  -- Dependency-ordered combinational settling, EXACTLY mirroring Lean `stepModule`:
  -- `combPortCount m` settling rounds + 1 final round over (wires, combLUT reads, submodules),
  -- then a final wire sweep (handles combLUT -> wire -> combLUT and submod -> wire -> submod chains).
  let rounds := combPortCount m + 1
  let ind := if rounds == 1 then "    " else "      "
  if rounds != 1 then
    lines := lines.push s!"    for (int _round = 0; _round < {rounds}; ++_round) \{"
  let roundStart := lines.size
  for w in m.wires do
    lines := lines.push s!"    {cppIdent w.name} = {emitExpr w.expr.opt};"
  for mem in m.mems do
    match mem.kind with
    | .combLUT =>
      let depth := 2 ^ mem.addrWidth
      let rAddrExpr := if mem.addrWidth <= 64 then s!"(({emitExpr mem.rAddr.opt}) % {depth}ULL)" else s!"({emitExpr mem.rAddr.opt}).mod_u64({depth}ULL)"
      if mem.dataWidth <= 64 then
        lines := lines.push s!"    {cppIdent (mem.name ++ "_rdata")} = {cppIdent mem.name}[{rAddrExpr}] & {cppMask mem.dataWidth};"
      else
        lines := lines.push s!"    {cppIdent (mem.name ++ "_rdata")} = {cppIdent mem.name}[{rAddrExpr}];"
      for rp in mem.extraReads do
        let rpAddrExpr := if mem.addrWidth <= 64 then s!"(({emitExpr rp.rAddr.opt}) % {depth}ULL)" else s!"({emitExpr rp.rAddr.opt}).mod_u64({depth}ULL)"
        if mem.dataWidth <= 64 then
          lines := lines.push s!"    {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = {cppIdent mem.name}[{rpAddrExpr}] & {cppMask mem.dataWidth};"
        else
          lines := lines.push s!"    {cppIdent s!"{mem.name}_{rp.suffix}_rdata"} = {cppIdent mem.name}[{rpAddrExpr}];"
    | .syncBRAM => pure ()
  for sub in m.submods do
    for iw in sub.inWires do
      lines := lines.push s!"    {cppIdent sub.instName}.{cppIdent iw.portName} = {emitExpr iw.expr.opt};"
    lines := lines.push s!"    {cppIdent sub.instName}.eval();"
    for op in sub.outPorts do
      lines := lines.push s!"    {cppIdent (sub.instName ++ "_" ++ op.name)} = {cppIdent sub.instName}.{cppIdent op.name};"
  if rounds != 1 then
    -- re-indent the round body
    let body := (lines.extract roundStart lines.size).map fun l => ind ++ (l.drop 4).toString
    lines := (lines.extract 0 roundStart) ++ body
    lines := lines.push "    }"
  for w in m.wires do
    lines := lines.push s!"    {cppIdent w.name} = {emitExpr w.expr.opt};"
  for o in m.outputs do
    lines := lines.push s!"    {cppIdent o.name} = {emitExpr o.expr.opt};"
  lines := lines.push "  }"

  lines := lines.push ""
  lines := lines.push "  void tick() {"
  lines := lines ++ emitTickBody m none
  lines := lines.push "  }"

  if !m.extraDomains.isEmpty then
    for dom in m.allDomains do
      lines := lines.push ""
      lines := lines.push s!"  void tick_{cppIdent dom.name}() \{"
      lines := lines ++ emitTickBody m (some dom.name)
      lines := lines.push "  }"

  lines := lines.push "};"
  String.intercalate "\n" lines.toList

private def wideBVHeader : String :=
"#ifndef LAMBDAHDL_WIDEBV_H
#define LAMBDAHDL_WIDEBV_H
template <size_t W>
struct WideBV {
  static constexpr size_t NW = (W + 63) / 64;
  uint64_t w[NW]{};
  static constexpr uint64_t top_mask() {
    return (W % 64 == 0) ? ~0ULL : ((1ULL << (W % 64)) - 1ULL);
  }
  inline void norm() { w[NW - 1] &= top_mask(); }
  static inline WideBV from_u64(uint64_t v) { WideBV r{}; r.w[0] = v; r.norm(); return r; }
  static inline WideBV from_words(std::initializer_list<uint64_t> xs) {
    WideBV r{}; size_t i = 0; for (auto v : xs) if (i < NW) r.w[i++] = v; r.norm(); return r;
  }
  static inline WideBV sext_from_u64(uint64_t v, size_t inW) {
    WideBV r = from_u64(v);
    if (inW > 0 && ((v >> (inW - 1)) & 1ULL)) {
      if (inW < 64) r.w[0] |= (~0ULL << inW);
      for (size_t i = 1; i < NW; ++i) r.w[i] = ~0ULL;
      r.norm();
    }
    return r;
  }
  inline uint64_t lo64() const { return w[0]; }
  inline uint64_t word(size_t i) const { return i < NW ? w[i] : 0ULL; }
  inline bool bit(size_t b) const { return (b < W) ? (((w[b / 64] >> (b % 64)) & 1ULL) != 0) : false; }
  inline uint8_t get_byte(size_t b) const {
    size_t wi = b / 8, bi = (b % 8) * 8;
    return (wi < NW) ? (uint8_t)((w[wi] >> bi) & 0xFFULL) : 0;
  }
  inline void set_byte(size_t b, uint8_t v) {
    size_t wi = b / 8, bi = (b % 8) * 8;
    if (wi < NW) { w[wi] = (w[wi] & ~(0xFFULL << bi)) | ((uint64_t)v << bi); }
  }
  inline uint64_t shift_count() const {
    for (size_t i = 1; i < NW; ++i) if (w[i] != 0ULL) return ~0ULL;
    return w[0];
  }
  inline uint64_t mod_u64(uint64_t n) const {
    if (n <= 1ULL) return 0ULL;
    unsigned __int128 rem = 0;
    for (size_t i = NW; i-- > 0;) {
      rem = ((rem << 64) | (unsigned __int128)w[i]) % (unsigned __int128)n;
    }
    return (uint64_t)rem;
  }
  inline bool operator==(const WideBV& o) const {
    for (size_t i = 0; i < NW; ++i) if (w[i] != o.w[i]) return false;
    return true;
  }
  inline bool operator<(const WideBV& o) const {
    for (size_t i = NW; i-- > 0;) { if (w[i] != o.w[i]) return w[i] < o.w[i]; }
    return false;
  }
  inline WideBV operator~() const { WideBV r{}; for (size_t i = 0; i < NW; ++i) r.w[i] = ~w[i]; r.norm(); return r; }
  inline WideBV operator&(const WideBV& o) const { WideBV r{}; for (size_t i = 0; i < NW; ++i) r.w[i] = w[i] & o.w[i]; r.norm(); return r; }
  inline WideBV operator|(const WideBV& o) const { WideBV r{}; for (size_t i = 0; i < NW; ++i) r.w[i] = w[i] | o.w[i]; r.norm(); return r; }
  inline WideBV operator^(const WideBV& o) const { WideBV r{}; for (size_t i = 0; i < NW; ++i) r.w[i] = w[i] ^ o.w[i]; r.norm(); return r; }
  inline WideBV operator+(const WideBV& o) const {
    WideBV r{}; unsigned __int128 c = 0;
    for (size_t i = 0; i < NW; ++i) { c += (unsigned __int128)w[i] + o.w[i]; r.w[i] = (uint64_t)c; c >>= 64; }
    r.norm(); return r;
  }
  inline WideBV operator-(const WideBV& o) const {
    WideBV r{}; unsigned __int128 b = 0;
    for (size_t i = 0; i < NW; ++i) {
      unsigned __int128 cur = w[i], sub = (unsigned __int128)o.w[i] + b;
      r.w[i] = (uint64_t)(cur - sub); b = (cur < sub) ? 1 : 0;
    }
    r.norm(); return r;
  }
  inline WideBV operator*(const WideBV& o) const {
    WideBV r{};
    for (size_t i = 0; i < NW; ++i) {
      unsigned __int128 c = 0;
      for (size_t j = 0; i + j < NW; ++j) {
        c += (unsigned __int128)w[i] * o.w[j] + r.w[i + j];
        r.w[i + j] = (uint64_t)c; c >>= 64;
      }
    }
    r.norm(); return r;
  }
  inline WideBV shl(uint64_t s) const {
    WideBV r{}; if (s >= W) return r;
    size_t ws = s / 64, bs = s % 64;
    for (size_t i = NW; i-- > ws;) {
      uint64_t v = w[i - ws] << bs;
      if (bs && i > ws) v |= (w[i - ws - 1] >> (64 - bs));
      r.w[i] = v;
    }
    r.norm(); return r;
  }
  inline WideBV shr(uint64_t s) const {
    WideBV r{}; if (s >= W) return r;
    size_t ws = s / 64, bs = s % 64;
    for (size_t i = 0; i + ws < NW; ++i) {
      uint64_t v = w[i + ws] >> bs;
      if (bs && i + ws + 1 < NW) v |= (w[i + ws + 1] << (64 - bs));
      r.w[i] = v;
    }
    r.norm(); return r;
  }
  inline WideBV ashr(uint64_t s) const {
    bool neg = (w[NW - 1] >> ((W - 1) % 64)) & 1ULL;
    WideBV r = shr(s);
    if (neg && s > 0) {
      WideBV fill = ~WideBV{};
      if (s < W) r = r | fill.shl(W - s); else r = fill;
    }
    r.norm(); return r;
  }
  static inline bool slt(const WideBV& a, const WideBV& b) {
    bool sa = (a.w[NW - 1] >> ((W - 1) % 64)) & 1ULL;
    bool sb = (b.w[NW - 1] >> ((W - 1) % 64)) & 1ULL;
    return (sa != sb) ? sa : (a < b);
  }
  template <size_t LO, size_t LEN>
  inline uint64_t slice_u64() const {
    uint64_t m = (LEN >= 64) ? ~0ULL : ((1ULL << LEN) - 1ULL);
    return shr(LO).lo64() & m;
  }
  template <size_t LO, size_t LEN>
  inline WideBV<LEN> slice_wide() const {
    WideBV s = shr(LO); WideBV<LEN> r{};
    for (size_t i = 0; i < WideBV<LEN>::NW && i < NW; ++i) r.w[i] = s.w[i];
    r.norm(); return r;
  }
  template <size_t OUTW>
  inline WideBV<OUTW> zext() const {
    WideBV<OUTW> r{};
    for (size_t i = 0; i < WideBV<OUTW>::NW && i < NW; ++i) r.w[i] = w[i];
    r.norm(); return r;
  }
  template <size_t OUTW>
  inline WideBV<OUTW> sext() const {
    WideBV<OUTW> r = zext<OUTW>();
    if constexpr (OUTW > W) {
      bool neg = (w[NW - 1] >> ((W - 1) % 64)) & 1ULL;
      if (neg) {
        if constexpr (W % 64 != 0) r.w[NW - 1] |= (~0ULL << (W % 64));
        for (size_t i = NW; i < WideBV<OUTW>::NW; ++i) r.w[i] = ~0ULL;
        r.norm();
      }
    }
    return r;
  }
};
template <size_t W> inline WideBV<W> to_wide(uint64_t v) { return WideBV<W>::from_u64(v); }
template <size_t W> inline WideBV<W> to_wide(const WideBV<W>& v) { return v; }
template <size_t W1, size_t W2, typename T1, typename T2>
inline WideBV<W1 + W2> wide_cat(const T1& hi, const T2& lo) {
  auto wh = to_wide<W1>(hi).template zext<W1 + W2>().shl(W2);
  auto wl = to_wide<W2>(lo).template zext<W1 + W2>();
  return wh | wl;
}
#endif
"

/-- Emit one module struct wrapped in a per-module include guard so that several generated
    headers (e.g. a parent `Sim_Top.hpp` AND its child's own `Sim_Child.hpp`) can be included in
    ONE translation unit. A content hash makes conflicting same-named definitions a hard
    `#error` instead of a silent ODR violation. -/
private def emitModuleStruct (m : HModule) : String :=
  let body := emitModuleStructBody m
  let g := s!"LAMBDAHDL_SIM_{m.name}_DEFINED"
  let h := s!"LAMBDAHDL_SIM_{m.name}_HASH"
  let hv := s!"{hash body}ULL"
  s!"#ifndef {g}\n#define {g}\n#define {h} {hv}\n{body}\n#else\n#if {h} != {hv}\n#error \"conflicting LambdaHDL C++ simulator definitions of Sim_{m.name}\"\n#endif\n#endif"

/-- Emit a complete standalone C++17 cycle-accurate simulator header for an `HDesign`
    (supports arbitrary >64-bit `WideBV<W>` and multi-clock per-domain `tick_<dom>()`!). -/
def emitDesign (d : HDesign) : String :=
  let hdr := [
    "// Generated by LambdaHDL v0.15 Native C++17 Simulator Backend",
    "#pragma once",
    "#include <array>",
    "#include <cstdint>",
    "#include <cstdio>",
    "#include <cstdlib>",
    "#include <initializer_list>",
    "#include <vector>",
    "#include <algorithm>",
    "",
    wideBVHeader
  ]
  let structs := d.modules.map emitModuleStruct
  String.intercalate "\n" hdr ++ String.intercalate "\n\n" structs ++ "\n"

end LambdaHDL.Backend.CppSim
