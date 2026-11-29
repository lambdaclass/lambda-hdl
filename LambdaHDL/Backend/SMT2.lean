import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import Std.Data.HashSet

/-!
# Formal SMT-LIB2 BMC, Unbounded $k$-Induction & Equivalence Checking (`LambdaHDL.Backend.SMT2`)

Emits standard **SMT-LIB2 (`QF_ABV`)** formal verification obligations directly from
any `HExpr` / `HModule` for live checking with **Z3 / Bitwuzla / CVC5**:

1. **`emitBMC m depth`**: Bounded Model Checking from reset across cycles `0..depth-1`.
2. **`emitKInductionStep m k`**: **Unbounded $k$-Induction Step** from an ARBITRARY
   symbolic initial state — proving `HAssert` holds for **ALL time $t \in [0, \infty)$**!
3. **`emitExprEquivCEC name inputs lhs rhs`**: **Combinational Equivalence Checking (CEC)**
   proving two `HExpr`s produce bit-exact identical outputs over ALL $2^N$ input combinations!
4. **`emitModuleEquivCEC name m1 m2 outName`**: **Module-Level Combinational CEC**
   proving two wire-DAG `HModule`s (e.g. a hand-factored `bf16MulWire` DAG vs. reference
   `bf16MulExpr`, or `m` vs. `cseModule m`) are bit-exact equivalent over ALL $2^N$ inputs!
5. **`emitBMCWithModel m depth`**: BMC script emitting `(get-value ...)` traces on `sat`
   for automatic counterexample `.vcd` waveform generation (`LambdaHDL.Sim.SMTVCD`)!
-/

namespace LambdaHDL.Backend.SMT2

open LambdaHDL

private def smtVecIdxBits (n : Nat) : Nat :=
  if n <= 256 then 8 else 16

private def smtSort : HType → String
  | .bit => "Bool"
  | .bv w => s!"(_ BitVec {max w 1})"
  | .vec n el => s!"(Array (_ BitVec {smtVecIdxBits n}) {smtSort el})"

private def smtLitBV (w : Nat) (val : Nat) : String :=
  s!"(_ bv{val % (2 ^ max w 1)} {max w 1})"

private def smtVecModIdx (n iw : Nat) (ixStr : String) : String :=
  let idxW := smtVecIdxBits n
  if n <= 1 then smtLitBV idxW 0
  else
    let iw' := max iw 1
    let calcW := max idxW iw'
    let ixExt := if iw' < calcW then s!"((_ zero_extend {calcW - iw'}) {ixStr})" else ixStr
    let rem := s!"(bvurem {ixExt} {smtLitBV calcW n})"
    if calcW > idxW then s!"((_ extract {idxW - 1} 0) {rem})" else rem

private def smtInitVal : (t : HType) → t.denote → String
  | .bit, b => if b then "true" else "false"
  | .bv w, v => smtLitBV w v.toNat
  | .vec n el, f =>
    let idxW := smtVecIdxBits n
    let base := s!"((as const {smtSort (.vec n el)}) {smtInitVal el el.zero})"
    (List.finRange n).foldl (fun acc i =>
      s!"(store {acc} {smtLitBV idxW i.val} {smtInitVal el (f i)})") base

private partial def emitExprWithRef (refFn : String → String) : {ty : HType} → HExpr ty → String
  | _, .litBit b => if b then "true" else "false"
  | _, .litBV (w := w) v => smtLitBV w v.toNat
  | _, .ref _ nm => refFn nm
  | _, .bNot a => s!"(not {emitExprWithRef refFn a})"
  | _, .bAnd a b => s!"(and {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bOr  a b => s!"(or {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bXor a b => s!"(xor {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvAdd a b => s!"(bvadd {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvSub a b => s!"(bvsub {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvMul a b => s!"(bvmul {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvAnd a b => s!"(bvand {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvOr  a b => s!"(bvor {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvXor a b => s!"(bvxor {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvNot a => s!"(bvnot {emitExprWithRef refFn a})"
  | _, .bvShl (w := w) (sw := sw) a sh =>
    let w' := max w 1
    let sw' := max sw 1
    let sa := emitExprWithRef refFn a
    let ss := emitExprWithRef refFn sh
    if sw' < w' then s!"(bvshl {sa} ((_ zero_extend {w' - sw'}) {ss}))"
    else if sw' > w' then
      let shLow := s!"((_ extract {w' - 1} 0) {ss})"
      if w' < 2 ^ sw' then s!"(ite (bvuge {ss} {smtLitBV sw' w'}) {smtLitBV w' 0} (bvshl {sa} {shLow}))"
      else s!"(bvshl {sa} {shLow})"
    else s!"(bvshl {sa} {ss})"
  | _, .bvShr (w := w) (sw := sw) a sh =>
    let w' := max w 1
    let sw' := max sw 1
    let sa := emitExprWithRef refFn a
    let ss := emitExprWithRef refFn sh
    if sw' < w' then s!"(bvlshr {sa} ((_ zero_extend {w' - sw'}) {ss}))"
    else if sw' > w' then
      let shLow := s!"((_ extract {w' - 1} 0) {ss})"
      if w' < 2 ^ sw' then s!"(ite (bvuge {ss} {smtLitBV sw' w'}) {smtLitBV w' 0} (bvlshr {sa} {shLow}))"
      else s!"(bvlshr {sa} {shLow})"
    else s!"(bvlshr {sa} {ss})"
  | _, .bvAshr (w := w) (sw := sw) a sh =>
    let w' := max w 1
    let sw' := max sw 1
    let sa := emitExprWithRef refFn a
    let ss := emitExprWithRef refFn sh
    if sw' < w' then s!"(bvashr {sa} ((_ zero_extend {w' - sw'}) {ss}))"
    else if sw' > w' then
      let shLow := s!"((_ extract {w' - 1} 0) {ss})"
      if w' < 2 ^ sw' then
        let fillNeg := smtLitBV w' (2 ^ w' - 1)
        s!"(ite (bvuge {ss} {smtLitBV sw' w'}) (ite (= ((_ extract {w' - 1} {w' - 1}) {sa}) #b1) {fillNeg} {smtLitBV w' 0}) (bvashr {sa} {shLow}))"
      else s!"(bvashr {sa} {shLow})"
    else s!"(bvashr {sa} {ss})"
  | _, .bvEq  a b => s!"(= {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvUlt a b => s!"(bvult {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvSlt a b => s!"(bvslt {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvSlice (w := w) a lo len =>
    let w' := max w 1
    let len' := max len 1
    if lo >= w' then smtLitBV len' 0
    else if lo + len' <= w' then s!"((_ extract {lo + len' - 1} {lo}) {emitExprWithRef refFn a})"
    else
      let padW := lo + len' - w'
      s!"(concat {smtLitBV padW 0} ((_ extract {w' - 1} {lo}) {emitExprWithRef refFn a}))"
  | _, .bvCat hi lo => s!"(concat {emitExprWithRef refFn hi} {emitExprWithRef refFn lo})"
  | _, .bvZext (w := w) a ow =>
    if ow >= w then s!"((_ zero_extend {ow - w}) {emitExprWithRef refFn a})"
    else s!"((_ extract {ow - 1} 0) {emitExprWithRef refFn a})"
  | _, .bvSext (w := w) a ow =>
    if ow >= w then s!"((_ sign_extend {ow - w}) {emitExprWithRef refFn a})"
    else s!"((_ extract {ow - 1} 0) {emitExprWithRef refFn a})"
  | _, .mux c tV fV => s!"(ite {emitExprWithRef refFn c} {emitExprWithRef refFn tV} {emitExprWithRef refFn fV})"
  | _, .vecLit (n := n) (el := el) elems =>
    let idxW := smtVecIdxBits n
    let base := s!"((as const {smtSort (.vec n el)}) {smtInitVal el el.zero})"
    (List.finRange n).foldl (fun acc i =>
      s!"(store {acc} {smtLitBV idxW i.val} {emitExprWithRef refFn (elems i)})") base
  | _, .vecGet (n := n) v i => s!"(select {emitExprWithRef refFn v} {smtLitBV (smtVecIdxBits n) i.val})"
  | _, .vecIdx (n := n) (idxW := iw) _ v ix =>
    s!"(select {emitExprWithRef refFn v} {smtVecModIdx n iw (emitExprWithRef refFn ix)})"

private def emitExpr (t : Nat) {ty : HType} (e : HExpr ty) : String :=
  emitExprWithRef (fun nm => s!"{nm}_t{t}") e

private def smtMemSort (aw dw : Nat) : String :=
  s!"(Array (_ BitVec {max aw 1}) (_ BitVec {max dw 1}))"

private def smtMemInitVal (mem : MemDecl) : String :=
  let aw := max mem.addrWidth 1
  let dw := max mem.dataWidth 1
  let base := s!"((as const {smtMemSort aw dw}) {smtLitBV dw 0})"
  if mem.initData.isEmpty then base
  else
    let depth := min (2 ^ mem.addrWidth) mem.initData.size
    (List.range depth).foldl (fun acc i =>
      let v := mem.initData.getD i 0
      if v == 0 then acc
      else s!"(store {acc} {smtLitBV aw i} {smtLitBV dw v})") base

private def smtByteMaskedWord (oldWord newWord strb : String) (dw : Nat) : String :=
  let nBytes := max (dw / 8) 1
  if dw < 8 || dw % 8 != 0 then newWord
  else
    let byteExpr (b : Nat) : String :=
      let lo := b * 8
      let hi := lo + 7
      s!"(ite (= ((_ extract {b} {b}) {strb}) #b1) ((_ extract {hi} {lo}) {newWord}) ((_ extract {hi} {lo}) {oldWord}))"
    match nBytes with
    | 0 => newWord
    | 1 => byteExpr 0
    | n + 1 =>
      (List.range n).foldl (fun acc i => s!"(concat {byteExpr (i + 1)} {acc})") (byteExpr 0)

private def isPureROM (mem : MemDecl) : Bool :=
  !mem.initData.isEmpty &&
    match mem.wEn.opt with
    | .litBit false => true
    | _             => false

private def smtEmitMemInits (m : HModule) (pfx : String) (symbolic : Bool) : Array String := Id.run do
  let mut lines : Array String := #[]
  for mem in m.mems do
    let aw := max mem.addrWidth 1
    let dw := max mem.dataWidth 1
    let arrSort := smtMemSort aw dw
    -- CRITICAL SOUNDNESS: In symbolic k-induction, ONLY read-only ROMs (`wEn == false`) may be
    -- pinned to `initData`; any writable RAM must start from an arbitrary unconstrained array!
    if symbolic && !isPureROM mem then
      lines := lines.push s!"(declare-const {pfx}{mem.name}_arr_t0 {arrSort})"
    else
      lines := lines.push s!"(define-fun {pfx}{mem.name}_arr_t0 () {arrSort} {smtMemInitVal mem})"
    match mem.kind with
    | .syncBRAM =>
      if symbolic then
        lines := lines.push s!"(declare-const {pfx}{mem.name}_rdata_t0 (_ BitVec {dw}))"
        for rp in mem.extraReads do
          lines := lines.push s!"(declare-const {pfx}{mem.name}_{rp.suffix}_rdata_t0 (_ BitVec {dw}))"
      else
        lines := lines.push s!"(define-fun {pfx}{mem.name}_rdata_t0 () (_ BitVec {dw}) {smtLitBV dw 0})"
        for rp in mem.extraReads do
          lines := lines.push s!"(define-fun {pfx}{mem.name}_{rp.suffix}_rdata_t0 () (_ BitVec {dw}) {smtLitBV dw 0})"
    | .combLUT => pure ()
  lines

/-- A combinational definition node of a module's single-cycle SMT2 encoding. -/
private inductive CombNode where
  | wire (w : WireDecl)
  | lut (mem : MemDecl) (port : Option (MemReadPort mem.addrWidth))
  | sub (inst : SubModInst)

/-- Stable topological order of `(node, defined names, used names)` triples: repeatedly emits the
    FIRST node whose uses are all already defined (or are not defined by any node at all).
    Returns `none` on a combinational cycle. -/
private def topoOrder {α : Type} (nodes : List (α × List String × List String)) : Option (List α) :=
  let allDefs := nodes.flatMap (·.2.1)
  let rec go (fuel : Nat) (done : List α) (doneDefs : List String)
      (rem : List (α × List String × List String)) : Option (List α) :=
    match fuel with
    | 0 => if rem.isEmpty then some done else none
    | fuel' + 1 =>
      if rem.isEmpty then some done
      else
        match rem.findIdx? (fun (_, _, uses) => uses.all fun u => !allDefs.contains u || doneDefs.contains u) with
        | none => none
        | some i =>
          match rem[i]? with
          | none => none
          | some (n, defs, _) => go fuel' (done ++ [n]) (doneDefs ++ defs) (rem.eraseIdx i)
  go (nodes.length + 1) [] [] nodes

/-- Dependency-ordered schedule of a flat module's wires and `combLUT` read ports (`none` = cycle). -/
private def flatCombSchedule (m : HModule) : Option (List CombNode) :=
  topoOrder <|
    (m.wires.map fun w => (CombNode.wire w, [w.name], w.expr.freeRefs.map (·.1))) ++
    (m.mems.flatMap fun mem =>
      match mem.kind with
      | .combLUT =>
        (CombNode.lut mem none, [mem.name ++ "_rdata"], mem.rAddr.freeRefs.map (·.1)) ::
          mem.extraReads.map fun rp =>
            (CombNode.lut mem (some rp), [s!"{mem.name}_{rp.suffix}_rdata"], rp.rAddr.freeRefs.map (·.1))
      | .syncBRAM => [])

/-- Dependency-ordered schedule of a module's wires and submodule INSTANCES (instance granularity;
    `none` if the instance-level graph is cyclic, in which case hierarchical SMT2 fails closed). -/
private def subCombSchedule (m : HModule) : Option (List CombNode) :=
  topoOrder <|
    (m.wires.map fun w => (CombNode.wire w, [w.name], w.expr.freeRefs.map (·.1))) ++
    (m.submods.map fun sub =>
      (CombNode.sub sub, sub.outPorts.map (fun op => s!"{sub.instName}_{op.name}"),
        sub.inWires.flatMap fun iw => iw.expr.freeRefs.map (·.1)))

/-- Symbol used to make a script that hit an internal scheduling failure fail closed:
    it is never declared, so the undefined-symbol self-check (`checkScriptSymbols`) rejects it. -/
private def combCycleMarker : String := "(assert __lambdahdl_combinational_cycle_or_unsupported__)"

private def smtBuiltins : List String :=
  ["set-logic", "set-option", "set-info", "assert", "check-sat", "declare-const", "define-fun",
   "declare-fun", "get-value", "get-model", "exit", "and", "or", "not", "xor", "ite", "=", "=>",
   "distinct", "true", "false", "Bool", "Array", "BitVec", "_", "as", "const", "select", "store",
   "concat", "extract", "zero_extend", "sign_extend", "repeat", "bvadd", "bvsub", "bvmul", "bvand",
   "bvor", "bvxor", "bvnot", "bvneg", "bvshl", "bvlshr", "bvashr", "bvult", "bvslt", "bvule",
   "bvsle", "bvugt", "bvuge", "bvsgt", "bvsge", "bvurem", "bvudiv", "bvsrem", "bvsdiv", "bvcomp",
   "forall", "exists", "let", "QF_ABV", "QF_BV", "QF_AUFBV", "HORN", "ALL"]

private def smtTokenize (script : String) : List String := Id.run do
  let mut toks : Array String := #[]
  for line in script.splitOn "\n" do
    let code := (line.splitOn ";").headD ""
    let mut cur := ""
    for c in code.toList do
      if c == '(' || c == ')' then
        if !cur.isEmpty then toks := toks.push cur
        cur := ""
        toks := toks.push c.toString
      else if c == ' ' || c == '\t' || c == '\r' then
        if !cur.isEmpty then toks := toks.push cur
        cur := ""
      else cur := cur.push c
    if !cur.isEmpty then toks := toks.push cur
  return toks.toList

private def isSmtLiteralTok (t : String) : Bool :=
  t.startsWith "#b" || t.startsWith "#x" || (t.length > 0 && t.all Char.isDigit) ||
  (t.startsWith "bv" && t.length > 2 && (t.drop 2).all Char.isDigit)

/-- **Fail-closed SMT2 self-check**: every non-builtin symbol of `script` must be declared
    (`declare-const` / `define-fun` / `declare-fun`, or bound by `forall` / `let`) BEFORE use.
    Returns the first offending symbol. -/
def checkScriptSymbols (script : String) : Option String := Id.run do
  let toks := smtTokenize script
  let mut defined : Std.HashSet String := {}
  let mut pending : Option String := none   -- name defined when the current top-level form closes
  let mut depth : Nat := 0
  let mut expectName := false               -- next token is a declared name
  let mut binderDepth : List Nat := []      -- depths of open `forall`/`let` binder lists
  let mut expectBinderList := false
  let mut prev := ""
  for t in toks do
    if t == "(" then
      depth := depth + 1
      if expectBinderList then
        binderDepth := depth :: binderDepth
        expectBinderList := false
    else if t == ")" then
      match binderDepth with
      | d :: rest => if d == depth then binderDepth := rest
      | [] => pure ()
      depth := depth - 1
      if depth == 0 then
        if let some nm := pending then defined := defined.insert nm
        pending := none
    else if expectName then
      pending := some t
      expectName := false
    else if t == "declare-const" || t == "define-fun" || t == "declare-fun" then
      expectName := true
    else if t == "forall" || t == "exists" || t == "let" then
      expectBinderList := true
    else if prev == "(" && binderDepth.any (fun d => d + 1 == depth) then
      -- binder name inside a `forall`/`let` binder list
      defined := defined.insert t
    else if smtBuiltins.contains t || isSmtLiteralTok t then
      pure ()
    else if !defined.contains t then
      return some t
    prev := t
  return none

/-- Return `script` unchanged if it passes `checkScriptSymbols`; otherwise a fail-closed
    `; ERROR` script (`(assert true)` -> sat for safety queries, `(assert false)` for HORN). -/
def guardScript (script : String) : String :=
  match checkScriptSymbols script with
  | none => script
  | some sym =>
    let horn := (script.splitOn "(set-logic HORN)").length > 1
    s!"; ERROR: SMT2 self-check failed: undefined symbol '{sym}' (fail-closed)\n(set-logic {if horn then "HORN" else "QF_ABV"})\n(assert {if horn then "false" else "true"})\n(check-sat)\n"

/-- Flat (single-module) SMT2 emitters do not model submodules, blackboxes, or extra clock
    domains; they refuse such modules instead of silently dropping them. -/
private def flatUnsupported (m : HModule) : Option String :=
  if !m.submods.isEmpty then some s!"module {m.name} has submodules (use emitDesignBMC / emitDesignKInductionStep)"
  else if !m.blackboxes.isEmpty then some s!"module {m.name} has blackboxes (not modeled in SMT2)"
  else if !m.extraDomains.isEmpty then some s!"module {m.name} has extra clock domains (single-clock SMT2 encoding only)"
  else none

private def refuseScript (who msg : String) : String :=
  s!"; ERROR: {who} refuses: {msg} (fail-closed)\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"

/-- A proof-only asynchronous observation of a memory cell. The address may refer to
    input ports and registers. The probe introduces a bitvector reference named `name`. -/
structure MemoryProbe where
  name : String
  memory : String
  addressWidth : Nat
  address : HExpr (.bv addressWidth)

private def emitTransitionStep (m : HModule) (t : Nat) (emitNext : Bool)
    (probes : List MemoryProbe := []) :
    Array String × Array String × Array String × Array String := Id.run do
  let mut lines : Array String := #[s!"; --- Cycle {t} ---"]
  let mut assumes : Array String := #[]
  let mut props : Array String := #[]
  let mut covers : Array String := #[]
  for p in m.inputs do
    lines := lines.push s!"(declare-const {p.name}_t{t} {smtSort p.ty})"
  for probe in probes do
    match m.mems.find? (·.name == probe.memory) with
    | some mem =>
      let addr := emitExpr t probe.address
      lines := lines.push s!"(define-fun {probe.name}_t{t} () {smtSort (.bv mem.dataWidth)} (select {mem.name}_arr_t{t} {addr}))"
    | none => lines := lines.push s!"(assert {probe.name}_missing_memory)"
  -- Wires and combLUT read ports in true dependency order (combLUT -> wire -> combLUT chains)
  match flatCombSchedule m with
  | none => lines := lines.push combCycleMarker
  | some sched =>
    for node in sched do
      match node with
      | .wire w =>
        lines := lines.push s!"(define-fun {w.name}_t{t} () {smtSort w.ty} {emitExpr t w.expr.opt})"
      | .lut mem none =>
        lines := lines.push s!"(define-fun {mem.name}_rdata_t{t} () (_ BitVec {max mem.dataWidth 1}) (select {mem.name}_arr_t{t} {emitExpr t mem.rAddr.opt}))"
      | .lut mem (some rp) =>
        lines := lines.push s!"(define-fun {mem.name}_{rp.suffix}_rdata_t{t} () (_ BitVec {max mem.dataWidth 1}) (select {mem.name}_arr_t{t} {emitExpr t rp.rAddr.opt}))"
      | .sub _ => lines := lines.push combCycleMarker
  for a in m.assumes do
    let aName := s!"_assume_{a.name}_t{t}"
    lines := lines.push s!"(define-fun {aName} () Bool {emitExpr t a.cond.opt})"
    assumes := assumes.push aName
  for a in m.asserts do
    let propName := s!"_assert_{a.name}_t{t}"
    lines := lines.push s!"(define-fun {propName} () Bool {emitExpr t a.cond.opt})"
    props := props.push propName
  for c in m.covers do
    let cName := s!"_cover_{c.name}_t{t}"
    lines := lines.push s!"(define-fun {cName} () Bool {emitExpr t c.cond.opt})"
    covers := covers.push cName
  if emitNext then
    for r in m.regs do
      let mut curExpr := s!"{r.name}_t{t}"
      for rule in m.rules do
        let g := emitExpr t rule.guard.opt
        for u in rule.updates do
          match u with
          | .setReg rName _ val =>
            if rName == r.name then
              curExpr := s!"(ite {g} {emitExpr t val.opt} {curExpr})"
          | .setVecElem rName n iw _ _ idx val =>
            if rName == r.name then
              let ixMod := smtVecModIdx n iw (emitExpr t idx.opt)
              curExpr := s!"(ite {g} (store {curExpr} {ixMod} {emitExpr t val.opt}) {curExpr})"
      lines := lines.push s!"(define-fun {r.name}_t{t + 1} () {smtSort r.ty} {curExpr})"
    for mem in m.mems do
      let aw := max mem.addrWidth 1
      let dw := max mem.dataWidth 1
      let arrSort := smtMemSort aw dw
      let curArr := s!"{mem.name}_arr_t{t}"
      let wEnS := emitExpr t mem.wEn.opt
      let wAddrS := emitExpr t mem.wAddr.opt
      let wDataS := emitExpr t mem.wData.opt
      let wWord :=
        match mem.wStrb with
        | none => wDataS
        | some sExpr => smtByteMaskedWord s!"(select {curArr} {wAddrS})" wDataS (emitExpr t sExpr.opt) dw
      let nextArr :=
        match mem.wEn.opt with
        | .litBit false => curArr
        | _ => s!"(ite {wEnS} (store {curArr} {wAddrS} {wWord}) {curArr})"
      lines := lines.push s!"(define-fun {mem.name}_arr_t{t + 1} () {arrSort} {nextArr})"
      match mem.kind with
      | .syncBRAM =>
        let rAddrS := emitExpr t mem.rAddr.opt
        let rEnS := emitExpr t mem.rEn.opt
        let nextRd :=
          match mem.rEn.opt with
          | .litBit true => s!"(select {curArr} {rAddrS})"
          | _ => s!"(ite {rEnS} (select {curArr} {rAddrS}) {mem.name}_rdata_t{t})"
        lines := lines.push s!"(define-fun {mem.name}_rdata_t{t + 1} () (_ BitVec {dw}) {nextRd})"
        for rp in mem.extraReads do
          let rpAddrS := emitExpr t rp.rAddr.opt
          let rpEnS := emitExpr t rp.rEn.opt
          let nextRp :=
            match rp.rEn.opt with
            | .litBit true => s!"(select {curArr} {rpAddrS})"
            | _ => s!"(ite {rpEnS} (select {curArr} {rpAddrS}) {mem.name}_{rp.suffix}_rdata_t{t})"
          lines := lines.push s!"(define-fun {mem.name}_{rp.suffix}_rdata_t{t + 1} () (_ BitVec {dw}) {nextRp})"
      | .combLUT => pure ()
  (lines, assumes, props, covers)

private def smtAndList (terms : List String) : String :=
  match terms with
  | [] => "true"
  | [x] => x
  | _ => s!"(and {String.intercalate " " terms})"

/-- Emit a `depth`-cycle SMT-LIB2 Bounded Model Checking (Base Case) script from reset,
    modeling registers, wires, guarded rules, `MemDecl` (`syncBRAM`/`combLUT`/`wStrb`/`initData`),
    and prefix-scoped environmental assumptions (`HAssume`).
    Fails closed (`(assert true)` -> `sat`) if `depth == 0` or `m.asserts.isEmpty`! -/
def emitBMC (m : HModule) (depth : Nat := 16) (probes : List MemoryProbe := []) : String := Id.run do
  if let some msg := flatUnsupported m then return refuseScript "emitBMC" msg
  if depth == 0 || m.asserts.isEmpty then
    return s!"; ERROR: emitBMC called with depth={depth}, asserts={m.asserts.length} (fail-closed)\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.15 SMT-LIB2 BMC Emitter (prefix-scoped assumptions)",
    s!"; Module: {m.name} | Bound: {depth} cycles | Mems: {m.mems.length} | Assumes: {m.assumes.length} | Asserts: {m.asserts.length}",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(define-fun {r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
  lines := lines ++ smtEmitMemInits m "" false
  let mut badProps : Array String := #[]
  for t in [0:depth] do
    let (stepLines, assumes, props, _) := emitTransitionStep m t (t + 1 < depth) probes
    lines := lines ++ stepLines
    let prevTerms := if t == 0 then [] else [s!"_bmc_assume_pfx_t{t - 1}"]
    let pfxExpr := smtAndList (prevTerms ++ assumes.toList)
    let pfxName := s!"_bmc_assume_pfx_t{t}"
    lines := lines.push s!"(define-fun {pfxName} () Bool {pfxExpr})"
    for p in props do
      badProps := badProps.push s!"(and {pfxName} (not {p}))"
  lines := lines.push ""
  if badProps.isEmpty then
    lines := lines.push "; ERROR: empty BMC assertion obligation (fail-closed)"
    lines := lines.push "(assert true)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " badProps.toList}))"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- Emit a BMC script that ALSO prints concrete scalar/bitvector `(get-value ...)` traces
    whenever `check-sat` returns `sat` (consumed by `LambdaHDL.Sim.SMTVCD` to dump `.vcd`!). -/
def emitBMCWithModel (m : HModule) (depth : Nat := 8) : String := Id.run do
  let base := emitBMC m depth
  let mut syms : Array String := #[]
  for t in [0:depth] do
    for p in m.inputs do
      match p.ty with
      | .bit | .bv _ => syms := syms.push s!"{p.name}_t{t}"
      | .vec _ _ => pure ()
    for r in m.regs do
      match r.ty with
      | .bit | .bv _ => syms := syms.push s!"{r.name}_t{t}"
      | .vec _ _ => pure ()
    for a in m.asserts do
      syms := syms.push s!"_assert_{a.name}_t{t}"
  if syms.isEmpty || base.startsWith "; ERROR" then base
  else guardScript (base ++ s!"(get-value ({String.intercalate " " syms.toList}))\n")

/-- Emit an **Unbounded $k$-Induction Step** script (starts from ARBITRARY symbolic registers & memories!),
    incorporating all environmental assumptions (`HAssume`) at every cycle `0..k`.
    If `emitBMC m k` = `unsat` AND `emitKInductionStep m k` = `unsat`, then EVERY `HAssert`
    in `m` is **PROVED TO HOLD FOR ALL TIME $t \in [0, \infty)$**! -/
def emitKInductionStep (m : HModule) (k : Nat := 2)
    (probes : List MemoryProbe := []) : String := Id.run do
  if let some msg := flatUnsupported m then return refuseScript "emitKInductionStep" msg
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.15 Unbounded k-Induction Step (k={k})",
    s!"; Module: {m.name} | Arbitrary symbolic initial state -> proves safety for ALL t >= 0!",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(declare-const {r.name}_t0 {smtSort r.ty})"
  lines := lines ++ smtEmitMemInits m "" true
  let mut envAssumes  : Array String := #[]
  let mut assumeProps : Array String := #[]
  let mut targetBad   : Array String := #[]
  for t in [0:(k + 1)] do
    let (stepLines, assumes, props, _) := emitTransitionStep m t (t < k) probes
    lines := lines ++ stepLines
    envAssumes := envAssumes ++ assumes
    if t < k then
      for p in props do assumeProps := assumeProps.push p
    else
      for p in props do targetBad := targetBad.push s!"(not {p})"
  lines := lines.push ""
  for as in envAssumes do
    lines := lines.push s!"(assert {as})"
  for ap in assumeProps do
    lines := lines.push s!"(assert {ap})"
  if targetBad.isEmpty then
    lines := lines.push "; ERROR: empty k-induction assertion obligation (fail-closed)"
    lines := lines.push "(assert true)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- **Formal Reachability Check (`emitCoverBMC`)**:
    Proves that `HCover` named `coverName` is ACTUALLY REACHABLE from reset within `depth` cycles
    (while satisfying prefix-scoped `HAssume`s and `HAssert`s up through the witness cycle).
    Z3 MUST return **`sat`** (witness found!) — eliminating vacuous formal proofs! -/
def emitCoverBMC (m : HModule) (coverName : String) (depth : Nat := 16) : String := Id.run do
  if let some msg := flatUnsupported m then
    return s!"; ERROR: emitCoverBMC refuses: {msg} (fail-closed)\n(set-logic QF_ABV)\n(assert false)\n(check-sat)\n"
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.15 Reachability Cover Check (MUST return sat!)",
    s!"; Module: {m.name} | Cover: {coverName} | Bound: {depth} cycles",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(define-fun {r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
  lines := lines ++ smtEmitMemInits m "" false
  let mut coverHits : Array String := #[]
  for t in [0:depth] do
    let (stepLines, assumes, props, _) := emitTransitionStep m t (t + 1 < depth)
    lines := lines ++ stepLines
    let prevOk := if t == 0 then [] else [s!"_cov_ok_t{t - 1}"]
    let okName := s!"_cov_ok_t{t}"
    lines := lines.push s!"(define-fun {okName} () Bool {smtAndList (prevOk ++ assumes.toList ++ props.toList)})"
    if m.covers.any (·.name == coverName) then
      coverHits := coverHits.push s!"(and {okName} _cover_{coverName}_t{t})"
  lines := lines.push ""
  if coverHits.isEmpty then
    lines := lines.push "; ERROR: cover point not found"
    lines := lines.push "(assert false)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " coverHits.toList}))"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- **Automatic Unbounded IC3 / PDR Verification via Z3 Spacer (`emitCHC`)**:
    Emits a Constrained Horn Clause (`HORN`) problem asking Z3 Spacer to **automatically
    synthesize an unbounded inductive invariant `Inv(state)`** proving ALL `HAssert`s hold
    for ALL time $t \in [0, \infty)$ without hand-written shadow monitors!
    - Z3 returns **`sat`** → SAFE for ALL $t \ge 0$ (inductive invariant found!)
    - Z3 returns **`unsat`** → UNSAFE (counterexample trace reaches assertion violation!)
    Fails closed (`(assert false)` -> `unsat`) on empty assertions or unsupported hierarchy/blackboxes. -/
def emitCHC (m : HModule) : String := Id.run do
  if m.asserts.isEmpty || !m.submods.isEmpty || !m.blackboxes.isEmpty || !m.extraDomains.isEmpty then
    return s!"; ERROR: emitCHC requires single-clock flat module with >=1 assert (fail-closed)\n(set-logic HORN)\n(assert false)\n(check-sat)\n"
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.15 Z3 Spacer (IC3/PDR) Constrained Horn Clause Emitter",
    s!"; Module: {m.name} | sat = SAFE (unbounded invariant synthesized!), unsat = BUG FOUND!",
    "(set-logic HORN)",
    ""
  ]
  -- State tuple = all registers (plus any BRAM arrays/latches); dummy unit Bool if stateless
  let mut stateVars : Array (String × String × String) := #[] -- (name, sort, initVal)
  for r in m.regs do
    stateVars := stateVars.push (r.name, smtSort r.ty, smtInitVal r.ty r.init)
  for mem in m.mems do
    let aw := max mem.addrWidth 1
    let dw := max mem.dataWidth 1
    stateVars := stateVars.push (s!"{mem.name}_arr", smtMemSort aw dw, smtMemInitVal mem)
    match mem.kind with
    | .syncBRAM =>
      stateVars := stateVars.push (s!"{mem.name}_rdata", s!"(_ BitVec {dw})", smtLitBV dw 0)
      for rp in mem.extraReads do
        stateVars := stateVars.push (s!"{mem.name}_{rp.suffix}_rdata", s!"(_ BitVec {dw})", smtLitBV dw 0)
    | .combLUT => pure ()
  let stateless := stateVars.isEmpty
  if stateless then
    stateVars := stateVars.push ("_chc_unit_s", "Bool", "true")
  let invSorts := String.intercalate " " (stateVars.toList.map fun (_, s, _) => s)
  lines := lines.push s!"(declare-fun Inv ({invSorts}) Bool)"
  let initArgs := String.intercalate " " (stateVars.toList.map fun (_, _, iv) => iv)
  lines := lines.push s!"(assert (Inv {initArgs}))"

  -- Quantified binders: all state vars + all input ports
  let mut qBinders : Array String := #[]
  for (nm, s, _) in stateVars do
    qBinders := qBinders.push s!"({nm} {s})"
  for p in m.inputs do
    qBinders := qBinders.push s!"({p.name} {smtSort p.ty})"
  let qStr := String.intercalate " " qBinders.toList
  let curInvCall := s!"(Inv {String.intercalate " " (stateVars.toList.map fun (nm, _, _) => nm)})"

  -- Build nested `let` bindings for wires (and combLUT reads)
  let mut letBindings : Array (String × String) := #[]
  match flatCombSchedule m with
  | none => return s!"; ERROR: emitCHC combinational cycle in {m.name} (fail-closed)\n(set-logic HORN)\n(assert false)\n(check-sat)\n"
  | some sched =>
    for node in sched do
      match node with
      | .wire w => letBindings := letBindings.push (w.name, emitExprWithRef id w.expr.opt)
      | .lut mem none =>
        letBindings := letBindings.push (s!"{mem.name}_rdata", s!"(select {mem.name}_arr {emitExprWithRef id mem.rAddr.opt})")
      | .lut mem (some rp) =>
        letBindings := letBindings.push (s!"{mem.name}_{rp.suffix}_rdata", s!"(select {mem.name}_arr {emitExprWithRef id rp.rAddr.opt})")
      | .sub _ => pure ()
  -- IR-level scope check: every reference must be a state var, input, or EARLIER let binding
  let mut scope : List String := stateVars.toList.map (·.1) ++ m.inputs.map (·.name)
  for (nm, _) in letBindings do scope := nm :: scope
  let mut allRefs : List String := []
  for w in m.wires do allRefs := allRefs ++ w.expr.freeRefs.map (·.1)
  for r in m.rules do
    allRefs := allRefs ++ r.guard.freeRefs.map (·.1) ++ r.updates.flatMap fun u => u.freeRefs.map (·.1)
  for a in m.asserts do allRefs := allRefs ++ a.cond.freeRefs.map (·.1)
  for a in m.assumes do allRefs := allRefs ++ a.cond.freeRefs.map (·.1)
  for mem in m.mems do
    allRefs := allRefs ++ (mem.rAddr.freeRefs ++ mem.rEn.freeRefs ++ mem.wEn.freeRefs ++
      mem.wAddr.freeRefs ++ mem.wData.freeRefs).map (·.1)
  if let some bad := allRefs.find? (fun r => !scope.contains r) then
    return s!"; ERROR: emitCHC undefined signal reference '{bad}' in {m.name} (fail-closed)\n(set-logic HORN)\n(assert false)\n(check-sat)\n"

  let wrapLets (body : String) : String :=
    letBindings.foldr (fun (nm, rhs) acc => s!"(let (({nm} {rhs})) {acc})") body

  let assumeConjs : List String := m.assumes.map fun a => emitExprWithRef id a.cond.opt
  let precondList := curInvCall :: assumeConjs
  let precond := if precondList.length == 1 then curInvCall else s!"(and {String.intercalate " " precondList})"

  -- Next state expressions
  let mut nextStateExprs : Array String := #[]
  for r in m.regs do
    let mut curExpr := r.name
    for rule in m.rules do
      let g := emitExprWithRef id rule.guard.opt
      for u in rule.updates do
        match u with
        | .setReg rName _ val =>
          if rName == r.name then
            curExpr := s!"(ite {g} {emitExprWithRef id val.opt} {curExpr})"
        | .setVecElem rName n iw _ _ idx val =>
          if rName == r.name then
            let ixMod := smtVecModIdx n iw (emitExprWithRef id idx.opt)
            curExpr := s!"(ite {g} (store {curExpr} {ixMod} {emitExprWithRef id val.opt}) {curExpr})"
    nextStateExprs := nextStateExprs.push curExpr
  for mem in m.mems do
    let dw := max mem.dataWidth 1
    let curArr := s!"{mem.name}_arr"
    let wEnS := emitExprWithRef id mem.wEn.opt
    let wAddrS := emitExprWithRef id mem.wAddr.opt
    let wDataS := emitExprWithRef id mem.wData.opt
    let wWord :=
      match mem.wStrb with
      | none => wDataS
      | some sExpr => smtByteMaskedWord s!"(select {curArr} {wAddrS})" wDataS (emitExprWithRef id sExpr.opt) dw
    let nextArr :=
      match mem.wEn.opt with
      | .litBit false => curArr
      | _ => s!"(ite {wEnS} (store {curArr} {wAddrS} {wWord}) {curArr})"
    nextStateExprs := nextStateExprs.push nextArr
    match mem.kind with
    | .syncBRAM =>
      let rAddrS := emitExprWithRef id mem.rAddr.opt
      let rEnS := emitExprWithRef id mem.rEn.opt
      let nextRd :=
        match mem.rEn.opt with
        | .litBit true => s!"(select {curArr} {rAddrS})"
        | _ => s!"(ite {rEnS} (select {curArr} {rAddrS}) {mem.name}_rdata)"
      nextStateExprs := nextStateExprs.push nextRd
      for rp in mem.extraReads do
        let rpAddrS := emitExprWithRef id rp.rAddr.opt
        let rpEnS := emitExprWithRef id rp.rEn.opt
        let nextRp :=
          match rp.rEn.opt with
          | .litBit true => s!"(select {curArr} {rpAddrS})"
          | _ => s!"(ite {rpEnS} (select {curArr} {rpAddrS}) {mem.name}_{rp.suffix}_rdata)"
        nextStateExprs := nextStateExprs.push nextRp
    | .combLUT => pure ()
  if stateless then
    nextStateExprs := nextStateExprs.push "true"

  let nextInvCall := s!"(Inv {String.intercalate " " nextStateExprs.toList})"
  let transBody := wrapLets s!"(=> {precond} {nextInvCall})"
  lines := lines.push s!"(assert (forall ({qStr}) {transBody}))"

  -- Safety query: Inv(s) ∧ assumes => every HAssert holds!
  for a in m.asserts do
    let propS := emitExprWithRef id a.cond.opt
    let safeBody := wrapLets s!"(=> {precond} {propS})"
    lines := lines.push s!"(assert (forall ({qStr}) {safeBody}))"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- **Lean ↔ SMT2 Differential Equivalence Oracle (`emitTraceEquivCheck`)**:
    Constrains all inputs of `m` to a concrete trace `inputs` and checks whether the
    SMT2 transition encoding agrees 100% bit-for-bit with Lean's `runModule` outputs
    `expectedOuts` at every cycle. Z3 returning **`unsat`** certifies ZERO semantics drift
    between Lean's executable semantics and `SMT2.lean`! -/
def emitTraceEquivCheck (m : HModule) (inputs : List HEnv) (expectedOuts : List HEnv) : String := Id.run do
  if let some msg := flatUnsupported m then return refuseScript "emitTraceEquivCheck" msg
  if inputs.length != expectedOuts.length || inputs.isEmpty || m.outputs.isEmpty then
    return s!"; ERROR: emitTraceEquivCheck empty or mismatched trace lengths ({inputs.length} vs {expectedOuts.length}, outs={m.outputs.length})\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  let depth := inputs.length
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.15 Lean <-> SMT2 Semantics Differential Check",
    s!"; Module: {m.name} | Cycles: {depth} | unsat = 100% bit-exact agreement!",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(define-fun {r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
  lines := lines ++ smtEmitMemInits m "" false
  let mut mismatches : Array String := #[]
  for t in [0:depth] do
    let (stepLines, _, _, _) := emitTransitionStep m t (t + 1 < depth)
    lines := lines ++ stepLines
    let inp := inputs.getD t HEnv.empty
    let exp := expectedOuts.getD t HEnv.empty
    for p in m.inputs do
      lines := lines.push s!"(assert (= {p.name}_t{t} {smtInitVal p.ty (inp.lookup p.ty p.name)}))"
    for o in m.outputs do
      let oSym := s!"_out_{o.name}_t{t}"
      lines := lines.push s!"(define-fun {oSym} () {smtSort o.ty} {emitExpr t o.expr.opt})"
      mismatches := mismatches.push s!"(not (= {oSym} {smtInitVal o.ty (exp.lookup o.ty o.name)}))"
  lines := lines.push ""
  if mismatches.isEmpty then
    lines := lines.push "; ERROR: empty trace oracle comparison (fail-closed)"
    lines := lines.push "(assert true)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " mismatches.toList}))"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-! ## Hierarchical & Compositional Assume-Guarantee SMT-LIB2 Verification (`HDesign`) -/

private def emitDesignRegInits (fuel : Nat) (lookupMod : String → Option HModule)
    (pfx : String) (m : HModule) (symbolic : Bool) : Array String := Id.run do
  let mut lines : Array String := #[]
  for r in m.regs do
    if symbolic then
      lines := lines.push s!"(declare-const {pfx}{r.name}_t0 {smtSort r.ty})"
    else
      lines := lines.push s!"(define-fun {pfx}{r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
  match fuel with
  | 0 => pure ()
  | fuel' + 1 =>
    for sub in m.submods do
      match lookupMod sub.moduleName with
      | some cm =>
        lines := lines ++ emitDesignRegInits fuel' lookupMod s!"{pfx}{sub.instName}_" cm symbolic
      | none => pure ()
  lines

private def emitDesignStep (fuel : Nat) (lookupMod : String → Option HModule)
    (pfx : String) (m : HModule) (t : Nat) (emitNext : Bool) :
    Array String × Array String × Array String := Id.run do
  let refFn (nm : String) : String := s!"{pfx}{nm}_t{t}"
  let mut lines : Array String := #[]
  let mut assumes : Array String := #[]
  let mut asserts : Array String := #[]
  if pfx.isEmpty then
    lines := lines.push s!"; --- Cycle {t} ---"
    for p in m.inputs do
      lines := lines.push s!"(declare-const {p.name}_t{t} {smtSort p.ty})"
  -- Wires and child instances in dependency order (submod -> wire -> submod chains)
  match subCombSchedule m with
  | none => lines := lines.push combCycleMarker
  | some sched =>
    for node in sched do
      match node with
      | .wire w =>
        lines := lines.push s!"(define-fun {pfx}{w.name}_t{t} () {smtSort w.ty} {emitExprWithRef refFn w.expr.opt})"
      | .lut _ _ => lines := lines.push combCycleMarker
      | .sub sub =>
        match fuel with
        | 0 => lines := lines.push combCycleMarker
        | fuel' + 1 =>
          match lookupMod sub.moduleName with
          | some cm =>
            let childPfx := s!"{pfx}{sub.instName}_"
            let childRef (nm : String) : String := s!"{childPfx}{nm}_t{t}"
            for iw in sub.inWires do
              lines := lines.push s!"(define-fun {childPfx}{iw.portName}_t{t} () {smtSort iw.ty} {emitExprWithRef refFn iw.expr.opt})"
            let (cLines, cAssumes, cAsserts) := emitDesignStep fuel' lookupMod childPfx cm t emitNext
            lines := lines ++ cLines
            assumes := assumes ++ cAssumes
            asserts := asserts ++ cAsserts
            for co in cm.outputs do
              lines := lines.push s!"(define-fun {childPfx}{co.name}_t{t} () {smtSort co.ty} {emitExprWithRef childRef co.expr.opt})"
          | none => lines := lines.push combCycleMarker
  for a in m.assumes do
    let aName := s!"_assume_{pfx}{a.name}_t{t}"
    lines := lines.push s!"(define-fun {aName} () Bool {emitExprWithRef refFn a.cond.opt})"
    -- CRITICAL SOUNDNESS: Only top-level assumes are environmental assumptions;
    -- child submodule assumes are PROOF OBLIGATIONS the parent MUST discharge!
    if pfx.isEmpty then
      assumes := assumes.push aName
    else
      asserts := asserts.push aName
  for a in m.asserts do
    let pName := s!"_assert_{pfx}{a.name}_t{t}"
    lines := lines.push s!"(define-fun {pName} () Bool {emitExprWithRef refFn a.cond.opt})"
    asserts := asserts.push pName
  if emitNext then
    for r in m.regs do
      let mut curExpr := s!"{pfx}{r.name}_t{t}"
      for rule in m.rules do
        let g := emitExprWithRef refFn rule.guard.opt
        for u in rule.updates do
          match u with
          | .setReg rName _ val =>
            if rName == r.name then
              curExpr := s!"(ite {g} {emitExprWithRef refFn val.opt} {curExpr})"
          | .setVecElem rName n iw _ _ idx val =>
            if rName == r.name then
              let ixMod := smtVecModIdx n iw (emitExprWithRef refFn idx.opt)
              curExpr := s!"(ite {g} (store {curExpr} {ixMod} {emitExprWithRef refFn val.opt}) {curExpr})"
      lines := lines.push s!"(define-fun {pfx}{r.name}_t{t + 1} () {smtSort r.ty} {curExpr})"
  (lines, assumes, asserts)

private def designHasUnsupportedHierFeatures (d : HDesign) : Bool :=
  d.modules.any fun m => !m.mems.isEmpty || !m.blackboxes.isEmpty || !m.extraDomains.isEmpty

/-- **Hierarchical Multi-Module SMT-LIB2 BMC (`emitDesignBMC`)**:
    Unrolls an entire hierarchical `HDesign` (parent + all `SubModInst`s recursively)
    from reset over `depth` cycles, prefix-scoping top-level `HAssume`s and checking
    all parent/child `HAssert`s AND child `HAssume` preconditions! -/
def emitDesignBMC (d : HDesign) (depth : Nat := 12) : String := Id.run do
  if depth == 0 || designHasUnsupportedHierFeatures d then
    return "; ERROR: emitDesignBMC requires depth > 0 and single-clock memory-free/blackbox-free modules (fail-closed)\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  match d.findModule d.top with
  | none => "; ERROR: top module not found\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  | some topMod =>
    let fuel := d.modules.length + 1
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL v0.15 Hierarchical SMT-LIB2 BMC Emitter (prefix-scoped)",
      s!"; Design: {d.top} ({d.modules.length} module(s)) | Bound: {depth} cycles",
      "(set-logic QF_ABV)",
      ""
    ]
    lines := lines ++ emitDesignRegInits fuel d.findModule "" topMod false
    let mut badProps : Array String := #[]
    for t in [0:depth] do
      let (sLines, assumes, asserts) := emitDesignStep fuel d.findModule "" topMod t (t + 1 < depth)
      lines := lines ++ sLines
      let prevTerms := if t == 0 then [] else [s!"_hbmc_assume_pfx_t{t - 1}"]
      let pfxName := s!"_hbmc_assume_pfx_t{t}"
      lines := lines.push s!"(define-fun {pfxName} () Bool {smtAndList (prevTerms ++ assumes.toList)})"
      for p in asserts do badProps := badProps.push s!"(and {pfxName} (not {p}))"
    lines := lines.push ""
    if badProps.isEmpty then
      lines := lines.push "; ERROR: empty hierarchical BMC assertion obligation (fail-closed)"
      lines := lines.push "(assert true)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " badProps.toList}))"
    lines := lines.push "(check-sat)"
    guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- **Hierarchical Multi-Module Unbounded $k$-Induction (`emitDesignKInductionStep`)**:
    Starts EVERY register across the entire module hierarchy from arbitrary symbolic state,
    proving ALL parent + child `HAssert`s (and child `HAssume`s) hold for **ALL time $t \in [0, \infty)$**! -/
def emitDesignKInductionStep (d : HDesign) (k : Nat := 2) : String := Id.run do
  if designHasUnsupportedHierFeatures d then
    return "; ERROR: emitDesignKInductionStep requires single-clock memory-free/blackbox-free modules (fail-closed)\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  match d.findModule d.top with
  | none => "; ERROR: top module not found\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  | some topMod =>
    let fuel := d.modules.length + 1
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL v0.15 Hierarchical Unbounded k-Induction (k={k})",
      s!"; Design: {d.top} ({d.modules.length} module(s)) | Proves safety for ALL t >= 0!",
      "(set-logic QF_ABV)",
      ""
    ]
    lines := lines ++ emitDesignRegInits fuel d.findModule "" topMod true
    let mut envAssumes  : Array String := #[]
    let mut assumeProps : Array String := #[]
    let mut targetBad   : Array String := #[]
    for t in [0:(k + 1)] do
      let (sLines, assumes, asserts) := emitDesignStep fuel d.findModule "" topMod t (t < k)
      lines := lines ++ sLines
      envAssumes := envAssumes ++ assumes
      if t < k then
        for p in asserts do assumeProps := assumeProps.push p
      else
        for p in asserts do targetBad := targetBad.push s!"(not {p})"
    lines := lines.push ""
    for as in envAssumes do
      lines := lines.push s!"(assert {as})"
    for ap in assumeProps do
      lines := lines.push s!"(assert {ap})"
    if targetBad.isEmpty then
      lines := lines.push "; ERROR: empty hierarchical k-induction obligation (fail-closed)"
      lines := lines.push "(assert true)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
    lines := lines.push "(check-sat)"
    guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- Hierarchical reachability check: the top-level `HCover` `coverName` of `d` is reachable from
    reset within `depth` cycles on a trace where every top-level assumption, every child
    assumption (a proof obligation of the parent) and every assertion has held so far.
    Z3 must answer `sat`. Refuses (`unsat`) if the cover is missing or the design is unsupported. -/
def emitDesignCoverBMC (d : HDesign) (coverName : String) (depth : Nat := 12) : String := Id.run do
  let refuse (msg : String) : String :=
    s!"; ERROR: emitDesignCoverBMC refuses: {msg} (fail-closed)\n(set-logic QF_ABV)\n(assert false)\n(check-sat)\n"
  if depth == 0 || designHasUnsupportedHierFeatures d then
    return refuse "requires depth > 0 and single-clock memory-free/blackbox-free modules"
  match d.findModule d.top with
  | none => refuse "top module not found"
  | some topMod =>
    let some cov := topMod.covers.find? (·.name == coverName)
      | refuse s!"cover point {coverName} not found in {d.top}"
    let fuel := d.modules.length + 1
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL Hierarchical Reachability Cover Check (MUST return sat!)",
      s!"; Design: {d.top} | Cover: {coverName} | Bound: {depth} cycles",
      "(set-logic QF_ABV)",
      ""
    ]
    lines := lines ++ emitDesignRegInits fuel d.findModule "" topMod false
    let mut hits : Array String := #[]
    for t in [0:depth] do
      let (sLines, assumes, asserts) := emitDesignStep fuel d.findModule "" topMod t (t + 1 < depth)
      lines := lines ++ sLines
      let cName := s!"_cover_{coverName}_t{t}"
      lines := lines.push s!"(define-fun {cName} () Bool {emitExprWithRef (fun nm => s!"{nm}_t{t}") cov.cond.opt})"
      let prevOk := if t == 0 then [] else [s!"_hcov_ok_t{t - 1}"]
      let okName := s!"_hcov_ok_t{t}"
      lines := lines.push s!"(define-fun {okName} () Bool {smtAndList (prevOk ++ assumes.toList ++ asserts.toList)})"
      hits := hits.push s!"(and {okName} {cName})"
    lines := lines.push ""
    lines := lines.push s!"(assert (or {String.intercalate " " hits.toList}))"
    lines := lines.push "(check-sat)"
    guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- **Hierarchical Lean ↔ SMT2 Differential Oracle (`emitDesignTraceEquivCheck`)**: constrains the
    top-level inputs of `d` to a concrete trace and asserts that SOME top-level output differs
    from Lean's `runDesign` result. `unsat` = the hierarchical SMT2 encoding (dependency-ordered
    wires + child instances) agrees bit-for-bit with Lean at every cycle. -/
def emitDesignTraceEquivCheck (d : HDesign) (inputs : List HEnv) (expectedOuts : List HEnv) : String := Id.run do
  if inputs.length != expectedOuts.length || inputs.isEmpty || designHasUnsupportedHierFeatures d then
    return "; ERROR: emitDesignTraceEquivCheck requires a non-empty matched trace and memory/blackbox-free single-clock modules (fail-closed)\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  match d.findModule d.top with
  | none => return "; ERROR: top module not found\n(set-logic QF_ABV)\n(assert true)\n(check-sat)\n"
  | some topMod =>
    let fuel := d.modules.length + 1
    let depth := inputs.length
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL Hierarchical Lean <-> SMT2 Differential Check",
      s!"; Design: {d.top} | Cycles: {depth} | unsat = bit-exact agreement",
      "(set-logic QF_ABV)",
      ""
    ]
    lines := lines ++ emitDesignRegInits fuel d.findModule "" topMod false
    let mut mismatches : Array String := #[]
    for t in [0:depth] do
      let (sLines, _, _) := emitDesignStep fuel d.findModule "" topMod t (t + 1 < depth)
      lines := lines ++ sLines
      let inp := inputs.getD t HEnv.empty
      let exp := expectedOuts.getD t HEnv.empty
      for p in topMod.inputs do
        lines := lines.push s!"(assert (= {p.name}_t{t} {smtInitVal p.ty (inp.lookup p.ty p.name)}))"
      for o in topMod.outputs do
        let oSym := s!"_out_{o.name}_t{t}"
        lines := lines.push s!"(define-fun {oSym} () {smtSort o.ty} {emitExpr t o.expr.opt})"
        mismatches := mismatches.push s!"(not (= {oSym} {smtInitVal o.ty (exp.lookup o.ty o.name)}))"
    lines := lines.push ""
    if mismatches.isEmpty then
      lines := lines.push "; ERROR: empty trace oracle comparison (fail-closed)"
      lines := lines.push "(assert true)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " mismatches.toList}))"
    lines := lines.push "(check-sat)"
    guardScript (String.intercalate "\n" lines.toList ++ "\n")

private def contractAnd (terms : List String) : String :=
  match terms with
  | [] => "true"
  | [term] => term
  | _ => s!"(and {String.intercalate " " terms})"

private def emitCompositionalQuery (d : HDesign) (cycles : Nat) (induction : Bool) :
    String := Id.run do
  let fail (msg : String) := s!"; ERROR: {msg}\n(assert true)\n(check-sat)\n"
  match d.findModule d.top with
  | none => return fail "top module not found"
  | some topMod =>
    if !topMod.mems.isEmpty || !topMod.blackboxes.isEmpty || !topMod.extraDomains.isEmpty then
      return fail "compositional checking requires a single-clock parent without memories or blackboxes"
    let mut lines : Array String := #[
      s!"; LambdaHDL compositional contract query for {d.top} ({cycles} cycles)",
      "(set-logic QF_ABV)",
      ""
    ]
    for r in topMod.regs do
      lines := lines.push <| if induction then
        s!"(declare-const {r.name}_t0 {smtSort r.ty})"
      else
        s!"(define-fun {r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
    let some sched := subCombSchedule topMod
      | return fail "compositional checking: cyclic wire/instance dependency graph"
    let mut assumeProps : Array String := #[]
    let mut targetBad   : Array String := #[]
    for t in [0:cycles] do
      let refFn (nm : String) : String := s!"{nm}_t{t}"
      lines := lines.push s!"; --- Cycle {t} ---"
      for p in topMod.inputs do
        lines := lines.push s!"(declare-const {p.name}_t{t} {smtSort p.ty})"
      let mut cycleObligations : Array String := #[]
      let mut cycleContext : List String := if t == 0 then [] else [s!"_contract_context_t{t - 1}"]
      for node in sched do
        match node with
        | .wire w =>
          lines := lines.push s!"(define-fun {w.name}_t{t} () {smtSort w.ty} {emitExprWithRef refFn w.expr.opt})"
        | .lut _ _ => return fail "compositional checking: unexpected memory node"
        | .sub sub =>
            let childPfx := s!"{sub.instName}_"
            let childRef (nm : String) : String := s!"{childPfx}{nm}_t{t}"
            for iw in sub.inWires do
              lines := lines.push s!"(define-fun {childPfx}{iw.portName}_t{t} () {smtSort iw.ty} {emitExprWithRef refFn iw.expr.opt})"
            for op in sub.outPorts do
              lines := lines.push s!"(declare-const {childPfx}{op.name}_t{t} {smtSort op.ty})"
            match d.findModule sub.moduleName with
            | some cm =>
              let ifaceSyms := cm.inputs.map (·.name) ++ cm.outputs.map (·.name)
              let mut childAssumptions : List String := []
              for ca in cm.assumes do
                if !ca.cond.freeRefs.all (fun p => ifaceSyms.contains p.1) then
                  return fail s!"child {sub.instName} assumption {ca.name} is not an interface expression"
                let oName := s!"_obl_{childPfx}{ca.name}_t{t}"
                lines := lines.push s!"(define-fun {oName} () Bool {emitExprWithRef childRef ca.cond.opt})"
                childAssumptions := oName :: childAssumptions
                cycleObligations := cycleObligations.push oName
              let legal := s!"_contract_legal_{childPfx}t{t}"
              if t != 0 then
                childAssumptions := s!"_contract_legal_{childPfx}t{t - 1}" :: childAssumptions
              lines := lines.push s!"(define-fun {legal} () Bool {contractAnd childAssumptions})"
              for ca in cm.asserts do
                if ca.cond.freeRefs.all (fun p => ifaceSyms.contains p.1) then
                  let gName := s!"_guar_{childPfx}{ca.name}_t{t}"
                  let guarantee := emitExprWithRef childRef ca.cond.opt
                  lines := lines.push s!"(define-fun {gName} () Bool (=> {legal} {guarantee}))"
                  cycleContext := gName :: cycleContext
            | none => return fail s!"child module {sub.moduleName} not found"
      for a in topMod.assumes do
        let aName := s!"_assume_{a.name}_t{t}"
        lines := lines.push s!"(define-fun {aName} () Bool {emitExprWithRef refFn a.cond.opt})"
        cycleContext := aName :: cycleContext
      for a in topMod.asserts do
        let pName := s!"_assert_{a.name}_t{t}"
        lines := lines.push s!"(define-fun {pName} () Bool {emitExprWithRef refFn a.cond.opt})"
        cycleObligations := cycleObligations.push pName
      let contextName := s!"_contract_context_t{t}"
      lines := lines.push s!"(define-fun {contextName} () Bool {contractAnd cycleContext})"
      if induction && t + 1 < cycles then
        for p in cycleObligations do assumeProps := assumeProps.push p
      else
        for p in cycleObligations do targetBad := targetBad.push s!"(and {contextName} (not {p}))"
      if t + 1 < cycles then
        for r in topMod.regs do
          let mut curExpr := s!"{r.name}_t{t}"
          for rule in topMod.rules do
            let g := emitExprWithRef refFn rule.guard.opt
            for u in rule.updates do
              match u with
              | .setReg rName _ val =>
                if rName == r.name then
                  curExpr := s!"(ite {g} {emitExprWithRef refFn val.opt} {curExpr})"
              | .setVecElem rName n iw _ _ idx val =>
                if rName == r.name then
                  let ixMod := smtVecModIdx n iw (emitExprWithRef refFn idx.opt)
                  curExpr := s!"(ite {g} (store {curExpr} {ixMod} {emitExprWithRef refFn val.opt}) {curExpr})"
          lines := lines.push s!"(define-fun {r.name}_t{t + 1} () {smtSort r.ty} {curExpr})"
    lines := lines.push ""
    for ap in assumeProps do
      lines := lines.push s!"(assert {ap})"
    if targetBad.isEmpty then
      lines := lines.push "; ERROR: empty compositional obligation (fail-closed)"
      lines := lines.push "(assert true)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
    lines := lines.push "(check-sat)"
    guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- Check parent assertions and child assumptions from the parent's declared initial state.
    Each candidate violation uses the environment assumptions and child contracts through
    its own cycle. A child guarantee applies only if its assumptions have held through that cycle. -/
def emitCompositionalBMC (d : HDesign) (depth : Nat := 12) : String :=
  emitCompositionalQuery d depth false

/-- Check the induction step for parent assertions and child assumptions. Pair this with
    `emitCompositionalBMC d k` and independently justify each child's interface guarantees
    on histories that satisfy its assumptions. -/
def emitCompositionalKInduction (d : HDesign) (k : Nat := 2) : String :=
  emitCompositionalQuery d (k + 1) true

/-- **Combinational Equivalence Checking (CEC) for `HExpr`s**:
    Asserts `lhs ≠ rhs` over ALL possible input values. `unsat` = PROVED BIT-EXACT
    across all $2^N$ input combinations! -/
def emitExprEquivCEC {t : HType} (name : String) (inputs : List PortDecl)
    (lhs rhs : HExpr t) : String := Id.run do
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.7 SMT-LIB2 Combinational Equivalence Checker (CEC)",
    s!"; Check: {name}",
    "(set-logic QF_ABV)",
    ""
  ]
  for p in inputs do
    lines := lines.push s!"(declare-const {p.name} {smtSort p.ty})"
  lines := lines.push s!"(define-fun _lhs () {smtSort t} {emitExprWithRef id lhs})"
  lines := lines.push s!"(define-fun _rhs () {smtSort t} {emitExprWithRef id rhs})"
  lines := lines.push "(assert (not (= _lhs _rhs)))"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

/-- **Module-Level Combinational Equivalence Checking (CEC)**:
    Proves two combinational wire-DAG `HModule`s `m1` and `m2` (sharing the same input ports)
    produce bit-exact identical output `outName` across ALL $2^N$ input combinations!
    Ideal for proving wire-factored RTL DAGs (e.g. `bf16MulWire` / `cseModule`) match
    their pure reference `HExpr` specifications! -/
def emitModuleEquivCEC (name : String) (m1 m2 : HModule) (outName : String) : String := Id.run do
  let inNames := m1.inputs.map (·.name)
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.7 Module-Level Combinational Equivalence Checker (CEC)",
    s!"; Check: {name} | {m1.name}.{outName} == {m2.name}.{outName}",
    "(set-logic QF_ABV)",
    ""
  ]
  for p in m1.inputs do
    lines := lines.push s!"(declare-const {p.name} {smtSort p.ty})"
  let ref1 (nm : String) : String := if inNames.contains nm then nm else s!"m1_{nm}"
  let ref2 (nm : String) : String := if inNames.contains nm then nm else s!"m2_{nm}"
  for w in m1.wires do
    lines := lines.push s!"(define-fun m1_{w.name} () {smtSort w.ty} {emitExprWithRef ref1 w.expr})"
  for w in m2.wires do
    lines := lines.push s!"(define-fun m2_{w.name} () {smtSort w.ty} {emitExprWithRef ref2 w.expr})"
  let o1 := m1.outputs.find? (·.name == outName)
  let o2 := m2.outputs.find? (·.name == outName)
  match o1, o2 with
  | some a, some b =>
    lines := lines.push s!"(define-fun _out1 () {smtSort a.ty} {emitExprWithRef ref1 a.expr})"
    lines := lines.push s!"(define-fun _out2 () {smtSort b.ty} {emitExprWithRef ref2 b.expr})"
    lines := lines.push "(assert (not (= _out1 _out2)))"
  | _, _ =>
    lines := lines.push s!"; ERROR: output '{outName}' missing in module(s)"
    lines := lines.push "(assert true)"
  lines := lines.push "(check-sat)"
  guardScript (String.intercalate "\n" lines.toList ++ "\n")

end LambdaHDL.Backend.SMT2
