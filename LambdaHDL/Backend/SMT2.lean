import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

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

private def smtSort : HType → String
  | .bit => "Bool"
  | .bv w => s!"(_ BitVec {max w 1})"
  | .vec _ el => s!"(Array (_ BitVec 8) {smtSort el})"

private def smtLitBV (w : Nat) (val : Nat) : String :=
  s!"(_ bv{val % (2 ^ max w 1)} {max w 1})"

private def smtInitVal : (t : HType) → t.denote → String
  | .bit, b => if b then "true" else "false"
  | .bv w, v => smtLitBV w v.toNat
  | .vec n el, f =>
    let base := s!"((as const {smtSort (.vec n el)}) {smtInitVal el el.zero})"
    (List.finRange n).foldl (fun acc i =>
      s!"(store {acc} {smtLitBV 8 i.val} {smtInitVal el (f i)})") base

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
    let shExt := if sw < w then s!"((_ zero_extend {w - sw}) {emitExprWithRef refFn sh})"
                 else if sw > w then s!"((_ extract {w - 1} 0) {emitExprWithRef refFn sh})"
                 else emitExprWithRef refFn sh
    s!"(bvshl {emitExprWithRef refFn a} {shExt})"
  | _, .bvShr (w := w) (sw := sw) a sh =>
    let shExt := if sw < w then s!"((_ zero_extend {w - sw}) {emitExprWithRef refFn sh})"
                 else if sw > w then s!"((_ extract {w - 1} 0) {emitExprWithRef refFn sh})"
                 else emitExprWithRef refFn sh
    s!"(bvlshr {emitExprWithRef refFn a} {shExt})"
  | _, .bvAshr (w := w) (sw := sw) a sh =>
    let shExt := if sw < w then s!"((_ zero_extend {w - sw}) {emitExprWithRef refFn sh})"
                 else if sw > w then s!"((_ extract {w - 1} 0) {emitExprWithRef refFn sh})"
                 else emitExprWithRef refFn sh
    s!"(bvashr {emitExprWithRef refFn a} {shExt})"
  | _, .bvEq  a b => s!"(= {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvUlt a b => s!"(bvult {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvSlt a b => s!"(bvslt {emitExprWithRef refFn a} {emitExprWithRef refFn b})"
  | _, .bvSlice (w := w) a lo len =>
    let len' := max len 1
    if lo + len' <= w then s!"((_ extract {lo + len' - 1} {lo}) {emitExprWithRef refFn a})"
    else smtLitBV len' 0
  | _, .bvCat hi lo => s!"(concat {emitExprWithRef refFn hi} {emitExprWithRef refFn lo})"
  | _, .bvZext (w := w) a ow =>
    if ow >= w then s!"((_ zero_extend {ow - w}) {emitExprWithRef refFn a})"
    else s!"((_ extract {ow - 1} 0) {emitExprWithRef refFn a})"
  | _, .bvSext (w := w) a ow =>
    if ow >= w then s!"((_ sign_extend {ow - w}) {emitExprWithRef refFn a})"
    else s!"((_ extract {ow - 1} 0) {emitExprWithRef refFn a})"
  | _, .mux c tV fV => s!"(ite {emitExprWithRef refFn c} {emitExprWithRef refFn tV} {emitExprWithRef refFn fV})"
  | _, .vecLit (n := n) (el := el) elems =>
    let base := s!"((as const {smtSort (.vec n el)}) {smtInitVal el el.zero})"
    (List.finRange n).foldl (fun acc i =>
      s!"(store {acc} {smtLitBV 8 i.val} {emitExprWithRef refFn (elems i)})") base
  | _, .vecGet v i => s!"(select {emitExprWithRef refFn v} {smtLitBV 8 i.val})"
  | _, .vecIdx (idxW := iw) _ v ix =>
    let ix8 := if iw < 8 then s!"((_ zero_extend {8 - iw}) {emitExprWithRef refFn ix})"
               else if iw > 8 then s!"((_ extract 7 0) {emitExprWithRef refFn ix})"
               else emitExprWithRef refFn ix
    s!"(select {emitExprWithRef refFn v} {ix8})"

private def emitExpr (t : Nat) {ty : HType} (e : HExpr ty) : String :=
  emitExprWithRef (fun nm => s!"{nm}_t{t}") e

private def emitTransitionStep (m : HModule) (t : Nat) (emitNext : Bool) :
    Array String × Array String × Array String := Id.run do
  let mut lines : Array String := #[s!"; --- Cycle {t} ---"]
  let mut assumes : Array String := #[]
  let mut props : Array String := #[]
  for p in m.inputs do
    lines := lines.push s!"(declare-const {p.name}_t{t} {smtSort p.ty})"
  for w in m.wires do
    lines := lines.push s!"(define-fun {w.name}_t{t} () {smtSort w.ty} {emitExpr t w.expr.opt})"
  for a in m.assumes do
    let aName := s!"_assume_{a.name}_t{t}"
    lines := lines.push s!"(define-fun {aName} () Bool {emitExpr t a.cond.opt})"
    assumes := assumes.push aName
  for a in m.asserts do
    let propName := s!"_assert_{a.name}_t{t}"
    lines := lines.push s!"(define-fun {propName} () Bool {emitExpr t a.cond.opt})"
    props := props.push propName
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
          | .setVecElem rName _ iw _ _ idx val =>
            if rName == r.name then
              let ix8 := if iw < 8 then s!"((_ zero_extend {8 - iw}) {emitExpr t idx.opt})"
                         else if iw > 8 then s!"((_ extract 7 0) {emitExpr t idx.opt})"
                         else emitExpr t idx.opt
              curExpr := s!"(ite {g} (store {curExpr} {ix8} {emitExpr t val.opt}) {curExpr})"
      lines := lines.push s!"(define-fun {r.name}_t{t + 1} () {smtSort r.ty} {curExpr})"
  (lines, assumes, props)

/-- Emit a `depth`-cycle SMT-LIB2 Bounded Model Checking (Base Case) script from reset,
    incorporating all environmental assumptions (`HAssume`) at every cycle. -/
def emitBMC (m : HModule) (depth : Nat := 16) : String := Id.run do
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.12 SMT-LIB2 BMC Emitter",
    s!"; Module: {m.name} | Bound: {depth} cycles | Assumes: {m.assumes.length} | Asserts: {m.asserts.length}",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(define-fun {r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
  let mut allAssumes : Array String := #[]
  let mut badProps : Array String := #[]
  for t in [0:depth] do
    let (stepLines, assumes, props) := emitTransitionStep m t (t + 1 < depth)
    lines := lines ++ stepLines
    allAssumes := allAssumes ++ assumes
    for p in props do badProps := badProps.push s!"(not {p})"
  lines := lines.push ""
  for as in allAssumes do
    lines := lines.push s!"(assert {as})"
  if badProps.isEmpty then
    lines := lines.push "(assert false)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " badProps.toList}))"
  lines := lines.push "(check-sat)"
  String.intercalate "\n" lines.toList ++ "\n"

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
  if syms.isEmpty then base
  else base ++ s!"(get-value ({String.intercalate " " syms.toList}))\n"

/-- Emit an **Unbounded $k$-Induction Step** script (starts from ARBITRARY symbolic registers!),
    incorporating all environmental assumptions (`HAssume`) at every cycle `0..k`.
    If `emitBMC m k` = `unsat` AND `emitKInductionStep m k` = `unsat`, then EVERY `HAssert`
    in `m` is **PROVED TO HOLD FOR ALL TIME $t \in [0, \infty)$**! -/
def emitKInductionStep (m : HModule) (k : Nat := 2) : String := Id.run do
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.12 Unbounded k-Induction Step (k={k})",
    s!"; Module: {m.name} | Arbitrary symbolic initial state -> proves safety for ALL t >= 0!",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(declare-const {r.name}_t0 {smtSort r.ty})"
  let mut envAssumes  : Array String := #[]
  let mut assumeProps : Array String := #[]
  let mut targetBad   : Array String := #[]
  for t in [0:(k + 1)] do
    let (stepLines, assumes, props) := emitTransitionStep m t (t < k)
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
    lines := lines.push "(assert false)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
  lines := lines.push "(check-sat)"
  String.intercalate "\n" lines.toList ++ "\n"

/-! ## Hierarchical & Compositional Assume-Guarantee SMT-LIB2 Verification (`HDesign`) -/

private def partitionWiresForSubs (m : HModule) : List WireDecl × List WireDecl :=
  let subOutNames : List String :=
    m.submods.flatMap fun sub => sub.outPorts.map fun op => s!"{sub.instName}_{op.name}"
  let (pre, post, _) := m.wires.foldl (fun (acc : List WireDecl × List WireDecl × List String) w =>
    let (pre, post, postNames) := acc
    let depSub := w.expr.freeRefs.any fun p => subOutNames.contains p.1 || postNames.contains p.1
    if depSub then (pre, post ++ [w], w.name :: postNames)
    else (pre ++ [w], post, postNames)) ([], [], [])
  (pre, post)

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
  let (preWires, postWires) := partitionWiresForSubs m
  for w in preWires do
    lines := lines.push s!"(define-fun {pfx}{w.name}_t{t} () {smtSort w.ty} {emitExprWithRef refFn w.expr.opt})"
  match fuel with
  | 0 => pure ()
  | fuel' + 1 =>
    for sub in m.submods do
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
      | none => pure ()
  for w in postWires do
    lines := lines.push s!"(define-fun {pfx}{w.name}_t{t} () {smtSort w.ty} {emitExprWithRef refFn w.expr.opt})"
  for a in m.assumes do
    let aName := s!"_assume_{pfx}{a.name}_t{t}"
    lines := lines.push s!"(define-fun {aName} () Bool {emitExprWithRef refFn a.cond.opt})"
    assumes := assumes.push aName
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
          | .setVecElem rName _ iw _ _ idx val =>
            if rName == r.name then
              let ix8 := if iw < 8 then s!"((_ zero_extend {8 - iw}) {emitExprWithRef refFn idx.opt})"
                         else if iw > 8 then s!"((_ extract 7 0) {emitExprWithRef refFn idx.opt})"
                         else emitExprWithRef refFn idx.opt
              curExpr := s!"(ite {g} (store {curExpr} {ix8} {emitExprWithRef refFn val.opt}) {curExpr})"
      lines := lines.push s!"(define-fun {pfx}{r.name}_t{t + 1} () {smtSort r.ty} {curExpr})"
  (lines, assumes, asserts)

/-- **Hierarchical Multi-Module SMT-LIB2 BMC (`emitDesignBMC`)**:
    Unrolls an entire hierarchical `HDesign` (parent + all `SubModInst`s recursively)
    from reset over `depth` cycles, assuming all `HAssume`s and checking all `HAssert`s
    across every module instance simultaneously! -/
def emitDesignBMC (d : HDesign) (depth : Nat := 12) : String := Id.run do
  match d.findModule d.top with
  | none => "; ERROR: top module not found\n(assert true)\n(check-sat)\n"
  | some topMod =>
    let fuel := d.modules.length + 1
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL v0.12 Hierarchical SMT-LIB2 BMC Emitter",
      s!"; Design: {d.top} ({d.modules.length} module(s)) | Bound: {depth} cycles",
      "(set-logic QF_ABV)",
      ""
    ]
    lines := lines ++ emitDesignRegInits fuel d.findModule "" topMod false
    let mut allAssumes : Array String := #[]
    let mut badProps : Array String := #[]
    for t in [0:depth] do
      let (sLines, assumes, asserts) := emitDesignStep fuel d.findModule "" topMod t (t + 1 < depth)
      lines := lines ++ sLines
      allAssumes := allAssumes ++ assumes
      for p in asserts do badProps := badProps.push s!"(not {p})"
    lines := lines.push ""
    for as in allAssumes do
      lines := lines.push s!"(assert {as})"
    if badProps.isEmpty then
      lines := lines.push "(assert false)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " badProps.toList}))"
    lines := lines.push "(check-sat)"
    String.intercalate "\n" lines.toList ++ "\n"

/-- **Hierarchical Multi-Module Unbounded $k$-Induction (`emitDesignKInductionStep`)**:
    Starts EVERY register across the entire module hierarchy from arbitrary symbolic state,
    proving ALL parent + child `HAssert`s hold for **ALL time $t \in [0, \infty)$**! -/
def emitDesignKInductionStep (d : HDesign) (k : Nat := 2) : String := Id.run do
  match d.findModule d.top with
  | none => "; ERROR: top module not found\n(assert true)\n(check-sat)\n"
  | some topMod =>
    let fuel := d.modules.length + 1
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL v0.12 Hierarchical Unbounded k-Induction (k={k})",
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
      lines := lines.push "(assert false)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
    lines := lines.push "(check-sat)"
    String.intercalate "\n" lines.toList ++ "\n"

/-- **Compositional Assume-Guarantee $k$-Induction (`emitCompositionalKInduction`)**:
    Abstracts every child `SubModInst` by its **interface contract** (without unrolling child internals!):
    - Child outputs become fresh symbolic variables constrained by child interface `HAssert`s (guarantees),
    - Child interface `HAssume`s become parent proof obligations (`HAssert`s) discharged by the parent! -/
def emitCompositionalKInduction (d : HDesign) (k : Nat := 2) : String := Id.run do
  match d.findModule d.top with
  | none => "; ERROR: top module not found\n(assert true)\n(check-sat)\n"
  | some topMod =>
    let mut lines : Array String := #[
      s!"; Auto-generated by LambdaHDL v0.12 Compositional Assume-Guarantee k-Induction (k={k})",
      s!"; Top: {d.top} | Children abstracted by interface HAssume/HAssert contracts!",
      "(set-logic QF_ABV)",
      ""
    ]
    for r in topMod.regs do
      lines := lines.push s!"(declare-const {r.name}_t0 {smtSort r.ty})"
    let (preWires, postWires) := partitionWiresForSubs topMod
    let mut envAssumes  : Array String := #[]
    let mut assumeProps : Array String := #[]
    let mut targetBad   : Array String := #[]
    for t in [0:(k + 1)] do
      let refFn (nm : String) : String := s!"{nm}_t{t}"
      lines := lines.push s!"; --- Cycle {t} ---"
      for p in topMod.inputs do
        lines := lines.push s!"(declare-const {p.name}_t{t} {smtSort p.ty})"
      for w in preWires do
        lines := lines.push s!"(define-fun {w.name}_t{t} () {smtSort w.ty} {emitExprWithRef refFn w.expr.opt})"
      let mut cycleObligations : Array String := #[]
      for sub in topMod.submods do
        let childPfx := s!"{sub.instName}_"
        let childRef (nm : String) : String := s!"{childPfx}{nm}_t{t}"
        for iw in sub.inWires do
          lines := lines.push s!"(define-fun {childPfx}{iw.portName}_t{t} () {smtSort iw.ty} {emitExprWithRef refFn iw.expr.opt})"
        for op in sub.outPorts do
          lines := lines.push s!"(declare-const {childPfx}{op.name}_t{t} {smtSort op.ty})"
        match d.findModule sub.moduleName with
        | some cm =>
          let ifaceSyms := cm.inputs.map (·.name) ++ cm.outputs.map (·.name)
          for ca in cm.asserts do
            if ca.cond.freeRefs.all (fun p => ifaceSyms.contains p.1) then
              let gName := s!"_guar_{childPfx}{ca.name}_t{t}"
              lines := lines.push s!"(define-fun {gName} () Bool {emitExprWithRef childRef ca.cond.opt})"
              envAssumes := envAssumes.push gName
          for ca in cm.assumes do
            if ca.cond.freeRefs.all (fun p => ifaceSyms.contains p.1) then
              let oName := s!"_obl_{childPfx}{ca.name}_t{t}"
              lines := lines.push s!"(define-fun {oName} () Bool {emitExprWithRef childRef ca.cond.opt})"
              cycleObligations := cycleObligations.push oName
        | none => pure ()
      for w in postWires do
        lines := lines.push s!"(define-fun {w.name}_t{t} () {smtSort w.ty} {emitExprWithRef refFn w.expr.opt})"
      for a in topMod.assumes do
        let aName := s!"_assume_{a.name}_t{t}"
        lines := lines.push s!"(define-fun {aName} () Bool {emitExprWithRef refFn a.cond.opt})"
        envAssumes := envAssumes.push aName
      for a in topMod.asserts do
        let pName := s!"_assert_{a.name}_t{t}"
        lines := lines.push s!"(define-fun {pName} () Bool {emitExprWithRef refFn a.cond.opt})"
        cycleObligations := cycleObligations.push pName
      if t < k then
        for p in cycleObligations do assumeProps := assumeProps.push p
      else
        for p in cycleObligations do targetBad := targetBad.push s!"(not {p})"
      if t < k then
        for r in topMod.regs do
          let mut curExpr := s!"{r.name}_t{t}"
          for rule in topMod.rules do
            let g := emitExprWithRef refFn rule.guard.opt
            for u in rule.updates do
              match u with
              | .setReg rName _ val =>
                if rName == r.name then
                  curExpr := s!"(ite {g} {emitExprWithRef refFn val.opt} {curExpr})"
              | .setVecElem rName _ iw _ _ idx val =>
                if rName == r.name then
                  let ix8 := if iw < 8 then s!"((_ zero_extend {8 - iw}) {emitExprWithRef refFn idx.opt})"
                             else if iw > 8 then s!"((_ extract 7 0) {emitExprWithRef refFn idx.opt})"
                             else emitExprWithRef refFn idx.opt
                  curExpr := s!"(ite {g} (store {curExpr} {ix8} {emitExprWithRef refFn val.opt}) {curExpr})"
          lines := lines.push s!"(define-fun {r.name}_t{t + 1} () {smtSort r.ty} {curExpr})"
    lines := lines.push ""
    for as in envAssumes do
      lines := lines.push s!"(assert {as})"
    for ap in assumeProps do
      lines := lines.push s!"(assert {ap})"
    if targetBad.isEmpty then
      lines := lines.push "(assert false)"
    else
      lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
    lines := lines.push "(check-sat)"
    String.intercalate "\n" lines.toList ++ "\n"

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
  String.intercalate "\n" lines.toList ++ "\n"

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
  String.intercalate "\n" lines.toList ++ "\n"

end LambdaHDL.Backend.SMT2
