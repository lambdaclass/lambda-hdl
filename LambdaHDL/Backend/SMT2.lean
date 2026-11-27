import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Formal SMT-LIB2 Bounded Model Checking & Unbounded $k$-Induction (`LambdaHDL.Backend.SMT2`)

Emits standard **SMT-LIB2 (`QF_ABV`)** formal verification obligations directly from
any `HModule` + its `HAssert` properties for live checking with **Z3 / Bitwuzla / CVC5**:

1. **`emitBMC m depth`**: Bounded Model Checking from reset across cycles `0..depth-1`.
   - `unsat` = PROVED: NO input trace of length `depth` from reset can violate any `HAssert`.
2. **`emitKInductionStep m k`**: **Unbounded $k$-Induction Step** from an ARBITRARY
   symbolic initial state!
   - Assumes every `HAssert` holds at cycles `0..k-1` and asserts `¬HAssert` at cycle `k`.
   - Together with `emitBMC m k = unsat` (Base Case), `emitKInductionStep m k = unsat`
     **MATHEMATICALLY PROVES ALL `HAssert`s HOLD FOR ALL TIME $t \in [0, \infty)$**
     over ALL possible infinite input streams!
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

private partial def emitExpr (t : Nat) : {ty : HType} → HExpr ty → String
  | _, .litBit b => if b then "true" else "false"
  | _, .litBV (w := w) v => smtLitBV w v.toNat
  | _, .ref _ nm => s!"{nm}_t{t}"
  | _, .bNot a => s!"(not {emitExpr t a})"
  | _, .bAnd a b => s!"(and {emitExpr t a} {emitExpr t b})"
  | _, .bOr  a b => s!"(or {emitExpr t a} {emitExpr t b})"
  | _, .bXor a b => s!"(xor {emitExpr t a} {emitExpr t b})"
  | _, .bvAdd a b => s!"(bvadd {emitExpr t a} {emitExpr t b})"
  | _, .bvSub a b => s!"(bvsub {emitExpr t a} {emitExpr t b})"
  | _, .bvMul a b => s!"(bvmul {emitExpr t a} {emitExpr t b})"
  | _, .bvAnd a b => s!"(bvand {emitExpr t a} {emitExpr t b})"
  | _, .bvOr  a b => s!"(bvor {emitExpr t a} {emitExpr t b})"
  | _, .bvXor a b => s!"(bvxor {emitExpr t a} {emitExpr t b})"
  | _, .bvNot a => s!"(bvnot {emitExpr t a})"
  | _, .bvShl (w := w) (sw := sw) a sh =>
    let shExt := if sw < w then s!"((_ zero_extend {w - sw}) {emitExpr t sh})"
                 else if sw > w then s!"((_ extract {w - 1} 0) {emitExpr t sh})"
                 else emitExpr t sh
    s!"(bvshl {emitExpr t a} {shExt})"
  | _, .bvShr (w := w) (sw := sw) a sh =>
    let shExt := if sw < w then s!"((_ zero_extend {w - sw}) {emitExpr t sh})"
                 else if sw > w then s!"((_ extract {w - 1} 0) {emitExpr t sh})"
                 else emitExpr t sh
    s!"(bvlshr {emitExpr t a} {shExt})"
  | _, .bvAshr (w := w) (sw := sw) a sh =>
    let shExt := if sw < w then s!"((_ zero_extend {w - sw}) {emitExpr t sh})"
                 else if sw > w then s!"((_ extract {w - 1} 0) {emitExpr t sh})"
                 else emitExpr t sh
    s!"(bvashr {emitExpr t a} {shExt})"
  | _, .bvEq  a b => s!"(= {emitExpr t a} {emitExpr t b})"
  | _, .bvUlt a b => s!"(bvult {emitExpr t a} {emitExpr t b})"
  | _, .bvSlt a b => s!"(bvslt {emitExpr t a} {emitExpr t b})"
  | _, .bvSlice (w := w) a lo len =>
    let len' := max len 1
    if lo + len' <= w then s!"((_ extract {lo + len' - 1} {lo}) {emitExpr t a})"
    else smtLitBV len' 0
  | _, .bvCat hi lo => s!"(concat {emitExpr t hi} {emitExpr t lo})"
  | _, .bvZext (w := w) a ow =>
    if ow >= w then s!"((_ zero_extend {ow - w}) {emitExpr t a})"
    else s!"((_ extract {ow - 1} 0) {emitExpr t a})"
  | _, .bvSext (w := w) a ow =>
    if ow >= w then s!"((_ sign_extend {ow - w}) {emitExpr t a})"
    else s!"((_ extract {ow - 1} 0) {emitExpr t a})"
  | _, .mux c tV fV => s!"(ite {emitExpr t c} {emitExpr t tV} {emitExpr t fV})"
  | _, .vecLit (n := n) (el := el) elems =>
    let base := s!"((as const {smtSort (.vec n el)}) {smtInitVal el el.zero})"
    (List.finRange n).foldl (fun acc i =>
      s!"(store {acc} {smtLitBV 8 i.val} {emitExpr t (elems i)})") base
  | _, .vecGet v i => s!"(select {emitExpr t v} {smtLitBV 8 i.val})"
  | _, .vecIdx (idxW := iw) _ v ix =>
    let ix8 := if iw < 8 then s!"((_ zero_extend {8 - iw}) {emitExpr t ix})"
               else if iw > 8 then s!"((_ extract 7 0) {emitExpr t ix})"
               else emitExpr t ix
    s!"(select {emitExpr t v} {ix8})"

private def emitTransitionStep (m : HModule) (t : Nat) (emitNext : Bool) : Array String × Array String := Id.run do
  let mut lines : Array String := #[s!"; --- Cycle {t} ---"]
  let mut props : Array String := #[]
  for p in m.inputs do
    lines := lines.push s!"(declare-const {p.name}_t{t} {smtSort p.ty})"
  for w in m.wires do
    lines := lines.push s!"(define-fun {w.name}_t{t} () {smtSort w.ty} {emitExpr t w.expr.opt})"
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
  (lines, props)

/-- Emit a `depth`-cycle SMT-LIB2 Bounded Model Checking (Base Case) script from reset. -/
def emitBMC (m : HModule) (depth : Nat := 16) : String := Id.run do
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.5 SMT-LIB2 BMC Emitter",
    s!"; Module: {m.name} | Bound: {depth} cycles | Asserts: {m.asserts.length}",
    "(set-logic QF_ABV)",
    ""
  ]
  for r in m.regs do
    lines := lines.push s!"(define-fun {r.name}_t0 () {smtSort r.ty} {smtInitVal r.ty r.init})"
  let mut badProps : Array String := #[]
  for t in [0:depth] do
    let (stepLines, props) := emitTransitionStep m t (t + 1 < depth)
    lines := lines ++ stepLines
    for p in props do badProps := badProps.push s!"(not {p})"
  lines := lines.push ""
  if badProps.isEmpty then
    lines := lines.push "(assert false)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " badProps.toList}))"
  lines := lines.push "(check-sat)"
  String.intercalate "\n" lines.toList ++ "\n"

/-- Emit an **Unbounded $k$-Induction Step** script (starts from ARBITRARY symbolic registers!).
    If `emitBMC m k` = `unsat` AND `emitKInductionStep m k` = `unsat`, then EVERY `HAssert`
    in `m` is **PROVED TO HOLD FOR ALL TIME $t \in [0, \infty)$**! -/
def emitKInductionStep (m : HModule) (k : Nat := 2) : String := Id.run do
  let mut lines : Array String := #[
    s!"; Auto-generated by LambdaHDL v0.5 Unbounded k-Induction Step (k={k})",
    s!"; Module: {m.name} | Arbitrary symbolic initial state -> proves safety for ALL t >= 0!",
    "(set-logic QF_ABV)",
    ""
  ]
  -- Arbitrary symbolic initial state at t=0!
  for r in m.regs do
    lines := lines.push s!"(declare-const {r.name}_t0 {smtSort r.ty})"
  let mut assumeProps : Array String := #[]
  let mut targetBad   : Array String := #[]
  for t in [0:(k + 1)] do
    let (stepLines, props) := emitTransitionStep m t (t < k)
    lines := lines ++ stepLines
    if t < k then
      for p in props do assumeProps := assumeProps.push p
    else
      for p in props do targetBad := targetBad.push s!"(not {p})"
  lines := lines.push ""
  for ap in assumeProps do
    lines := lines.push s!"(assert {ap})"
  if targetBad.isEmpty then
    lines := lines.push "(assert false)"
  else
    lines := lines.push s!"(assert (or {String.intercalate " " targetBad.toList}))"
  lines := lines.push "(check-sat)"
  String.intercalate "\n" lines.toList ++ "\n"

end LambdaHDL.Backend.SMT2
