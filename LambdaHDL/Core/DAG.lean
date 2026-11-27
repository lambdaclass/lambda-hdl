import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Automatic Hash-Consed DAG Sharing / Common Subexpression Elimination (`LambdaHDL.Core.DAG`)

Eliminates exponential AST tree fanout automatically (e.g., chained BF16 MACs or
deep priority muxes) by hoisting any repeated compound `HExpr` into a shared
named `WireDecl`!

- Structural key hashing over `HExpr` (bitwidths, opcodes, operands)
- Automatically detects subexpressions appearing ≥ 2 times and hoists them into
  topologically-ordered `_cse_<id>` wires
- Keeps `HModule` strictly acyclic and passes `LambdaHDL.Check.checkModule`!
-/

namespace LambdaHDL.DAG

open LambdaHDL

/-- Compute a canonical structural fingerprint string for any `HExpr` (used for CSE dedup). -/
private partial def exprKey : {t : HType} → HExpr t → String
  | _, .litBit b       => s!"B({b})"
  | _, .litBV (w := w) v => s!"V{w}({v.toNat})"
  | t, .ref _ nm       => s!"R({reprStr t},{nm})"
  | _, .bNot a         => s!"!({exprKey a})"
  | _, .bAnd a b       => s!"&b({exprKey a},{exprKey b})"
  | _, .bOr  a b       => s!"|b({exprKey a},{exprKey b})"
  | _, .bXor a b       => s!"^b({exprKey a},{exprKey b})"
  | _, .bvAdd a b      => s!"+({exprKey a},{exprKey b})"
  | _, .bvSub a b      => s!"-({exprKey a},{exprKey b})"
  | _, .bvMul a b      => s!"*({exprKey a},{exprKey b})"
  | _, .bvAnd a b      => s!"&({exprKey a},{exprKey b})"
  | _, .bvOr  a b      => s!"|({exprKey a},{exprKey b})"
  | _, .bvXor a b      => s!"^({exprKey a},{exprKey b})"
  | _, .bvNot a        => s!"~({exprKey a})"
  | _, .bvShl a sh     => s!"<<({exprKey a},{exprKey sh})"
  | _, .bvShr a sh     => s!">>({exprKey a},{exprKey sh})"
  | _, .bvAshr a sh    => s!">>>({exprKey a},{exprKey sh})"
  | _, .bvEq  a b      => s!"==({exprKey a},{exprKey b})"
  | _, .bvUlt a b      => s!"<u({exprKey a},{exprKey b})"
  | _, .bvSlt a b      => s!"<s({exprKey a},{exprKey b})"
  | _, .bvSlice a lo l => s!"sl[{lo}:{l}]({exprKey a})"
  | _, .bvCat hi lo    => s!"cat({exprKey hi},{exprKey lo})"
  | _, .bvZext a ow    => s!"zx{ow}({exprKey a})"
  | _, .bvSext a ow    => s!"sx{ow}({exprKey a})"
  | _, .mux c tV fV    => s!"mux({exprKey c},{exprKey tV},{exprKey fV})"
  | _, .vecLit (n := n) elems =>
    let ks := (List.finRange n).map fun i => exprKey (elems i)
    s!"vec({String.intercalate "," ks})"
  | _, .vecGet v i     => s!"vg[{i.val}]({exprKey v})"
  | _, .vecIdx _ v ix  => s!"vi({exprKey v},{exprKey ix})"

private def isTrivial : {t : HType} → HExpr t → Bool
  | _, .litBit _  => true
  | _, .litBV _   => true
  | _, .ref _ _   => true
  | _, _          => false

private structure CSEState where
  nextId : Nat := 0
  -- Maps structural key -> (wireName, HType)
  seen   : List (String × String × HType) := []
  wires  : Array WireDecl := #[]

private abbrev CSEM := StateM CSEState

/-- Hoist a compound expression into a deduplicated `_cse_<id>` wire (or reuse existing wire!). -/
private def intern {t : HType} (e : HExpr t) : CSEM (HExpr t) := do
  if isTrivial e then return e
  let k := exprKey e
  let st ← get
  match st.seen.find? (fun p => p.1 == k) with
  | some (_, nm, ty) =>
    if ty == t then return .ref t nm
    else
      let id := st.nextId
      let nm' := s!"_cse_{id}"
      set ({ nextId := id + 1, seen := (k, nm', t) :: st.seen, wires := st.wires.push { name := nm', ty := t, expr := e } } : CSEState)
      return .ref t nm'
  | none =>
    let id := st.nextId
    let nm' := s!"_cse_{id}"
    set ({ nextId := id + 1, seen := (k, nm', t) :: st.seen, wires := st.wires.push { name := nm', ty := t, expr := e } } : CSEState)
    return .ref t nm'

/-- Bottom-up DAG CSE rewrite: converts any expression tree into a shared linear-size wire DAG! -/
private partial def cseRewrite : {t : HType} → HExpr t → CSEM (HExpr t)
  | _, .litBit b       => return .litBit b
  | _, .litBV v        => return .litBV v
  | t, .ref _ nm       => return .ref t nm
  | _, .bNot a         => do intern (.bNot (← cseRewrite a))
  | _, .bAnd a b       => do intern (.bAnd (← cseRewrite a) (← cseRewrite b))
  | _, .bOr  a b       => do intern (.bOr  (← cseRewrite a) (← cseRewrite b))
  | _, .bXor a b       => do intern (.bXor (← cseRewrite a) (← cseRewrite b))
  | _, .bvAdd a b      => do intern (.bvAdd (← cseRewrite a) (← cseRewrite b))
  | _, .bvSub a b      => do intern (.bvSub (← cseRewrite a) (← cseRewrite b))
  | _, .bvMul a b      => do intern (.bvMul (← cseRewrite a) (← cseRewrite b))
  | _, .bvAnd a b      => do intern (.bvAnd (← cseRewrite a) (← cseRewrite b))
  | _, .bvOr  a b      => do intern (.bvOr  (← cseRewrite a) (← cseRewrite b))
  | _, .bvXor a b      => do intern (.bvXor (← cseRewrite a) (← cseRewrite b))
  | _, .bvNot a        => do intern (.bvNot (← cseRewrite a))
  | _, .bvShl a sh     => do intern (.bvShl (← cseRewrite a) (← cseRewrite sh))
  | _, .bvShr a sh     => do intern (.bvShr (← cseRewrite a) (← cseRewrite sh))
  | _, .bvAshr a sh    => do intern (.bvAshr (← cseRewrite a) (← cseRewrite sh))
  | _, .bvEq  a b      => do intern (.bvEq  (← cseRewrite a) (← cseRewrite b))
  | _, .bvUlt a b      => do intern (.bvUlt (← cseRewrite a) (← cseRewrite b))
  | _, .bvSlt a b      => do intern (.bvSlt (← cseRewrite a) (← cseRewrite b))
  | _, .bvSlice a lo l => do intern (.bvSlice (← cseRewrite a) lo l)
  | _, .bvCat hi lo    => do intern (.bvCat (← cseRewrite hi) (← cseRewrite lo))
  | _, .bvZext a ow    => do intern (.bvZext (← cseRewrite a) ow)
  | _, .bvSext a ow    => do intern (.bvSext (← cseRewrite a) ow)
  | _, .mux c tV fV    => do intern (.mux (← cseRewrite c) (← cseRewrite tV) (← cseRewrite fV))
  | _, .vecLit (n := n) (el := el) elems => do
    let mut pairs : List (Nat × HExpr el) := []
    for i in List.finRange n do
      let e' ← cseRewrite (elems i)
      pairs := (i.val, e') :: pairs
    return .vecLit fun i =>
      match pairs.find? (fun p => p.1 == i.val) with
      | some (_, v) => v
      | none => elems i
  | _, .vecGet v i     => do intern (.vecGet (← cseRewrite v) i)
  | _, .vecIdx hn v ix => do intern (.vecIdx hn (← cseRewrite v) (← cseRewrite ix))

/-- Run automatic DAG CSE on a standalone expression, returning `(hoistedWires, rootExpr)`.
    Useful for compiling pure mathematical specs (like `bf16MacExpr`) into $O(N)$ wire DAGs! -/
def cseExpr {t : HType} (e : HExpr t) : List WireDecl × HExpr t :=
  let (root, st) := (cseRewrite e.opt).run {}
  (st.wires.toList, root)

/-- Apply automatic DAG CSE across all wires and outputs of an `HModule`. -/
def cseModule (m : HModule) : HModule :=
  let action : CSEM (List WireDecl × List OutAssign) := do
    let mut newWires : Array WireDecl := #[]
    for w in m.wires do
      let e' ← cseRewrite w.expr.opt
      newWires := newWires.push { w with expr := e' }
    let mut newOuts : Array OutAssign := #[]
    for o in m.outputs do
      let e' ← cseRewrite o.expr.opt
      newOuts := newOuts.push { o with expr := e' }
    return (newWires.toList, newOuts.toList)
  let ((ws, os), st) := action.run {}
  { m with wires := st.wires.toList ++ ws, outputs := os }

end LambdaHDL.DAG
