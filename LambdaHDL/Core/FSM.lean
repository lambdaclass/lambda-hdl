import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder

/-!
# Typed Hardware FSM & Switch/MuxCase DSL (`LambdaHDL.Core.FSM`)

Provides clean, zero-boilerplate hardware state-machine and multiplexer builders:
- **`switchExpr sel cases default`**: Typed case/switch multiplexer over bitvectors.
- **`muxCase cases default`**: Priority-ordered `when / elseWhen / otherwise` mux chain.
- **`fsmDecl name nStates initState`**: Allocates the minimum-width state register AND
  automatically attaches a formal legal-state `HAssert` (`state < nStates`)!
- **`FSMHandle.is` / `.goto` / `.onState`**: Type-safe state guards and transitions.
-/

namespace LambdaHDL.FSM

open LambdaHDL HExpr LambdaHDL.Builder

/-- Minimum bitwidth needed to encode `n` distinct FSM states (`>= 1`). -/
def stateWidth (n : Nat) : Nat :=
  if n <= 1 then 1 else Nat.log2 (n - 1) + 1

/-- Priority-ordered `when / elseWhen / otherwise` multiplexer chain. -/
def muxCase {ty : HType} (cases : List (HExpr .bit × HExpr ty)) (default : HExpr ty) : HExpr ty :=
  cases.foldr (fun (cond, val) acc => .mux cond val acc) default

/-- Typed hardware `switch (sel)` multiplexer over bitvector case values. -/
def switchExpr {w : Nat} {ty : HType} (sel : HExpr (.bv w))
    (cases : List (BitVec w × HExpr ty)) (default : HExpr ty) : HExpr ty :=
  muxCase (cases.map fun (k, v) => (HExpr.bvEq sel (.litBV k), v)) default

theorem muxCase_nil {ty : HType} (d : HExpr ty) : muxCase [] d = d := rfl

theorem muxCase_cons_true {ty : HType} (env : HEnv) (c : HExpr .bit) (v : HExpr ty)
    (rest : List (HExpr .bit × HExpr ty)) (d : HExpr ty) (hc : c.eval env = true) :
    (muxCase ((c, v) :: rest) d).eval env = v.eval env := by
  simp [muxCase, HExpr.eval, hc]

theorem switchExpr_nil {w : Nat} {ty : HType} (sel : HExpr (.bv w)) (d : HExpr ty) :
    switchExpr sel [] d = d := rfl

/-- Handle to a declared typed hardware FSM with `nStates` states. -/
structure FSMHandle (nStates : Nat) where
  name  : String
  stReg : RegRef (.bv (stateWidth nStates))

namespace FSMHandle

def val {n : Nat} (f : FSMHandle n) : HExpr (.bv (stateWidth n)) :=
  f.stReg.val

def stateLit {n : Nat} (s : Nat) : HExpr (.bv (stateWidth n)) :=
  .litBV (BitVec.ofNat (stateWidth n) s)

/-- Condition true iff the FSM is currently in state `s`. -/
def is {n : Nat} (f : FSMHandle n) (s : Nat) : HExpr .bit :=
  HExpr.bvEq f.stReg.val (stateLit (n := n) s)

/-- Transition to state `s` inside a `RuleM` block. -/
def goto {n : Nat} (f : FSMHandle n) (s : Nat) : RuleM Unit :=
  assign f.stReg (stateLit (n := n) s)

/-- Declare a guarded atomic rule active in FSM state `s` (optionally with extra `guard`). -/
def onState {n : Nat} (f : FSMHandle n) (ruleName : String) (s : Nat)
    (guard : HExpr .bit := .litBit true) (body : RuleM Unit) : ModuleM Unit :=
  whenRule ruleName (f.is s &&& guard) body

end FSMHandle

/-- Declare a typed `nStates`-state FSM in `ModuleM`, automatically emitting a formal
    legal-state invariant `HAssert` (`state < nStates`) when `nStates < 2^(stateWidth nStates)`! -/
def fsmDecl (name : String) (nStates : Nat) (initState : Nat := 0) :
    ModuleM (FSMHandle nStates) := do
  let w := stateWidth nStates
  let r ← reg (ty := .bv w) name (BitVec.ofNat w initState)
  if nStates < 2 ^ w then
    assertProp s!"{name}_legal_state"
      (.bvUlt r.val (.litBV (BitVec.ofNat w nStates)))
      s!"FSM '{name}' entered illegal state >= {nStates}"
  return { name, stReg := r }

end LambdaHDL.FSM
