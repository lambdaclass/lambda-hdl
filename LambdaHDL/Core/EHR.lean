import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder

/-!
# Bluespec / MIT Koika Ephemeral History Registers (`LambdaHDL.Core.EHR`)

Implements **Ephemeral History Registers** (`EHR2` / `EHR3`), invented at MIT CSAIL
(Bluespec / Koika), enabling multiple atomic rules to read and write the **same
architectural register** in a **single clock cycle** while preserving
**One-Rule-At-A-Time (ORAAT) serializability**!

## How It Works
- Port 0 reads the current flip-flop value (`r0 = reg`).
- Port 0 optionally writes `(w0En, w0Val)`.
- Port 1 sees Port 0's write combinationally in the same cycle: `r1 = mux w0En w0Val r0`.
- Port 1 optionally writes `(w1En, w1Val)` (which may depend on `r1`!).
- Port 2 (in `EHR3`) sees `r2 = mux w1En w1Val r1`, and optionally writes `(w2En, w2Val)`.
- At the clock edge, the single flip-flop commits `reg <= nextVal`.

## Formal Verification
- `ehr2_oraat_sound`: Proves `ehr2NextExpr` evaluates identically to sequential
  two-rule composition `rule1 (rule0 cur)` for every hardware environment `env`.
- `ehr3_oraat_sound`: Proves `ehr3NextExpr` evaluates identically to sequential
  three-rule composition `rule2 (rule1 (rule0 cur))` for every `env`.
- Zero `sorry`, zero custom axioms!
-/

namespace LambdaHDL.EHR

open LambdaHDL LambdaHDL.Builder

/-- Pure single-rule conditional register update: `if en then val else cur`. -/
def atomicStep {α : Type} (en : Bool) (val cur : α) : α :=
  if en then val else cur

/-- Combinational forwarding expression for `EHR2` port-1 read (`r1`). -/
def ehr2R1Expr {ty : HType} (r0 : HExpr ty) (w0En : HExpr .bit) (w0Val : HExpr ty) : HExpr ty :=
  .mux w0En w0Val r0

/-- Combinational next-state expression for `EHR2` (`reg <= next`). -/
def ehr2NextExpr {ty : HType} (r0 : HExpr ty)
    (w0En : HExpr .bit) (w0Val : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty) : HExpr ty :=
  .mux w1En w1Val (ehr2R1Expr r0 w0En w0Val)

/-- Combinational forwarding expression for `EHR3` port-2 read (`r2`). -/
def ehr3R2Expr {ty : HType} (r0 : HExpr ty)
    (w0En : HExpr .bit) (w0Val : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty) : HExpr ty :=
  .mux w1En w1Val (ehr2R1Expr r0 w0En w0Val)

/-- Combinational next-state expression for `EHR3` (`reg <= next`). -/
def ehr3NextExpr {ty : HType} (r0 : HExpr ty)
    (w0En : HExpr .bit) (w0Val : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty)
    (w2En : HExpr .bit) (w2Val : HExpr ty) : HExpr ty :=
  .mux w2En w2Val (ehr3R2Expr r0 w0En w0Val w1En w1Val)

/-- **EHR2 Port-1 Forwarding Theorem**:
    Port 1's combinational read `r1` equals the exact architectural state after
    Port 0 executes atomically. -/
theorem ehr2_r1_oraat {ty : HType} (env : HEnv) (r0 : HExpr ty)
    (w0En : HExpr .bit) (w0Val : HExpr ty) :
    (ehr2R1Expr r0 w0En w0Val).eval env =
      atomicStep (w0En.eval env) (w0Val.eval env) (r0.eval env) := rfl

/-- **EHR2 ORAAT Serializability Theorem**:
    Simultaneous 1-cycle hardware execution of Port 0 and Port 1 on an `EHR2`
    produces the EXACT same next register state as executing Rule 0 completely
    followed sequentially by Rule 1 (`atomicStep₁ ∘ atomicStep₀`). -/
theorem ehr2_oraat_sound {ty : HType} (env : HEnv) (r0 : HExpr ty)
    (w0En : HExpr .bit) (w0Val : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty) :
    (ehr2NextExpr r0 w0En w0Val w1En w1Val).eval env =
      atomicStep (w1En.eval env) (w1Val.eval env)
        (atomicStep (w0En.eval env) (w0Val.eval env) (r0.eval env)) := rfl

/-- **EHR3 ORAAT Serializability Theorem**:
    Simultaneous 1-cycle hardware execution of Ports 0, 1, and 2 on an `EHR3`
    equals sequential execution `atomicStep₂ ∘ atomicStep₁ ∘ atomicStep₀`. -/
theorem ehr3_oraat_sound {ty : HType} (env : HEnv) (r0 : HExpr ty)
    (w0En : HExpr .bit) (w0Val : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty)
    (w2En : HExpr .bit) (w2Val : HExpr ty) :
    (ehr3NextExpr r0 w0En w0Val w1En w1Val w2En w2Val).eval env =
      atomicStep (w2En.eval env) (w2Val.eval env)
        (atomicStep (w1En.eval env) (w1Val.eval env)
          (atomicStep (w0En.eval env) (w0Val.eval env) (r0.eval env))) := rfl

/-- Handle to a 2-port Ephemeral History Register allocated in `ModuleM`. -/
structure EHR2 (ty : HType) where
  name   : String
  regRef : RegRef ty
  r0     : HExpr ty

/-- Allocate a 2-port EHR register in `ModuleM`.
    Usage:
    ```lean
    let cnt ← newEHR2 "cnt" 0#4
    let r1  ← cnt.write0 deqEn (cnt.r0 - .litBV 1#4)
    let _   ← cnt.write1AndCommit r1 enqEn (r1 + .litBV 1#4)
    ``` -/
def newEHR2 {ty : HType} (name : String) (init : ty.denote := ty.zero) : ModuleM (EHR2 ty) := do
  let r ← reg name init
  return { name, regRef := r, r0 := r.val }

/-- Apply Port 0 write to an `EHR2` and return the forwarded Port 1 read wire `r1`. -/
def EHR2.write0 {ty : HType} (e : EHR2 ty) (w0En : HExpr .bit) (w0Val : HExpr ty) :
    ModuleM (HExpr ty) :=
  wire (e.name ++ "_ehr_r1") (ehr2R1Expr e.r0 w0En w0Val)

/-- Apply Port 1 write (given `r1`) and commit the final next value into the underlying flip-flop. -/
def EHR2.write1AndCommit {ty : HType} (e : EHR2 ty) (r1 : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty) : ModuleM (HExpr ty) := do
  let nxt ← wire (e.name ++ "_ehr_next") (.mux w1En w1Val r1)
  alwaysRule (e.name ++ "_ehr_commit") do
    assign e.regRef nxt
  return nxt

/-- Handle to a 3-port Ephemeral History Register allocated in `ModuleM`. -/
structure EHR3 (ty : HType) where
  name   : String
  regRef : RegRef ty
  r0     : HExpr ty

/-- Allocate a 3-port EHR register in `ModuleM`. -/
def newEHR3 {ty : HType} (name : String) (init : ty.denote := ty.zero) : ModuleM (EHR3 ty) := do
  let r ← reg name init
  return { name, regRef := r, r0 := r.val }

/-- Apply Port 0 write to an `EHR3` and return forwarded Port 1 read wire `r1`. -/
def EHR3.write0 {ty : HType} (e : EHR3 ty) (w0En : HExpr .bit) (w0Val : HExpr ty) :
    ModuleM (HExpr ty) :=
  wire (e.name ++ "_ehr_r1") (ehr2R1Expr e.r0 w0En w0Val)

/-- Apply Port 1 write to an `EHR3` and return forwarded Port 2 read wire `r2`. -/
def EHR3.write1 {ty : HType} (e : EHR3 ty) (r1 : HExpr ty)
    (w1En : HExpr .bit) (w1Val : HExpr ty) : ModuleM (HExpr ty) :=
  wire (e.name ++ "_ehr_r2") (.mux w1En w1Val r1)

/-- Apply Port 2 write (given `r2`) and commit the final next value into the underlying flip-flop. -/
def EHR3.write2AndCommit {ty : HType} (e : EHR3 ty) (r2 : HExpr ty)
    (w2En : HExpr .bit) (w2Val : HExpr ty) : ModuleM (HExpr ty) := do
  let nxt ← wire (e.name ++ "_ehr_next") (.mux w2En w2Val r2)
  alwaysRule (e.name ++ "_ehr_commit") do
    assign e.regRef nxt
  return nxt

end LambdaHDL.EHR
