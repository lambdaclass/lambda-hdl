import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Builder

/-!
# Phantom Clock-Domain Type Safety (`LambdaHDL.Core.Domain`)

Provides zero-cost phantom clock-domain-indexed signals `DSig dom t` (closing the
final type-safety gap vs. Sparkle's `Signal dom α`!):
- All arithmetic, Boolean, and mux operations REQUIRE operands in the EXACT SAME `dom : ClockDomain`
- Mixing a signal from `clk_core` and `clk_dram` is a **Lean compile-time type error**
- Crossing clock domains requires an explicit, synthesizable **`cdcCross2FF`** 2-FF
  synchronizer primitive (or Gray-code async FIFO boundary)!
-/

namespace LambdaHDL.Domain

open LambdaHDL LambdaHDL.Builder

/-- Zero-cost phantom clock-domain wrapper around `HExpr t`. -/
structure DSig (dom : ClockDomain) (t : HType) where
  raw : HExpr t

namespace DSig

def litBit (dom : ClockDomain) (b : Bool) : DSig dom .bit := ⟨.litBit b⟩
def litBV (dom : ClockDomain) {w : Nat} (v : BitVec w) : DSig dom (.bv w) := ⟨.litBV v⟩

/-- Lift a typed `ModuleM` input into domain `dom`. -/
def input (dom : ClockDomain) (name : String) (ty : HType) : ModuleM (DSig dom ty) := do
  let e ← Builder.input name ty
  return ⟨e⟩

/-- Lift a typed `ModuleM` wire within domain `dom`. -/
def wire {dom : ClockDomain} {ty : HType} (name : String) (x : DSig dom ty) : ModuleM (DSig dom ty) := do
  let e ← Builder.wire name x.raw
  return ⟨e⟩

-- Domain-safe operators (compile-time error if domains differ!)
instance {dom : ClockDomain} {w : Nat} : Add (DSig dom (.bv w)) := ⟨fun a b => ⟨a.raw + b.raw⟩⟩
instance {dom : ClockDomain} {w : Nat} : Sub (DSig dom (.bv w)) := ⟨fun a b => ⟨a.raw - b.raw⟩⟩
instance {dom : ClockDomain} {w : Nat} : Mul (DSig dom (.bv w)) := ⟨fun a b => ⟨a.raw * b.raw⟩⟩
instance {dom : ClockDomain} {w : Nat} : AndOp (DSig dom (.bv w)) := ⟨fun a b => ⟨a.raw &&& b.raw⟩⟩
instance {dom : ClockDomain} {w : Nat} : OrOp (DSig dom (.bv w)) := ⟨fun a b => ⟨a.raw ||| b.raw⟩⟩
instance {dom : ClockDomain} {w : Nat} : XorOp (DSig dom (.bv w)) := ⟨fun a b => ⟨a.raw ^^^ b.raw⟩⟩
instance {dom : ClockDomain} : AndOp (DSig dom .bit) := ⟨fun a b => ⟨a.raw &&& b.raw⟩⟩
instance {dom : ClockDomain} : OrOp (DSig dom .bit) := ⟨fun a b => ⟨a.raw ||| b.raw⟩⟩
instance {dom : ClockDomain} : Complement (DSig dom .bit) := ⟨fun a => ⟨~~~a.raw⟩⟩

def mux {dom : ClockDomain} {t : HType} (c : DSig dom .bit) (a b : DSig dom t) : DSig dom t :=
  ⟨.mux c.raw a.raw b.raw⟩

def eq {dom : ClockDomain} {w : Nat} (a b : DSig dom (.bv w)) : DSig dom .bit :=
  ⟨HExpr.bvEq a.raw b.raw⟩

/-- Explicit, synthesizable 2-Flip-Flop Clock-Domain Crossing synchronizer:
    switches to `dstDom` and allocates two `ASYNC_REG` `cdcSyncReg` flops updated via `cdcSyncRule`! -/
def cdcCross2FF {srcDom : ClockDomain} (dstDom : ClockDomain) {w : Nat}
    (pfx : String) (x : DSig srcDom (.bv w)) : ModuleM (DSig dstDom (.bv w)) :=
  inDomain dstDom do
    let ff1 ← cdcSyncReg (ty := .bv w) s!"{pfx}_cdc_ff1" (BitVec.ofNat w 0)
    let ff2 ← cdcSyncReg (ty := .bv w) s!"{pfx}_cdc_ff2" (BitVec.ofNat w 0)
    cdcSyncRule s!"rule_{pfx}_cdc_sync" do
      ff1 <== x.raw
      ff2 <== ff1.val
    return ⟨ff2.val⟩

/-- Theorem: domain-safe addition preserves exact underlying `HExpr.eval`. -/
theorem add_eval {dom : ClockDomain} {w : Nat} (env : HEnv) (a b : DSig dom (.bv w)) :
    (a + b).raw.eval env = a.raw.eval env + b.raw.eval env := rfl

end DSig
end LambdaHDL.Domain
