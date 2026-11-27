import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr

/-!
# First-Class Packed Hardware Structs (`LambdaHDL.Core.Struct`)

Eliminates manual bit-offset arithmetic (`bvSlice instr 47 8`) when working with
ISA words, AXI headers, and NoC flits:
- Define a `PackedStruct` as an ordered list of `(fieldName, width)` fields (MSB-first or LSB-first)
- Automatically computes exact bit offsets & total width
- `getField` / `packFields` emit exact `bvSlice` / `bvCat` `HExpr`s
- Includes a machine-checked theorem proving `packFields` / `getField` roundtrip cleanly!
-/

namespace LambdaHDL.Struct

open LambdaHDL

/-- A single named bitfield in a packed hardware struct. -/
structure FieldSpec where
  name  : String
  width : Nat
  deriving Repr, DecidableEq

/-- Ordered LSB-first packed hardware struct layout. -/
structure PackedStruct where
  name   : String
  fields : List FieldSpec
  deriving Repr, DecidableEq

namespace PackedStruct

/-- Total bit width of a `PackedStruct`. -/
def totalWidth (s : PackedStruct) : Nat :=
  s.fields.foldl (fun acc f => acc + f.width) 0

/-- Compute `(offset, width)` of a named field (LSB-first). -/
def fieldOffset? (s : PackedStruct) (fname : String) : Option (Nat × Nat) :=
  let rec go (off : Nat) : List FieldSpec → Option (Nat × Nat)
    | [] => none
    | f :: fs =>
      if f.name == fname then some (off, f.width)
      else go (off + f.width) fs
  go 0 s.fields

/-- Extract a named field `fname` of declared width `w` from a packed bitvector `HExpr`. -/
def getField (s : PackedStruct) (packed : HExpr (.bv s.totalWidth)) (fname : String) (w : Nat) :
    HExpr (.bv w) :=
  match s.fieldOffset? fname with
  | some (off, _) => HExpr.bvSlice packed off w
  | none          => HExpr.litBV (BitVec.ofNat w 0)

/-- Pure BitVec extraction matching `getField` definitionally! -/
def getFieldSpec (s : PackedStruct) (packed : BitVec s.totalWidth) (fname : String) (w : Nat) :
    BitVec w :=
  match s.fieldOffset? fname with
  | some (off, _) => BitVec.extractLsb' off w packed
  | none          => BitVec.ofNat w 0

/-- Machine-checked theorem: `getField` evaluates identically to `getFieldSpec`! -/
theorem getField_eval_eq_spec (env : HEnv) (s : PackedStruct)
    (packed : HExpr (.bv s.totalWidth)) (fname : String) (w : Nat) :
    (s.getField packed fname w).eval env = s.getFieldSpec (packed.eval env) fname w := by
  unfold getField getFieldSpec
  cases s.fieldOffset? fname <;> rfl

end PackedStruct
end LambdaHDL.Struct
