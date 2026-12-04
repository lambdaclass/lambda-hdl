import LambdaHDL.Tactics.BitBlast
import LambdaHDL.Core.Expr

/-!
# Tests for the kernel-checked bit-blasting tactics

Every theorem here is listed in `LambdaHDL/Proofs/Audit.lean`, so `make audit` checks that none
of them depends on `Lean.ofReduceBool`.
-/

namespace LambdaHDL.Tests.BitBlast

open LambdaHDL.BitBlast

/-! ## `bv_bits` -/

/-- Reassembling a word from its nibbles. -/
theorem nibbles_roundtrip (x : BitVec 8) : x.extractLsb' 4 4 ++ x.extractLsb' 0 4 = x := by
  bv_bits

/-- Swapping the two bytes of a 16-bit word twice is the identity. -/
theorem swap_bytes_twice (x : BitVec 16) :
    (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).extractLsb' 0 8 ++
      (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).extractLsb' 8 8 = x := by
  bv_bits

/-- A constant shift is a slice padded with zeros. -/
theorem ushiftRight_eq_slice (x : BitVec 8) : x >>> 3 = 0#3 ++ x.extractLsb' 3 5 := by
  bv_bits

theorem shiftLeft_eq_slice (x : BitVec 8) : x <<< 2 = x.extractLsb' 0 6 ++ 0#2 := by
  bv_bits

/-- De Morgan on a 12-bit vector, and an XOR mask that cancels. -/
theorem demorgan (x y : BitVec 12) : ~~~(x &&& y) = ~~~x ||| ~~~y := by
  bv_bits

theorem xor_mask_cancel (x m : BitVec 32) : (x ^^^ m) ^^^ m = x := by
  bv_bits

/-- Byte-lane merge with a strobe mask, as in a byte-enabled RAM write. -/
theorem byte_merge (old new : BitVec 16) :
    (new &&& 0x00FF#16) ||| (old &&& 0xFF00#16) = old.extractLsb' 8 8 ++ new.extractLsb' 0 8 := by
  bv_bits

/-- `bv_bits` on the semantics of a LambdaHDL expression. -/
theorem hexpr_cat_slice (env : HEnv) :
    (HExpr.bvCat (HExpr.bvSlice (HExpr.bvRef 8 "a") 4 4)
      (HExpr.bvSlice (HExpr.bvRef 8 "a") 0 4)).eval env = env.bvs 8 "a" := by
  simp only [HExpr.eval, HEnv.lookup]
  bv_bits

/-! ## `bv_bits_all` -/

/-- Uses hypotheses: the high and low halves determine the word. -/
theorem halves_determine (x y : BitVec 8) (hhi : x.extractLsb' 4 4 = y.extractLsb' 4 4)
    (hlo : x.extractLsb' 0 4 = y.extractLsb' 0 4) : x = y := by
  bv_bits_all

/-- A disjunction of bit-vector equations. -/
theorem msb_cases (x : BitVec 2) (h : x.extractLsb' 1 1 = 0#1) : x = 0#2 ∨ x = 1#2 := by
  bv_bits_all

/-! ## `bv_cases` and `bvN_cases` -/

/-- 3-bit Gray code. -/
def gray3 (x : BitVec 3) : BitVec 3 := x ^^^ (x >>> 1)

theorem gray3_injective (x y : BitVec 3) (h : gray3 x = gray3 y) : x = y := by
  revert h
  bv_cases x <;> bv_cases y <;> decide

/-- Population count of a nibble. -/
def popcount4 (x : BitVec 4) : BitVec 3 :=
  (x.extractLsb' 0 1).setWidth 3 + (x.extractLsb' 1 1).setWidth 3 +
  (x.extractLsb' 2 1).setWidth 3 + (x.extractLsb' 3 1).setWidth 3

theorem popcount4_le (x : BitVec 4) : (popcount4 x).toNat ≤ 4 := by
  bv_cases x <;> decide

/-- Hypotheses that mention the split variable are rewritten in every case. -/
theorem cases_keeps_hyps (x : BitVec 2) (h : x ≠ 3#2) : x.toNat < 3 := by
  bv_cases x <;> simp_all

theorem bv2_cases_test (x : BitVec 2) : x * x ≠ 2#2 := by
  rcases bv2_cases x with rfl | rfl | rfl | rfl <;> decide

theorem bv4_cases_test (x : BitVec 4) : (x &&& 0x3#4).toNat < 4 := by
  rcases bv4_cases x with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> decide

/-- Width zero gives one goal; width one gives two. -/
theorem bv_cases_zero (x : BitVec 0) : x = 0#0 := by
  bv_cases x
  rfl

theorem bv_cases_one (x : BitVec 1) : x + x = 0#1 := by
  bv_cases x <;> decide

/-- Other goals are left untouched. -/
theorem bv_cases_other_goals (x : BitVec 1) (y : BitVec 2) : x = x ∧ y.toNat < 4 := by
  constructor
  · rfl
  · bv_cases y <;> decide

/-! ## Failures are reported, not hidden -/

/-- `bv_bits` fails on a false equation instead of closing it. -/
example (x : BitVec 4) : x = x := by
  fail_if_success have : x <<< 1 = x := by bv_bits
  rfl

/-- `bv_cases` refuses widths above `bvCasesMaxWidth` and non-literal widths. -/
example (x : BitVec 11) : x = x := by
  fail_if_success bv_cases x
  rfl

example (n : Nat) (x : BitVec n) : x = x := by
  fail_if_success bv_cases x
  rfl

end LambdaHDL.Tests.BitBlast
