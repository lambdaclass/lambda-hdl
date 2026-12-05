import LambdaHDL.Explore

open LambdaHDL LambdaHDL.HExpr LambdaHDL.Explore

namespace ConstantProducts

abbrev Word := HExpr (.bv 8)
def x : Word := bvRef 8 "x"
def sh (a : Word) (n : BitVec 3) : Word := bvShl a (.litBV n)

/-- Pack 7x, 19x and 31x in descending bytes. Each product wraps modulo 256. -/
def pack (a b c : Word) := bvCat a (bvCat b c)
def reference := pack (bvMul x (.litBV 7)) (bvMul x (.litBV 19)) (bvMul x (.litBV 31))

def shiftAdd := pack (bvSub (sh x 3) x) (bvAdd (sh x 4) (bvAdd (sh x 1) x)) (bvSub (sh x 5) x)

def shared :=
  let triple := bvAdd (sh x 1) x
  let seven := bvAdd (sh triple 1) x
  pack seven (bvAdd (sh x 4) triple) (bvAdd (sh seven 2) triple)

macro "check_products" : tactic => `(tactic|
  (intro env
   simp only [reference, shared, shiftAdd, pack, sh, x, bvRef, HExpr.eval]
   generalize env.lookup (.bv 8) "x" = value
   decide +revert))

def benchmark : Study (.bv 24) where
  inputs := [⟨"x", .bv 8, "sys"⟩]
  reference := reference
  alternatives := [⟨"shift-add", shiftAdd, by check_products⟩,
                   ⟨"shared", shared, by check_products⟩]

end ConstantProducts

def study := ConstantProducts.benchmark
