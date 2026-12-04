import LambdaHDL.Explore

open LambdaHDL LambdaHDL.HExpr LambdaHDL.Explore

private def sel := bvRef 2 "sel"
private def pin (i : Nat) := bvSlice (bvRef 4 "pins") i 1

private def chain := priorityMux
  [(bvEq sel (.litBV 0#2), pin 0), (bvEq sel (.litBV 1#2), pin 1),
   (bvEq sel (.litBV 2#2), pin 2)] (pin 3)

private theorem cases4 (i : BitVec 2) : i = 0#2 ∨ i = 1#2 ∨ i = 2#2 ∨ i = 3#2 := by decide +revert

private def tree := mux4 sel (pin 0) (pin 1) (pin 2) (pin 3)
private def swapped := mux4 (bvCat (bvSlice sel 0 1) (bvSlice sel 1 1)) (pin 0) (pin 2) (pin 1) (pin 3)

def study : Study (.bv 1) where
  inputs := [⟨"sel", .bv 2, "sys"⟩, ⟨"pins", .bv 4, "sys"⟩]
  reference := chain
  alternatives := [
    ⟨"balanced", tree, by
      intro env
      simp only [tree, mux4, eval_indexedMux, chain, priorityMux, List.foldr, eval]
      rcases cases4 (sel.eval env) with h | h | h | h <;> simp only [h] <;> rfl⟩,
    ⟨"swapped", swapped, by
      intro env
      simp only [swapped, mux4, eval_indexedMux, chain, priorityMux, List.foldr, eval]
      rcases cases4 (sel.eval env) with h | h | h | h <;> simp only [h] <;> rfl⟩]
