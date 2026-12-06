import LambdaHDL.Explore.Routing

open LambdaHDL LambdaHDL.HExpr LambdaHDL.Explore

/-- Each of the four selector values must connect the correspondingly numbered pin. -/
def study := Routing.study [⟨"sel", .bv 2, "sys"⟩, ⟨"pins", .bv 4, "sys"⟩]
  (bvRef 2 "sel") (fun i => bvSlice (bvRef 4 "pins") i.toNat 1) id
