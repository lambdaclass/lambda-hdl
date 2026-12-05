import LambdaHDL.Explore

open LambdaHDL LambdaHDL.HExpr LambdaHDL.Explore

/-- A selector expressed as two gated data paths and an OR. -/
def study : Study .bit where
  inputs := ["sel", "a", "b"].map fun name => ⟨name, .bit, "sys"⟩
  reference := bOr (bAnd (bitRef "sel") (bitRef "a"))
                   (bAnd (bNot (bitRef "sel")) (bitRef "b"))
  alternatives := []
