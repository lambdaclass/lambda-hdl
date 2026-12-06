import LambdaHDL.Explore

open LambdaHDL LambdaHDL.HExpr LambdaHDL.Explore

private def valid := bitRef "valid"
private def full := bitRef "full"
private def pop := bitRef "pop"
private def flush := bitRef "flush"

/-- A one-entry queue accepts on an empty slot or a simultaneous pop, outside flush. -/
private def accept := bOr (bAnd (bAnd valid (bNot full)) (bNot flush))
                          (bAnd (bAnd valid pop) (bNot flush))

/-- Fixed agent-authored proposal, recorded before routing. -/
private def factored := bAnd (bAnd valid (bNot flush)) (bOr (bNot full) pop)

def study : Study .bit where
  inputs := ["valid", "full", "pop", "flush"].map fun n => ⟨n, .bit, "sys"⟩
  reference := accept
  alternatives := [⟨"agent-factored", factored, by
    intro env
    exact (by decide : ∀ v f p k : Bool,
      (v && !k && (!f || p)) = ((v && !f && !k) || (v && p && !k))) _ _ _ _⟩]
