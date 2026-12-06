import LambdaHDL.Explore

namespace LambdaHDL.Explore.Routing
open HExpr

/-- One output pin, four sources, and two selector bits. Repeated sources are legal. -/
abbrev Table := BitVec 2 → BitVec 2

private theorem cases4 (i : BitVec 2) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +revert

private def addresses : List (BitVec 2) := (List.finRange 4).map BitVec.ofFin

private def address (swap : Bool) (s : BitVec 2) : BitVec 2 :=
  if swap then (s.extractLsb' 0 1) ++ (s.extractLsb' 1 1) else s

def reference (sel : HExpr (.bv 2)) (pin : BitVec 2 → HExpr (.bv 1)) (spec : Table) :=
  priorityMux [(bvEq sel (.litBV 0), pin (spec 0)), (bvEq sel (.litBV 1), pin (spec 1)),
    (bvEq sel (.litBV 2), pin (spec 2))] (pin (spec 3))

/-- The independently constructed priority chain implements the requested routing table. -/
theorem eval_reference (sel : HExpr (.bv 2)) (pin : BitVec 2 → HExpr (.bv 1))
    (spec : Table) (env : HEnv) :
    (reference sel pin spec).eval env = (pin (spec (sel.eval env))).eval env := by
  rcases cases4 (sel.eval env) with e | e | e | e <;>
    simp [reference, priorityMux, List.foldr, eval, e]

private def circuit (sel : HExpr (.bv 2)) (pin : BitVec 2 → HExpr (.bv 1))
    (swap decoder : Bool) (leaf : Table) :=
  let a := if swap then bvCat (bvSlice sel 0 1) (bvSlice sel 1 1) else sel
  let entry := fun i => pin (leaf i)
  if decoder then
    let gate := fun i => mux (bvEq a (.litBV i)) (entry i) (.litBV 0#1)
    bvOr (bvOr (gate 0) (gate 1)) (bvOr (gate 2) (gate 3))
  else indexedMux a entry

private theorem correct (sel : HExpr (.bv 2)) (pin : BitVec 2 → HExpr (.bv 1))
    (spec leaf : Table) (swap decoder : Bool)
    (h : ∀ i, leaf (address swap i) = spec i) (env : HEnv) :
    (circuit sel pin swap decoder leaf).eval env = (reference sel pin spec).eval env := by
  have route := congrArg (fun i => (pin i).eval env) (h (sel.eval env))
  rcases cases4 (sel.eval env) with e | e | e | e <;> cases swap <;> cases decoder <;>
    simp [circuit, reference, priorityMux, List.foldr, eval_indexedMux, eval, address, e] at route ⊢ <;>
    exact route

/-- Two bits per leaf enumerate all 4^4 physical source assignments, including fanout. -/
private def leaves (code : Nat) : Table := fun i => BitVec.ofNat 2 (code / 4 ^ i.toNat)

private def assignment (table : Table) := addresses.map fun i => (table i).toNat

/-- Reject illegal routing before synthesis and retain its first mismatching selector.
Every emitted tree and decoder carries a proof for arbitrary source values. -/
def study (inputs : List PortDecl) (sel : HExpr (.bv 2))
    (pin : BitVec 2 → HExpr (.bv 1)) (spec : Table) : Study (.bv 1) := Id.run do
  let mut alternatives := []
  let mut rejected : Array Lean.Json := #[]
  let mut accepted : Array Lean.Json := #[]
  for swap in [false, true] do
    for code in List.range 256 do
      let leaf := leaves code
      if h : ∀ i, leaf (address swap i) = spec i then
        accepted := accepted.push <| Lean.Json.mkObj [
          ("swap", Lean.toJson swap), ("leaves", Lean.toJson (assignment leaf))]
        for decoder in [false, true] do
          let name := (if decoder then "One-hot decoder" else "Balanced mux") ++
            (if swap then " · swapped" else " · natural")
          alternatives := alternatives ++ [⟨name, circuit sel pin swap decoder leaf,
            correct sel pin spec leaf swap decoder h⟩]
      else
        if let some i := addresses.find? (fun i => leaf (address swap i) != spec i) then
          rejected := rejected.push <| Lean.Json.mkObj [
            ("swap", Lean.toJson swap), ("leaves", Lean.toJson (assignment leaf)),
            ("selector", Lean.toJson i.toNat), ("expected", Lean.toJson (spec i).toNat),
            ("actual", Lean.toJson (leaf (address swap i)).toNat)]
  return {
    inputs
    reference := reference sel pin spec
    alternatives
    proposalReport := some <| Lean.Json.mkObj [("kind", "routing4"),
      ("contract", Lean.toJson (assignment spec)), ("acceptedWirings", .arr accepted),
      ("rejectedWirings", .arr rejected)] }

end LambdaHDL.Explore.Routing
