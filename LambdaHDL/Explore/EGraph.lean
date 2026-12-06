import LambdaHDL.Explore
import LambdaSat.Saturate

/-! Boolean circuit exploration. LambdaSat discovers candidates. The generated
    study independently proves each candidate against the original HExpr. -/
namespace LambdaHDL.Explore.EGraph

open LambdaSat

private inductive Gate where
  | pin (i : Nat) | const (b : Bool) | inv | conj | disj | xorGate | mux
  deriving BEq, Hashable, Inhabited

private structure Node where
  gate : Gate
  args : List EClassId
  deriving BEq, Hashable, Inhabited

private instance : NodeOps Node where
  children n := n.args
  mapChildren f n := { n with args := n.args.map f }
  replaceChildren n ids := { n with args := ids }
  localCost _ := 1
  mapChildren_children _ _ := rfl
  mapChildren_id n := by simp
  replaceChildren_children _ _ _ := rfl
  replaceChildren_sameShape n ids h := by simp [List.map_const', h]

private abbrev Pat := Pattern Node

private def gatePat (g : Gate) (xs : List Pat) : Pat :=
  .node ⟨g, List.replicate xs.length 0⟩ xs

private def rules : List (RewriteRule Node) := Id.run do
  let a : Pat := .patVar 0
  let b : Pat := .patVar 1
  let c : Pat := .patVar 2
  let andP x y := gatePat .conj [x,y]
  let orP x y := gatePat .disj [x,y]
  let neg x := gatePat .inv [x]
  let muxP s x y := gatePat .mux [s,x,y]
  let sop := orP (andP a b) (andP (neg a) c)
  return [
    ⟨"commute-and", andP a b, andP b a, none⟩,
    ⟨"commute-or", orP a b, orP b a, none⟩,
    ⟨"factor-and", orP (andP a b) (andP a c), andP a (orP b c), none⟩,
    ⟨"factor-or", andP (orP a b) (orP a c), orP a (andP b c), none⟩,
    ⟨"recognize-mux", sop, muxP a b c, none⟩,
    ⟨"expand-mux", muxP a b c, sop, none⟩,
    ⟨"same-mux-arms", muxP a b b, b, none⟩,
    ⟨"xor-self", gatePat .xorGate [a,a], gatePat (.const false) [], none⟩,
    ⟨"absorb", orP a (andP a b), a, none⟩,
    ⟨"double-negation", neg (neg a), a, none⟩]

private inductive Term where
  | node (gate : Gate) (args : List Term)
  deriving Inhabited, BEq

private def readExpr (ports : List PortDecl) : HExpr .bit → Except String Term
  | .ref .bit name => do
    let some i := ports.findIdx? (·.name == name) | throw s!"undeclared input {name}"
    return .node (.pin i) []
  | .litBit b => return .node (.const b) []
  | .bNot a => do return .node .inv [← readExpr ports a]
  | .bAnd a b => do return .node .conj [← readExpr ports a, ← readExpr ports b]
  | .bOr a b => do return .node .disj [← readExpr ports a, ← readExpr ports b]
  | .bXor a b => do return .node .xorGate [← readExpr ports a, ← readExpr ports b]
  | .mux s a b => do return .node .mux [← readExpr ports s, ← readExpr ports a, ← readExpr ports b]
  | _ => throw "e-graph search supports Boolean input ports, literals, NOT, AND, OR, XOR and mux"

private partial def insertTerm : Term → StateM (EGraph Node) EClassId
  | .node gate args => do
    let ids ← args.mapM insertTerm
    modifyGet fun graph => graph.add ⟨⟨gate, ids⟩⟩

private def extract (graph : EGraph Node) : Nat → EClassId → Except String Term
  | 0, _ => throw "e-graph extraction exceeded the expression size bound"
  | fuel + 1, id => do
    let some ec := (graph.getClass id).1 | throw "missing e-class"
    let some n := ec.bestNode | throw "no extraction for e-class"
    return .node n.op.gate (← n.op.args.mapM (extract graph fuel))

/-- Generated source uses numeric port positions. The study owns all signal names. -/
def portName (ports : List PortDecl) (i : Nat) : String :=
  ((ports[i]?).map (·.name)).getD ""

private partial def render (asRTL : Bool) : Term → String
  | .node g args => Id.run do
    let xs := args.map (render asRTL)
    match g, xs with
    | .pin i, [] =>
      return if asRTL then s!"(HExpr.bitRef (EGraph.portName study.inputs {i}))" else s!"b{i}"
    | .const b, [] => return if asRTL then s!"(HExpr.litBit {b})" else s!"{b}"
    | .inv, [a] => return if asRTL then s!"(HExpr.bNot {a})" else s!"(!{a})"
    | .conj, [a,b] => return if asRTL then s!"(HExpr.bAnd {a} {b})" else s!"({a} && {b})"
    | .disj, [a,b] => return if asRTL then s!"(HExpr.bOr {a} {b})" else s!"({a} || {b})"
    | .xorGate, [a,b] => return if asRTL then s!"(HExpr.bXor {a} {b})" else s!"({a} != {b})"
    | .mux, [s,a,b] => return if asRTL then s!"(HExpr.mux {s} {a} {b})" else s!"(if {s} then {a} else {b})"
    | _, _ => return "invalidEGraphArity"

private def alternative (label : String) (ports : List Nat) (original candidate : Term) : String := Id.run do
  let binders := ports.map fun i => s!"b{i}"
  let forallPrefix := if ports.isEmpty then "" else s!"∀ {String.intercalate " " binders} : Bool, "
  let actual := ports.map fun i => s!"(env.lookup .bit (EGraph.portName study.inputs {i}))"
  let proposition := forallPrefix ++ render false candidate ++ " = " ++ render false original
  return s!"⟨\"{label}\", {render true candidate}, by\n      intro env\n      exact (by decide : {proposition}) {String.intercalate " " actual}⟩"

/-- Enumerate selector orders for reduced Shannon trees. Equal cofactors share
    one branch. A single signal and its complement need no mux. -/
private def shannon (original : HExpr .bit) (ports : List PortDecl) :
    List Nat → HEnv → Term
  | [], env => .node (.const (original.eval env)) []
  | i :: rest, env => Id.run do
    let name := portName ports i
    let pin : Term := .node (.pin i) []
    let hi := shannon original ports rest (env.setBit name true)
    let lo := shannon original ports rest (env.setBit name false)
    if hi == lo then return hi
    if hi == .node (.const true) [] && lo == .node (.const false) [] then return pin
    if hi == .node (.const false) [] && lo == .node (.const true) [] then return .node .inv [pin]
    return .node .mux [pin, hi, lo]

private partial def treeSize : Term → Nat
  | .node _ children => 1 + (children.map treeSize).sum

private def insertEverywhere (i : Nat) : List Nat → List (List Nat)
  | [] => [[i]]
  | j :: js => (i :: j :: js) :: (insertEverywhere i js).map (j :: ·)

private def orders : List Nat → List (List Nat)
  | [] => [[]]
  | i :: rest => (orders rest).flatMap (insertEverywhere i)

/-- Write a replayable proof driver and statistics. Positive extraction costs bound
    the size of the printed tree, including shared subterms when expanded. -/
def discover (study : Study .bit) (dir : System.FilePath) (comparePolicies := false) : IO Unit := do
  let original ← IO.ofExcept (readExpr study.inputs study.reference)
  let names := (study.reference.freeRefs.map Prod.fst).eraseDups
  let ports := names.map fun name => study.inputs.findIdx (·.name == name)
  if ports.length > 8 then throw <| IO.userError "e-graph proof supports up to eight referenced Boolean inputs"
  if comparePolicies && (ports.length > 6 || study.alternatives.length > 1) then
    throw <| IO.userError "comparison supports six referenced inputs and at most one supplied proposal"
  let (root, graph) := (insertTerm original).run .empty
  let result := saturate graph rules { maxIterations := 6, maxNodes := 500, maxClasses := 250 }
  let mut seen : List Term := [original]
  let mut entries := #[]
  let userNames := study.alternatives.map (·.name)
  for (baseName, muxCost) in [("egraph-unit", 1), ("egraph-expensive-mux", 8)] do
    if comparePolicies && !entries.isEmpty then break
    let costed := result.graph.computeCosts fun n => if n.op.gate == .mux then muxCost else 1
    let some ec := (costed.getClass root).1 | throw <| IO.userError "missing root e-class"
    if ec.bestCost > 192 then throw <| IO.userError "extracted tree exceeds cost budget (192)"
    let t ← IO.ofExcept (extract costed ec.bestCost root)
    if !seen.contains t then
      let labels := baseName :: (List.range (userNames.length + 1)).map fun i => s!"{baseName}-{i+1}"
      let some label := labels.find? (!userNames.contains ·) | throw <| IO.userError "no fresh alternative label"
      entries := entries.push (alternative label ports original t)
      seen := t :: seen
  let egraphCount := entries.size
  if comparePolicies then
    let mut best := original
    let mut bestSize := 0
    let permutations := orders ports
    for order in permutations do
      let term := shannon study.reference study.inputs order HEnv.empty
      let size := treeSize term
      if bestSize == 0 || size < bestSize then
        best := term
        bestSize := size
    let name := if userNames.contains "shannon" then "shannon-1" else "shannon"
    entries := entries.push (alternative name ports original best)
    IO.FS.writeFile (dir / "comparison.json") (Lean.Json.mkObj [
      ("maxCandidatesPerPolicy", Lean.toJson 1), ("supplied", Lean.toJson userNames),
      ("shannonCandidate", Lean.toJson name), ("shannonOrders", Lean.toJson permutations.length),
      ("shannonTreeSize", Lean.toJson bestSize), ("egraphNewCandidates", Lean.toJson egraphCount)]).pretty
  let terms := String.intercalate ",\n    " entries.toList
  let driver := "\nopen LambdaHDL LambdaHDL.Explore in\ndef egraphStudy : Study .bit :=\n" ++
    "  { study with alternatives := study.alternatives ++ [\n    " ++ terms ++ "] }\n"
  IO.FS.writeFile (dir / "alternatives.lean") driver
  IO.FS.writeFile (dir / "egraph.json") (Lean.Json.mkObj [
    ("iterations", Lean.toJson result.iterations), ("reason", Lean.toJson result.reason),
    ("nodes", Lean.toJson result.graph.numNodes), ("classes", Lean.toJson result.graph.numClasses),
    ("new_alternatives", Lean.toJson egraphCount)]).pretty

end LambdaHDL.Explore.EGraph
