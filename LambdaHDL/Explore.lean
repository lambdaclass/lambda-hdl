import LambdaHDL.Core.Check
import LambdaHDL.Backend.Verilog
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Data.Json

namespace LambdaHDL.Explore

/-- A combinational implementation of the same function on every input environment. -/
structure Alternative {t : HType} (reference : HExpr t) where
  name : String
  expr : HExpr t
  correct : ∀ env, expr.eval env = reference.eval env

structure Study (t : HType) where
  inputs : List PortDecl
  reference : HExpr t
  alternatives : List (Alternative reference)
  proposalReport : Option Lean.Json := none

/-- Emit checked modules with identical boundaries. File names are independent of user labels. -/
def Study.emit {t : HType} (s : Study t) (dir : System.FilePath) (allowReferenceOnly := false) : IO Unit := do
  let entries := ("reference", s.reference) :: s.alternatives.map fun a => (a.name, a.expr)
  let names := entries.map Prod.fst
  if (!allowReferenceOnly && s.alternatives.isEmpty) || names.eraseDups != names || names.any String.isEmpty then
    throw <| IO.userError "give every alternative a unique nonempty name, reserving 'reference'"
  for ((_, expr), i) in entries.zipIdx do
    let m : HModule := { name := "ExploreTop", inputs := s.inputs, outputs := [⟨"out", t, expr, "sys"⟩] }
    if let .error msg := Check.checkDesign { top := m.name, modules := [m] } then
      throw <| IO.userError msg
    IO.FS.writeFile (dir / s!"{i}.sv") (Backend.Verilog.emitSingleModule m)
  if let some report := s.proposalReport then
    IO.FS.writeFile (dir / "proposals.json") report.compress
  IO.FS.writeFile (dir / "names.json") (Lean.toJson names).compress

open Lean Elab Command in
/-- Check the transitive axioms of the whole study (including erased proofs) before emission. -/
elab "#export_study " d:ident onlyRef:(" allow_reference_only")? : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let axioms ← liftCoreM <| collectAxioms decl
  let extra := axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless extra.isEmpty do
    throwErrorAt d "study depends on disallowed axioms {extra}"
  let allowRef := if onlyRef.isSome then mkIdent ``true else mkIdent ``false
  let mainId := mkIdent `main
  elabCommand (← `(def $mainId (args : List String) : IO Unit := do
    let [dir] := args | throw <| IO.userError "expected one output directory"
    Study.emit $d dir $allowRef))

end LambdaHDL.Explore
