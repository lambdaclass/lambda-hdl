import LambdaHDL.Core.Type
import LambdaHDL.Core.Module

/-!
# Z3 Counterexample → IEEE 1364 `.vcd` Waveform Dumper (`LambdaHDL.Sim.SMTVCD`)

When a formal Z3 BMC check returns `sat` (finding a hardware bug!), `z3ModelToVCD`
parses Z3's `(get-value ...)` counterexample output and emits a standard `.vcd`
waveform file inspectable in GTKWave / Surfer — showing the exact failing input
sequence and cycle where `HAssert` fired!
-/

namespace LambdaHDL.Sim.SMTVCD

open LambdaHDL

private def parseZ3BitVal (tok : String) : Nat :=
  let s := tok.trimAscii.toString
  if s == "true" then 1
  else if s == "false" then 0
  else if s.startsWith "#b" then
    (s.drop 2).foldl (fun acc c => acc * 2 + (if c == '1' then 1 else 0)) 0
  else if s.startsWith "#x" then
    (s.drop 2).foldl (fun acc c =>
      let d :=
        if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
        else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
        else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
        else 0
      acc * 16 + d) 0
  else s.toNat?.getD 0

private def natToBinStr (w : Nat) (n : Nat) : String :=
  String.ofList <| (List.range w).reverse.map fun i =>
    if (n >>> i) &&& 1 == 1 then '1' else '0'

private def parseZ3GetValuePairs (z3Out : String) : List (String × Nat) := Id.run do
  -- Extract all `(sym val)` pairs from Z3's `(get-value ...)` output
  let mut res : List (String × Nat) := []
  for rawLine in z3Out.splitOn "\n" do
    let cleaned := rawLine.replace "(" " " |>.replace ")" " "
    let toks := (cleaned.splitOn " ").filter (fun s => !s.isEmpty)
    match toks with
    | [sym, val] =>
      if sym.contains '_' then
        res := res ++ [(sym, parseZ3BitVal val)]
    | _ => pure ()
  res

private def vcdId (idx : Nat) : String :=
  String.singleton (Char.ofNat (33 + (idx % 90)))

/-- Convert a Z3 `sat` `(get-value ...)` stdout string into an IEEE 1364 `.vcd`
    counterexample waveform for module `m` over `depth` cycles! -/
def z3ModelToVCD (m : HModule) (depth : Nat) (z3Out : String) : String := Id.run do
  let kv := parseZ3GetValuePairs z3Out
  let lookup (sym : String) : Nat := (kv.find? (·.1 == sym)).map (·.2) |>.getD 0

  let mut sigs : Array (String × Nat) := #[]
  for p in m.inputs do
    match p.ty with
    | .bit => sigs := sigs.push (p.name, 1)
    | .bv w => sigs := sigs.push (p.name, max w 1)
    | .vec _ _ => pure ()
  for r in m.regs do
    match r.ty with
    | .bit => sigs := sigs.push (r.name, 1)
    | .bv w => sigs := sigs.push (r.name, max w 1)
    | .vec _ _ => pure ()
  for a in m.asserts do
    sigs := sigs.push (s!"_assert_{a.name}", 1)

  let mut lines : Array String := #[
    "$date", "  LambdaHDL v0.7 Z3 Counterexample Waveform", "$end",
    "$version", "  LambdaHDL.Sim.SMTVCD", "$end",
    "$timescale 1ns $end",
    s!"$scope module {m.name}_cex $end",
    "$var wire 1 ! clock $end"
  ]
  for i in [0:sigs.size] do
    let (nm, w) := sigs[i]!
    lines := lines.push s!"$var wire {w} {vcdId (i + 1)} {nm} $end"
  lines := lines.push "$upscope $end"
  lines := lines.push "$enddefinitions $end"

  for t in [0:depth] do
    lines := lines.push s!"#{t * 10}"
    lines := lines.push "0!"
    for i in [0:sigs.size] do
      let (nm, w) := sigs[i]!
      let v := lookup s!"{nm}_t{t}"
      let idStr := vcdId (i + 1)
      if w == 1 then
        lines := lines.push s!"{v &&& 1}{idStr}"
      else
        lines := lines.push s!"b{natToBinStr w v} {idStr}"
    lines := lines.push s!"#{t * 10 + 5}"
    lines := lines.push "1!"

  String.intercalate "\n" lines.toList ++ "\n"

end LambdaHDL.Sim.SMTVCD
