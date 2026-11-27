import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Pure Lean VCD Waveform Dumper (`LambdaHDL.Sim.VCD`)

Generates standard IEEE 1364 **VCD (Value Change Dump)** waveform files directly
from `LambdaHDL.traceDesign` — zero external tools required!
Open any `.vcd` output in GTKWave, Surfer, or VSCode Wavetrace to inspect
inputs, outputs, and internal registers cycle by cycle.
-/

namespace LambdaHDL.Sim.VCD

open LambdaHDL

private def natToBinStr (w : Nat) (n : Nat) : String :=
  let w' := max w 1
  let chars := (List.range w').reverse.map fun bit =>
    if ((n >>> bit) &&& 1) == 1 then '1' else '0'
  String.ofList chars

private def vcdId (idx : Nat) : String :=
  -- Printable ASCII characters '!' (33) .. '~' (126), base-94 encoding
  let base := 94
  let rec go (fuel n : Nat) (acc : List Char) : List Char :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      let c := Char.ofNat (33 + n % base)
      if n < base then c :: acc
      else go fuel' (n / base - 1) (c :: acc)
  String.ofList (go 4 idx [])

private structure SignalDesc where
  id     : String
  name   : String
  width  : Nat
  source : String -- "in", "out", "reg"
  ty     : HType
  orig   : String

private def collectScalars (src : String) (baseName : String) (ty : HType) : List (String × Nat × String × HType × String) :=
  match ty with
  | .bit => [(baseName, 1, src, .bit, baseName)]
  | .bv w => [(baseName, max w 1, src, .bv w, baseName)]
  | .vec n el =>
    (List.range n).flatMap fun i =>
      collectScalars src s!"{baseName}_{i}" el

private def readScalarFromEnv (env : HEnv) (name : String) : HType → Nat
  | .bit => if env.bits name then 1 else 0
  | .bv w => (env.bvs w name).toNat
  | .vec _ _ => 0

private def flattenEnv (env : HEnv) (baseName : String) : (ty : HType) → List (String × Nat × Nat)
  | .bit => [(baseName, 1, if env.bits baseName then 1 else 0)]
  | .bv w => [(baseName, max w 1, (env.bvs w baseName).toNat)]
  | .vec n el =>
    let v := env.lookup (.vec n el) baseName
    (List.finRange n).flatMap fun i =>
      flattenVal s!"{baseName}_{i.val}" el (v i)
where
  flattenVal (nm : String) : (t : HType) → t.denote → List (String × Nat × Nat)
    | .bit, b => [(nm, 1, if b then 1 else 0)]
    | .bv w, x => [(nm, max w 1, x.toNat)]
    | .vec n el, f =>
      (List.finRange n).flatMap fun i => flattenVal s!"{nm}_{i.val}" el (f i)

private def emitValue (id : String) (w : Nat) (v : Nat) : String :=
  if w <= 1 then s!"{if (v &&& 1) == 1 then 1 else 0}{id}"
  else s!"b{natToBinStr w v} {id}"

/-- Simulate `d` on `inputs` using Lean's exact `traceDesign` and emit a complete IEEE 1364 `.vcd` string. -/
def dumpVCD (d : HDesign) (inputs : List HEnv) : String :=
  match d.findModule d.top with
  | none => "$comment Empty design $end\n"
  | some m =>
    let trace := traceDesign d inputs
    -- Build signal table: clock, reset, inputs, outputs, top-level regs
    let rawSigs : List (String × Nat) :=
      [("clock", 1), ("reset", 1)] ++
      (m.inputs.flatMap fun p => (collectScalars "in" p.name p.ty).map fun x => (x.1, x.2.1)) ++
      (m.outputs.flatMap fun o => (collectScalars "out" o.name o.ty).map fun x => (x.1, x.2.1)) ++
      (m.regs.flatMap fun r => (collectScalars "reg" ("reg_" ++ r.name) r.ty).map fun x => (x.1, x.2.1))
    let idMap : List (String × Nat × String) :=
      (rawSigs.zip (List.range rawSigs.length)).map fun ((nm, w), idx) => (nm, w, vcdId idx)
    let lookupId (nm : String) : Option (Nat × String) :=
      idMap.find? (fun p => p.1 == nm) |>.map fun p => (p.2.1, p.2.2)

    let header : List String := [
      "$version LambdaHDL v0.2 Pure Lean VCD Dumper $end",
      "$timescale 1ns $end",
      s!"$scope module {m.name} $end"
    ] ++ (idMap.map fun (nm, w, id) => s!"$var wire {w} {id} {nm} $end") ++ [
      "$upscope $end",
      "$enddefinitions $end"
    ]

    let cycleLines : List String :=
      (trace.zip (List.range trace.length)).flatMap fun ((inEnv, outEnv, st'), cyc) =>
        let tRise := cyc * 10
        let tFall := cyc * 10 + 5
        let inVals  := m.inputs.flatMap fun p => flattenEnv inEnv p.name p.ty
        let outVals := m.outputs.flatMap fun o => flattenEnv outEnv o.name o.ty
        let regVals := m.regs.flatMap fun r =>
          (flattenEnv st'.regs r.name r.ty).map fun (nm, w, v) => ("reg_" ++ nm, w, v)
        let emitGroup (vals : List (String × Nat × Nat)) : List String :=
          vals.filterMap fun (nm, _, v) =>
            match lookupId nm with
            | some (w, id) => some (emitValue id w v)
            | none => none
        let clkId := (lookupId "clock").map (·.2) |>.getD "!"
        let rstId := (lookupId "reset").map (·.2) |>.getD "\""
        [s!"#{tRise}", s!"1{clkId}", s!"0{rstId}"] ++
          emitGroup inVals ++ emitGroup outVals ++ emitGroup regVals ++
        [s!"#{tFall}", s!"0{clkId}"]

    String.intercalate "\n" (header ++ cycleLines) ++ "\n"

end LambdaHDL.Sim.VCD
