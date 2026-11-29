import LambdaHDL
import LambdaHDL.DiffTest.Gen
import LambdaHDL.DiffTest.Designs
import LambdaHDL.DiffTest.Directed

/-!
# Backend translation-validation case generator (`lambda-hdl-difftest`)

For every shipped design (`LambdaHDL.DiffTest.Designs.shipped`) and `N` seeded random
well-formed modules (`LambdaHDL.DiffTest.Gen`), this executable

1. draws a random input trace (SplitMix64, fixed per case),
2. runs the Lean reference semantics (`stepModule` via `runDesign`) to obtain the
   expected cycle-by-cycle outputs and the first cycle at which an `HAssert` fails,
3. writes `<out>/<case>/` containing `design.sv`, `design.fir`, `Sim.hpp`,
   `trace.smt2` (flat modules only, `SMT2.emitTraceEquivCheck`), `stim.txt`,
   `expected.txt`, and `manifest.json`.

`scripts/difftest.py` then runs every backend on every case and compares.

Usage: `lambda-hdl-difftest [--out DIR] [--n N] [--seed S] [--cycles C] [--no-shipped]`
-/

namespace LambdaHDL.DiffTest

open LambdaHDL

/-! ## Flattened port ABI -/

/-- One scalar leaf of a (possibly `Vec`) port. `sv` matches the flattened SystemVerilog /
    firtool port name, `cpp` the CppSim member access path, `smt` the SMT2 term (with `@T@`
    standing for the cycle number). -/
structure Leaf where
  sv    : String
  cpp   : String
  smt   : String
  w     : Nat
  isBit : Bool

def leavesOf (sv cpp smt : String) : HType → List Leaf
  | .bit => [⟨sv, cpp, smt, 1, true⟩]
  | .bv w => [⟨sv, cpp, smt, w, false⟩]
  | .vec n el => (List.range n).flatMap fun i =>
      leavesOf s!"{sv}_{i}" s!"{cpp}[{i}]"
        s!"(select {smt} (_ bv{i} {if n ≤ 256 then 8 else 16}))" el

def leafVals : (t : HType) → t.denote → List Nat
  | .bit, b => [if b then 1 else 0]
  | .bv _, v => [v.toNat]
  | .vec n el, f => (List.finRange n).flatMap fun i => leafVals el (f i)

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-! ## Shift guarding (Lean side only)

`HExpr.eval` computes `x <<< s` as `BitVec.ofNat w (x.toNat <<< s)`, which panics
("Nat.shiftl exponent is too big") or exhausts memory for huge shift amounts (e.g. a 65-bit
shift operand). For the *reference run only*, shifts are rewritten into the semantically equal
`mux (s <u w) (shift x s) (saturated)`, so `eval` never performs a huge shift (`mux` is lazy):
`x <<< s = x >>> s = 0` and `sshiftRight x s = sshiftRight x (w-1)` whenever `s ≥ w`. -/

mutual
def guardShifts : {t : HType} → HExpr t → HExpr t
  | _, .litBit b => .litBit b
  | _, .litBV v => .litBV v
  | t, .ref _ n => .ref t n
  | _, .bNot a => .bNot (guardShifts a)
  | _, .bAnd a b => .bAnd (guardShifts a) (guardShifts b)
  | _, .bOr a b => .bOr (guardShifts a) (guardShifts b)
  | _, .bXor a b => .bXor (guardShifts a) (guardShifts b)
  | _, .bvAdd a b => .bvAdd (guardShifts a) (guardShifts b)
  | _, .bvSub a b => .bvSub (guardShifts a) (guardShifts b)
  | _, .bvMul a b => .bvMul (guardShifts a) (guardShifts b)
  | _, .bvAnd a b => .bvAnd (guardShifts a) (guardShifts b)
  | _, .bvOr a b => .bvOr (guardShifts a) (guardShifts b)
  | _, .bvXor a b => .bvXor (guardShifts a) (guardShifts b)
  | _, .bvNot a => .bvNot (guardShifts a)
  | _, .bvShl (w := w) (sw := sw) a sh =>
    shiftGuard sw w (guardShifts sh) (.bvShl (guardShifts a) (guardShifts sh)) (.litBV (BitVec.ofNat w 0))
  | _, .bvShr (w := w) (sw := sw) a sh =>
    shiftGuard sw w (guardShifts sh) (.bvShr (guardShifts a) (guardShifts sh)) (.litBV (BitVec.ofNat w 0))
  | _, .bvAshr (w := w) (sw := sw) a sh =>
    shiftGuard sw w (guardShifts sh) (.bvAshr (guardShifts a) (guardShifts sh))
      (.bvAshr (guardShifts a) (.litBV (BitVec.ofNat sw (w - 1))))
  | _, .bvEq a b => .bvEq (guardShifts a) (guardShifts b)
  | _, .bvUlt a b => .bvUlt (guardShifts a) (guardShifts b)
  | _, .bvSlt a b => .bvSlt (guardShifts a) (guardShifts b)
  | _, .bvSlice a lo l => .bvSlice (guardShifts a) lo l
  | _, .bvCat hi lo => .bvCat (guardShifts hi) (guardShifts lo)
  | _, .bvZext a ow => .bvZext (guardShifts a) ow
  | _, .bvSext a ow => .bvSext (guardShifts a) ow
  | _, .mux c a b => .mux (guardShifts c) (guardShifts a) (guardShifts b)
  | _, .vecLit elems => .vecLit (fun i => guardShifts (elems i))
  | _, .vecGet v i => .vecGet (guardShifts v) i
  | _, .vecIdx hn v ix => .vecIdx hn (guardShifts v) (guardShifts ix)

/-- `mux (sh <u w) inRange saturated` when `w` is representable in `sw` bits (otherwise
    every shift amount is already `< w`). -/
def shiftGuard (sw w : Nat) (sh : HExpr (.bv sw)) (inRange saturated : HExpr (.bv w)) : HExpr (.bv w) :=
  if w < 2 ^ sw then .mux (.bvUlt sh (.litBV (BitVec.ofNat sw w))) inRange saturated
  else inRange
end

def guardModule (m : HModule) : HModule :=
  { m with
    outputs := m.outputs.map fun o => { o with expr := guardShifts o.expr }
    wires := m.wires.map fun w => { w with expr := guardShifts w.expr }
    mems := m.mems.map fun mem =>
      { mem with
        rAddr := guardShifts mem.rAddr, rEn := guardShifts mem.rEn, wEn := guardShifts mem.wEn
        wAddr := guardShifts mem.wAddr, wData := guardShifts mem.wData
        extraReads := mem.extraReads.map fun rp =>
          { rp with rAddr := guardShifts rp.rAddr, rEn := guardShifts rp.rEn }
        wStrb := mem.wStrb.map guardShifts }
    submods := m.submods.map fun s =>
      { s with inWires := s.inWires.map fun iw => { iw with expr := guardShifts iw.expr } }
    rules := m.rules.map fun r =>
      { r with
        guard := guardShifts r.guard
        updates := r.updates.map fun
          | .setReg n ty v => .setReg n ty (guardShifts v)
          | .setVecElem n len iw hn el ix v => .setVecElem n len iw hn el (guardShifts ix) (guardShifts v) }
    asserts := m.asserts.map fun a => { a with cond := guardShifts a.cond } }

/-! ## Assertion probes (Lean side only)

`stepModule` does not report assertion results, so for the reference run every module's
`HAssert` conditions are exposed as extra `bit` outputs `__a<k>` and re-exported through
the hierarchy. The emitted design is the original, unprobed one. -/

def probeDesign (d : HDesign) : HDesign × List (String × String) := Id.run do
  let mut probes : List (String × List (String × String)) := []
  let mut mods : List HModule := []
  for m in d.modules do
    let own := m.asserts.zipIdx.map fun (a, i) => (s!"__a{i}", s!"{m.name}.{a.name}")
    let ownOuts : List OutAssign := m.asserts.zipIdx.map fun (a, i) =>
      { name := s!"__a{i}", ty := .bit, expr := a.cond }
    let mut childOuts : List OutAssign := []
    let mut childProbes : List (String × String) := []
    let mut subs : List SubModInst := []
    for sub in m.submods do
      let cps := (probes.find? (·.1 == sub.moduleName)).map (·.2) |>.getD []
      subs := subs ++ [{ sub with outPorts := sub.outPorts ++ cps.map fun (pn, _) => { name := pn, ty := .bit } }]
      for (pn, lbl) in cps do
        let nm := s!"__a_{sub.instName}{pn}"
        childOuts := childOuts ++ [{ name := nm, ty := .bit, expr := .ref .bit s!"{sub.instName}_{pn}" }]
        childProbes := childProbes ++ [(nm, lbl)]
    probes := probes ++ [(m.name, own ++ childProbes)]
    mods := mods ++ [{ m with outputs := m.outputs ++ ownOuts ++ childOuts, submods := subs }]
  let topProbes := (probes.find? (·.1 == d.top)).map (·.2) |>.getD []
  return ({ d with modules := mods }, topProbes)

/-! ## Tiny JSON writer -/

def jstr (s : String) : String := "\"" ++ s ++ "\""
def jobj (kvs : List (String × String)) : String :=
  "{" ++ ", ".intercalate (kvs.map fun (k, v) => jstr k ++ ": " ++ v) ++ "}"
def jarr (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"
def jbool (b : Bool) : String := if b then "true" else "false"

def leafJson (l : Leaf) : String :=
  jobj [("sv", jstr l.sv), ("cpp", jstr l.cpp), ("smt", jstr l.smt),
        ("w", toString l.w), ("bit", jbool l.isBit)]

/-! ## Case emission -/

structure CaseResult where
  name    : String
  smt2    : Bool
  assertFail : Option Nat

def isFlat (d : HDesign) (top : HModule) : Bool :=
  d.modules.length == 1 && top.submods.isEmpty && top.blackboxes.isEmpty && top.extraDomains.isEmpty

def emitCase (outDir : System.FilePath) (caseName kind : String) (seed : UInt64)
    (d : HDesign) (cycles : Nat) (features : List String := []) : IO CaseResult := do
  let some top := d.findModule d.top
    | throw <| IO.userError s!"[difftest] {caseName}: top module '{d.top}' not found"
  match LambdaHDL.Check.checkDesign d with
  | .error err => throw <| IO.userError s!"[difftest] {caseName}: checkDesign rejected design: {err}"
  | .ok () => pure ()
  -- 1. Random stimulus
  let stimM : RandM (List HEnv) := do
    let mut envs : List HEnv := []
    for _ in [0:cycles] do
      let mut env := HEnv.empty
      for p in top.inputs do
        env := env.setVal (t := p.ty) p.name (← randVal p.ty)
      envs := envs ++ [env]
    return envs
  let (stim, _) := stimM.run { rng := seed ^^^ 0x5DEECE66D }
  -- 2. Lean reference run (with assertion probes)
  let (pd, probes) := probeDesign d
  let pd := { pd with modules := pd.modules.map guardModule }
  let outs := runDesign pd stim
  let mut assertFail : Option Nat := none
  let mut assertNames : List String := []
  for (o, t) in outs.zipIdx do
    if assertFail.isNone then
      let bad := probes.filter fun (pn, _) => !(o.lookup .bit pn)
      if !bad.isEmpty then
        assertFail := some t
        assertNames := bad.map (·.2)
  -- 3. Files
  let dir := outDir / caseName
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "design.sv") (LambdaHDL.Backend.Verilog.emitDesign d)
  IO.FS.writeFile (dir / "design.fir") (LambdaHDL.Backend.FIRRTL.emitDesign d)
  IO.FS.writeFile (dir / "Sim.hpp") (LambdaHDL.Backend.CppSim.emitDesign d)
  let flat := isFlat d top
  if flat then
    IO.FS.writeFile (dir / "trace.smt2") (LambdaHDL.Backend.SMT2.emitTraceEquivCheck top stim outs)
  let inLeaves := top.inputs.flatMap fun p => leavesOf p.name p.name s!"{p.name}_t@T@" p.ty
  let outLeaves := top.outputs.flatMap fun o => leavesOf o.name o.name s!"_out_{o.name}_t@T@" o.ty
  let stimLines := stim.map fun env =>
    " ".intercalate (top.inputs.flatMap fun p => (leafVals p.ty (env.lookup p.ty p.name)).map hex)
  IO.FS.writeFile (dir / "stim.txt") ("\n".intercalate stimLines ++ "\n")
  let expLines := outs.map fun env =>
    " ".intercalate (top.outputs.flatMap fun o => (leafVals o.ty (env.lookup o.ty o.name)).map hex)
  IO.FS.writeFile (dir / "expected.txt") ("\n".intercalate expLines ++ "\n")
  let doms := top.allDomains.map fun dm =>
    jobj [("name", jstr dm.name), ("clk", jstr dm.clkName), ("rst", jstr dm.rstName),
          ("active_high", jbool dm.resetActiveHigh)]
  let manifest := jobj [
    ("name", jstr caseName), ("kind", jstr kind), ("seed", toString seed.toNat),
    ("top", jstr d.top), ("cycles", toString cycles),
    ("modules", toString d.modules.length),
    ("smt2", jbool flat),
    ("features", jarr (features.map jstr)),
    ("domains", jarr doms),
    ("inputs", jarr (inLeaves.map leafJson)),
    ("outputs", jarr (outLeaves.map leafJson)),
    ("assert_fail_cycle", match assertFail with | some c => toString c | none => "null"),
    ("assert_fail_names", jarr (assertNames.map jstr)) ]
  IO.FS.writeFile (dir / "manifest.json") (manifest ++ "\n")
  return { name := caseName, smt2 := flat, assertFail }

/-! ## CLI -/

structure Opts where
  out     : String := "gen/difftest"
  n       : Nat := 40
  seed    : Nat := 1
  cycles  : Nat := 24
  shipped : Bool := true
  only    : Option String := none

partial def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--out" :: v :: rest, o => parseArgs rest { o with out := v }
  | "--n" :: v :: rest, o => match v.toNat? with
    | some k => parseArgs rest { o with n := k } | none => .error s!"bad --n {v}"
  | "--seed" :: v :: rest, o => match v.toNat? with
    | some k => parseArgs rest { o with seed := k } | none => .error s!"bad --seed {v}"
  | "--cycles" :: v :: rest, o => match v.toNat? with
    | some k => parseArgs rest { o with cycles := k } | none => .error s!"bad --cycles {v}"
  | "--no-shipped" :: rest, o => parseArgs rest { o with shipped := false }
  | "--only" :: v :: rest, o => parseArgs rest { o with only := some v }
  | a :: _, _ => .error s!"unknown argument '{a}'"

def caseSeed (base i : Nat) : UInt64 :=
  UInt64.ofNat (base * 1000003 + i * 7919 + 17)

/-- Every third random case uses `Profile.clean` (no construct that triggers a known bug);
    the others enable each known-bug feature independently with probability 35%. -/
def caseProfile (seed : UInt64) (i : Nat) : Profile :=
  if i % 3 == 0 then Profile.clean
  else
    let m : RandM Profile := do
      -- zero-width types and writable-RAM initData are statically rejected by `Check` now
      -- (covered by `Directed.rejected`), so random cases no longer generate them.
      return { zeroWidth := false, w1Ext := ← chance 35, nonPow2Idx := ← chance 35,
               narrowIdx := ← chance 35, lowRstAssert := ← chance 35, initRam := false,
               combChain := ← chance 35, hugeShift := ← chance 35, strb8 := ← chance 35 }
    (m.run { rng := seed ^^^ 0xF00DF00D }).1

def runMain (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"[difftest] {e}"; return 2
  let outDir : System.FilePath := o.out
  IO.FS.createDirAll outDir
  let mut names : Array String := #[]
  let want (nm : String) : Bool := match o.only with | some x => x == nm | none => true
  if o.shipped then
    for (d, i) in Designs.shipped.zipIdx do
      let nm := s!"ship_{d.top}"
      if want nm then
        let r ← emitCase outDir nm "shipped" (caseSeed o.seed (100000 + i)) d (o.cycles + 8)
        names := names.push r.name
  if o.shipped then
    for (d, i) in Directed.cases.zipIdx do
      let nm := s!"dir_{d.top}"
      if want nm then
        let r ← emitCase outDir nm "directed" (caseSeed o.seed (200000 + i)) d o.cycles
        names := names.push r.name
  if o.shipped then
    for d in Directed.rejected do
      match LambdaHDL.Check.checkDesign d with
      | .ok () =>
        IO.eprintln s!"[difftest] dir_{d.top}: checkDesign ACCEPTED a design it must reject"
        return 1
      | .error e => IO.println s!"[difftest] dir_{d.top}: rejected by checkDesign as required ({e})"
  let mut rejected := 0
  for i in [0:o.n] do
    let nm := s!"rand_{o.seed}_{i}"
    if want nm then
      let seed := caseSeed o.seed i
      let prof := caseProfile seed i
      let (m, rej) := genCheckedModule s!"R{o.seed}_{i}" seed prof
      rejected := rejected + rej
      let r ← emitCase outDir nm "random" seed { top := m.name, modules := [m] } o.cycles prof.names
      names := names.push r.name
  IO.FS.writeFile (outDir / "cases.txt") ("\n".intercalate names.toList ++ "\n")
  IO.println s!"[difftest] wrote {names.size} cases to {outDir} (random modules rejected by checkModule and regenerated: {rejected})"
  return 0

end LambdaHDL.DiffTest

def main (args : List String) : IO UInt32 := LambdaHDL.DiffTest.runMain args
