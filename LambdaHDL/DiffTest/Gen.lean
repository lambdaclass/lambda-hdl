import LambdaHDL

/-!
# Seeded random well-formed `HModule` generator (`LambdaHDL.DiffTest.Gen`)

Deterministic (SplitMix64) generator of random `HExpr` trees over every `HExpr`
constructor and random single-module designs with inputs, registers (scalar and
`Vec`), wires, `syncBRAM`/`combLUT` memories (ROM `initData`, writable `initData`,
`rEn`, `extraReads`, `wStrb`), guarded rules (`setReg` and dynamic `setVecElem`),
assertions, and both reset polarities. Only designs accepted by
`LambdaHDL.Check.checkModule` are returned.
-/

namespace LambdaHDL.DiffTest

open LambdaHDL

/-! ## SplitMix64 PRNG -/

/-- Per-case feature switches. Each switch enables constructs that trigger an emitter or
    reference-semantics bug that is already known (see `scripts/difftest_xfail.txt`), so that
    a share of the random corpus stays clean of known bugs and keeps detecting new ones. -/
structure Profile where
  /-- `bvCat` with a zero-width (`bv 0`) operand. -/
  zeroWidth   : Bool := true
  /-- `bvSlice`/`bvSext` whose source is 1 bit wide (Verilog emits `logic t; t[0:0]`). -/
  w1Ext       : Bool := true
  /-- Dynamic `vecIdx`/`setVecElem` on non-power-of-two vector lengths. -/
  nonPow2Idx  : Bool := true
  /-- Dynamic index expressions narrower than `clog2 n`. -/
  narrowIdx   : Bool := true
  /-- `HAssert`s in active-low-reset modules. -/
  lowRstAssert : Bool := true
  /-- Writable memories with `initData`. -/
  initRam     : Bool := true
  /-- `combLUT` read addresses that depend on another `combLUT`'s read data. -/
  combChain   : Bool := true
  /-- Shift amounts that may be (constant-folded to) values ≥ 2^31. -/
  hugeShift   : Bool := true
  /-- Byte-masked (`wStrb`) memories with `dataWidth = 8` (1-bit strobe). -/
  strb8       : Bool := true
  deriving Repr

def Profile.clean : Profile :=
  { zeroWidth := false, w1Ext := false, nonPow2Idx := false, narrowIdx := false,
    lowRstAssert := false, initRam := false, combChain := false, hugeShift := false,
    strb8 := false }

def Profile.names (p : Profile) : List String :=
  [("zero_width_cat", p.zeroWidth), ("w1_slice_sext", p.w1Ext), ("nonpow2_dyn_index", p.nonPow2Idx),
   ("narrow_dyn_index", p.narrowIdx), ("assert_active_low_reset", p.lowRstAssert),
   ("writable_ram_initdata", p.initRam), ("comblut_chain", p.combChain),
   ("huge_shift_amount", p.hugeShift), ("byte_strobe_dw8", p.strb8)].filterMap
    fun (n, b) => if b then some n else none

structure GenState where
  rng  : UInt64
  prof : Profile := {}

abbrev RandM := StateM GenState

def getProf : RandM Profile := do return (← get).prof

def nextU64 : RandM UInt64 := do
  let st ← get
  let s := st.rng + 0x9E3779B97F4A7C15
  set { st with rng := s }
  let z1 := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  return z2 ^^^ (z2 >>> 31)

/-- Uniform in `[0, n)` (0 when `n = 0`). -/
def randNat (n : Nat) : RandM Nat := do
  if n == 0 then return 0
  return (← nextU64).toNat % n

def randRange (lo hi : Nat) : RandM Nat := do
  return lo + (← randNat (hi - lo + 1))

def chance (pct : Nat) : RandM Bool := do
  return (← randNat 100) < pct

def pick {α : Type} [Inhabited α] (xs : List α) : RandM α := do
  return xs[← randNat xs.length]!

def randBits (w : Nat) : RandM Nat := do
  let mut acc := 0
  for i in [0:(w + 63) / 64] do
    acc := acc ||| ((← nextU64).toNat <<< (64 * i))
  return acc % 2 ^ w

/-- Random `w`-bit value biased towards edge cases (0, 1, all-ones, MSB, MSB-1, tiny). -/
def randBVNat (w : Nat) : RandM Nat := do
  if w == 0 then return 0
  match ← randNat 12 with
  | 0 => return 0
  | 1 => return 2 ^ w - 1
  | 2 => return 1
  | 3 => return 2 ^ (w - 1)
  | 4 => return 2 ^ (w - 1) - 1
  | 5 => randNat (min (2 ^ w) 8)
  | 6 => randNat (min (2 ^ w) 8)
  | _ => randBits w

def randVal : (t : HType) → RandM t.denote
  | .bit => chance 50
  | .bv w => do return BitVec.ofNat w (← randBVNat w)
  | .vec n el => do
    let mut xs : Array el.denote := #[]
    for _ in [0:n] do
      xs := xs.push (← randVal el)
    let z := el.zero
    return (fun i => xs.getD i.val z : Fin n → el.denote)

/-! ## Types and expressions -/

abbrev Scope := List (String × HType)

def widthPool : List Nat :=
  [1, 1, 1, 2, 3, 4, 5, 7, 8, 8, 9, 12, 16, 17, 31, 32, 32, 33, 48, 63, 64, 64, 65, 70]

def randWidth : RandM Nat := pick widthPool
def idxWidth : RandM Nat := pick [1, 2, 2, 3, 3, 4, 5, 8, 16, 32, 33, 64, 65]
def shWidthPool : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 16, 32, 33, 63, 64, 65, 70]
def vecLen : RandM Nat := pick [1, 2, 3, 3, 4, 4, 5, 6, 7, 8]

def randType : RandM HType := do
  let k ← randNat 100
  if k < 22 then return .bit
  else if k < 82 then return .bv (← randWidth)
  else
    let n ← vecLen
    let ek ← randNat 10
    if ek < 3 then return .vec n .bit
    else if ek < 9 then return .vec n (.bv (← pick [1, 2, 3, 4, 8, 13, 16, 32, 33, 64, 65]))
    else return .vec n (.vec (← pick [1, 2, 3]) (.bv (← pick [1, 2, 4, 5, 8])))

def zeroExpr : (t : HType) → HExpr t
  | .bit => .litBit false
  | .bv w => .litBV (BitVec.ofNat w 0)
  | .vec _ el => .vecLit (fun _ => zeroExpr el)

instance {t : HType} : Inhabited (HExpr t) := ⟨zeroExpr t⟩
instance {t : HType} : Inhabited (RandM (HExpr t)) := ⟨pure (zeroExpr t)⟩

def bvRefs (sc : Scope) : List (String × Nat) :=
  sc.filterMap fun (nm, ty) => match ty with
    | .bv w => if w > 0 then some (nm, w) else none
    | _ => none

/-- Sources allowed under `bvSlice`/`bvSext` for the current profile. -/
def extSrcRefs (sc : Scope) : RandM (List (String × Nat)) := do
  let p ← getProf
  return (bvRefs sc).filter fun (_, w) => p.w1Ext || w > 1

def isPow2 (n : Nat) : Bool := n > 0 && (n &&& (n - 1)) == 0

def clog2 (n : Nat) : Nat := if n <= 1 then 1 else Nat.log2 (n - 1) + 1

/-- Dynamic index width for a vector of length `n` under the current profile. -/
def idxWidthFor (n : Nat) : RandM Nat := do
  let iw ← idxWidth
  if (← getProf).narrowIdx then return iw else return max iw (clog2 n)

def refsOfType (sc : Scope) (t : HType) : List String :=
  (sc.filter (·.2 == t)).map (·.1)

def genLitBV (w : Nat) : RandM (HExpr (.bv w)) := do
  return .litBV (BitVec.ofNat w (← randBVNat w))

/-- Depth-0 expression: a reference, a literal, or a width adapter around a reference. -/
def genLeaf (sc : Scope) : (t : HType) → RandM (HExpr t)
  | .bit => do
    let rs := refsOfType sc .bit
    if !rs.isEmpty && (← chance 75) then return .ref .bit (← pick rs)
    let bvs ← extSrcRefs sc
    if !bvs.isEmpty && (← chance 60) then
      let (nm, w) ← pick bvs
      return .bvEq (.bvSlice (.ref (.bv w) nm) (← randNat w) 1) (.litBV 1#1)
    return .litBit (← chance 50)
  | .bv w => do
    let rs := refsOfType sc (.bv w)
    if !rs.isEmpty && (← chance 70) then return .ref (.bv w) (← pick rs)
    let bvs := bvRefs sc
    if !bvs.isEmpty && (← chance 75) then
      let (nm, sw) ← pick bvs
      let src : HExpr (.bv sw) := .ref (.bv sw) nm
      let k ← randNat 3
      let k := if sw == 1 && !(← getProf).w1Ext then 0 else k
      match k with
      | 0 => return .bvZext src w
      | 1 => return .bvSext src w
      | _ => return .bvSlice src (← randNat (sw + 1)) w
    genLitBV w
  | .vec n el => do
    let rs := refsOfType sc (.vec n el)
    if !rs.isEmpty && (← chance 85) then return .ref (.vec n el) (← pick rs)
    let mut xs : Array (HExpr el) := #[]
    for _ in [0:n] do
      xs := xs.push (← genLeaf sc el)
    return .vecLit fun i => xs.getD i.val (zeroExpr el)

/-- Pick an operand width, preferring widths that already exist in scope. -/
def operandWidth (sc : Scope) : RandM Nat := do
  let ws := (bvRefs sc).map (·.2)
  if !ws.isEmpty && (← chance 65) then pick ws else randWidth

def shWidth : RandM Nat := pick shWidthPool

/-- Operand width for `bvSlice`/`bvSext` sources under the current profile. -/
def extWidth (sc : Scope) : RandM Nat := do
  let w ← operandWidth sc
  if w == 1 && !(← getProf).w1Ext then return 2 else return w

/-- Vector lengths of in-scope vectors whose element type is `el`. -/
def vecLensFor (sc : Scope) (el : HType) : List Nat :=
  sc.filterMap fun (_, ty) => match ty with
    | .vec n e => if e == el then some n else none
    | _ => none

/-- Knob: percentage of `bvCat`s that get a zero-width operand (exercises `bv 0`). -/
def zeroWidthCatPct : Nat := 4

mutual

partial def genExpr (sc : Scope) (d : Nat) : (t : HType) → RandM (HExpr t)
  | .bit => do
    if d == 0 || (← chance 18) then genLeaf sc .bit else genBit sc (d - 1)
  | .bv w => do
    if d == 0 || (← chance 18) then genLeaf sc (.bv w) else genBV sc (d - 1) w
  | .vec n el => do
    if d == 0 || (← chance 18) then genLeaf sc (.vec n el) else genVec sc (d - 1) n el

partial def genBit (sc : Scope) (d' : Nat) : RandM (HExpr .bit) := do
    match ← randNat 12 with
    | 0 => return .bNot (← genExpr sc d' .bit)
    | 1 => return .bAnd (← genExpr sc d' .bit) (← genExpr sc d' .bit)
    | 2 => return .bOr (← genExpr sc d' .bit) (← genExpr sc d' .bit)
    | 3 => return .bXor (← genExpr sc d' .bit) (← genExpr sc d' .bit)
    | 4 => do
      let w ← operandWidth sc
      return .bvEq (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 5 => do
      let w ← operandWidth sc
      return .bvUlt (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 6 => do
      let w ← operandWidth sc
      return .bvSlt (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 7 => return .mux (← genExpr sc d' .bit) (← genExpr sc d' .bit) (← genExpr sc d' .bit)
    | 8 => genVecAccess sc d' .bit
    | 9 => genVecAccess sc d' .bit
    | _ => genLeaf sc .bit

partial def genBV (sc : Scope) (d' w : Nat) : RandM (HExpr (.bv w)) := do
    match ← randNat 19 with
    | 0 => return .bvAdd (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 1 => return .bvSub (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 2 => return .bvMul (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 3 => return .bvAnd (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 4 => return .bvOr (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 5 => return .bvXor (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 6 => return .bvNot (← genExpr sc d' (.bv w))
    | 7 => do
      let sw ← shWidth
      return .bvShl (← genExpr sc d' (.bv w)) (← genShamt sc d' sw w)
    | 8 => do
      let sw ← shWidth
      return .bvShr (← genExpr sc d' (.bv w)) (← genShamt sc d' sw w)
    | 9 => do
      let sw ← shWidth
      return .bvAshr (← genExpr sc d' (.bv w)) (← genShamt sc d' sw w)
    | 10 => do
      let sw ← extWidth sc
      let lo ← if ← chance 85 then randNat sw else randNat (sw + 3)
      return .bvSlice (← genExpr sc d' (.bv sw)) lo w
    | 11 => genCat sc d' w
    | 12 => genCat sc d' w
    | 13 => do
      let sw ← operandWidth sc
      return .bvZext (← genExpr sc d' (.bv sw)) w
    | 14 => do
      let sw ← extWidth sc
      return .bvSext (← genExpr sc d' (.bv sw)) w
    | 15 => return .mux (← genExpr sc d' .bit) (← genExpr sc d' (.bv w)) (← genExpr sc d' (.bv w))
    | 16 => genVecAccess sc d' (.bv w)
    | 17 => genVecAccess sc d' (.bv w)
    | _ => genLeaf sc (.bv w)

partial def genVec (sc : Scope) (d' n : Nat) (el : HType) : RandM (HExpr (.vec n el)) := do
    match ← randNat 4 with
    | 0 => do
      let mut xs : Array (HExpr el) := #[]
      for _ in [0:n] do
        xs := xs.push (← genExpr sc (d' / 2) el)
      return .vecLit fun i => xs.getD i.val (zeroExpr el)
    | 1 => return .mux (← genExpr sc d' .bit) (← genExpr sc d' (.vec n el)) (← genExpr sc d' (.vec n el))
    | _ => genLeaf sc (.vec n el)

/-- Shift amount: either a small literal, a narrow zero-extended value, or a random expression. -/
partial def genShamt (sc : Scope) (d sw w : Nat) : RandM (HExpr (.bv sw)) := do
  match ← randNat 4 with
  | 0 => return .litBV (BitVec.ofNat sw (← randNat (w + 2)))
  | 1 => return .bvZext (← genExpr sc d (.bv 3)) sw
  | _ =>
    -- firtool folds constant `dshr` amounts into a 32-bit `shr` amount: keep amounts below
    -- 2^31 unless the `hugeShift` feature is on.
    if sw > 31 && !(← getProf).hugeShift then return .bvZext (← genExpr sc d (.bv 31)) sw
    genExpr sc d (.bv sw)

partial def genCat (sc : Scope) (d w : Nat) : RandM (HExpr (.bv w)) := do
  if (← getProf).zeroWidth && (← chance zeroWidthCatPct) then
    let z ← genZeroWidth sc
    let other ← genExpr sc d (.bv w)
    if ← chance 50 then
      have h : 0 + w = w := by omega
      return h ▸ HExpr.bvCat z other
    else
      have h : w + 0 = w := by omega
      return h ▸ HExpr.bvCat other z
  if w < 2 then return ← genLeaf sc (.bv w)
  let w1 ← randRange 1 (w - 1)
  if hle : w1 ≤ w then
    let hi ← genExpr sc d (.bv w1)
    let lo ← genExpr sc d (.bv (w - w1))
    have h : w1 + (w - w1) = w := by omega
    return h ▸ HExpr.bvCat hi lo
  else genLeaf sc (.bv w)

/-- A zero-width (`bv 0`) operand. -/
partial def genZeroWidth (sc : Scope) : RandM (HExpr (.bv 0)) := do
  let bvs := bvRefs sc
  match ← randNat 3 with
  | 0 => return .litBV 0#0
  | 1 =>
    if bvs.isEmpty then return .litBV 0#0
    let (nm, sw) ← pick bvs
    return .bvSlice (.ref (.bv sw) nm) (← randNat sw) 0
  | _ =>
    if bvs.isEmpty then return .litBV 0#0
    let (nm, sw) ← pick bvs
    return .bvZext (.ref (.bv sw) nm) 0

/-- Static (`vecGet`) or dynamic (`vecIdx`, random index width) vector element access. -/
partial def genVecAccess (sc : Scope) (d : Nat) (el : HType) : RandM (HExpr el) := do
  let lens := vecLensFor sc el
  let n ← if !lens.isEmpty && (← chance 85) then pick lens else vecLen
  if h : n > 0 then
    let v ← genExpr sc (d / 2) (.vec n el)
    let dynOk := isPow2 n || (← getProf).nonPow2Idx
    if !dynOk || (← chance 35) then
      let k ← randNat n
      return .vecGet v ⟨k % n, Nat.mod_lt _ h⟩
    else
      let iw ← idxWidthFor n
      return .vecIdx h v (← genExpr sc d (.bv iw))
  else genLeaf sc el

end

/-! ## Random modules -/

structure MemPlan where
  name : String
  kind : MemKind
  aw : Nat
  dw : Nat
  rom : Bool
  initData : Array Nat
  extra : Bool
  strb : Bool

def genMemPlan (i : Nat) (forceComb : Bool := false) : RandM MemPlan := do
  let kind ← if forceComb then pure MemKind.combLUT
    else if ← chance 50 then pure MemKind.syncBRAM else pure MemKind.combLUT
  let aw ← pick [1, 2, 2, 3, 3, 4, 5]
  let dw ← pick [1, 3, 8, 8, 13, 16, 16, 24, 32, 32, 33, 64, 65]
  let depth := 2 ^ aw
  let hasInit ← chance 45
  let mut initData : Array Nat := #[]
  if hasInit then
    let cnt ← randRange 1 depth
    for _ in [0:cnt] do
      initData := initData.push (← randBVNat dw)
  let rom := hasInit && (← chance 40)
  let prof ← getProf
  if !(rom || prof.initRam) then initData := #[]
  let extra ← chance 30
  let strb := dw ≥ 8 && dw % 8 == 0 && (dw > 8 || (← getProf).strb8) && (← chance 45)
  return { name := s!"m{i}", kind, aw, dw, rom, initData, extra, strb }

/-- Build one random `HModule` (may be rejected by `checkModule`; see `genCheckedModule`). -/
def genModule (name : String) : RandM HModule := do
  let activeHigh ← chance 50
  let dom : ClockDomain :=
    { rstName := if activeHigh then "reset" else "rst_n", resetActiveHigh := activeHigh }
  let depthE := 3
  -- Inputs
  let nIn ← randRange 1 5
  let mut inputs : List PortDecl := []
  for i in [0:nIn] do
    inputs := inputs ++ [{ name := s!"in{i}", ty := ← randType }]
  -- Registers
  let nReg ← pick [0, 1, 2, 2, 3, 3, 4]
  let mut regs : List RegDecl := []
  for i in [0:nReg] do
    let ty ← randType
    let init ← randVal ty
    regs := regs ++ [{ name := s!"r{i}", ty, init }]
  -- Memories
  -- `combChain` needs at least two combLUTs.
  let chainMode := (← getProf).combChain && (← chance 70)
  let nMem ← if chainMode then pick [2, 2, 3] else pick [0, 0, 1, 1, 1, 2]
  let mut plans : List MemPlan := []
  for i in [0:nMem] do
    plans := plans ++ [← genMemPlan i (chainMode && i < 2)]
  for p in plans do
    if !p.rom then
      inputs := inputs ++ [{ name := s!"{p.name}_we", ty := .bit }]
  let rdNames (p : MemPlan) : Scope :=
    ((p.name ++ "_rdata", HType.bv p.dw) ::
      (if p.extra then [(s!"{p.name}_p1_rdata", HType.bv p.dw)] else []))
  let mut sc : Scope :=
    inputs.map (fun p => (p.name, p.ty)) ++ regs.map (fun r => (r.name, r.ty)) ++
      (plans.filter (·.kind == .syncBRAM)).flatMap rdNames
  -- Interleave wires and combLUT read ports so combLUT addresses may depend on wires and on
  -- other combLUT read data (combinational chains through LUTRAMs).
  let combPlans := plans.filter (·.kind == .combLUT)
  let nWire ← randRange 0 5
  let mut nodes : List (Option MemPlan) := List.replicate nWire none
  for p in combPlans do
    let pos ← randNat (nodes.length + 1)
    nodes := nodes.take pos ++ [some p] ++ nodes.drop pos
  let mut wires : List WireDecl := []
  let mut combRAddr : List (String × (Σ aw, HExpr (.bv aw)) × Option (Σ aw, HExpr (.bv aw))) := []
  let mut wi := 0
  -- Names whose value depends on a combLUT read port (excluded from combLUT addresses
  -- unless the `combChain` feature is enabled).
  let mut tainted : List String := []
  let chainOk := (← getProf).combChain
  for node in nodes do
    match node with
    | none =>
      let ty ← randType
      let e ← genExpr sc depthE ty
      wires := wires ++ [{ name := s!"w{wi}", ty, expr := e }]
      if e.freeRefs.any fun r => tainted.contains r.1 then
        tainted := tainted ++ [s!"w{wi}"]
      sc := sc ++ [(s!"w{wi}", ty)]
      wi := wi + 1
    | some p =>
      let asc := if chainOk then sc else sc.filter fun e => !tainted.contains e.1
      let chainSrc := (bvRefs sc).filter fun (n, _) => tainted.contains n
      let ra ← if chainOk && !chainSrc.isEmpty && (← chance 75) then do
          let (tn, tw) ← pick chainSrc
          pure (HExpr.bvXor (.bvZext (.ref (.bv tw) tn) p.aw) (← genExpr asc 1 (.bv p.aw)))
        else genExpr asc 2 (.bv p.aw)
      let ra2 ← if p.extra then some <$> genExpr asc 2 (.bv p.aw) else pure none
      tainted := tainted ++ (rdNames p).map (·.1)
      combRAddr := combRAddr ++ [(p.name, ⟨p.aw, ra⟩, ra2.map fun e => ⟨p.aw, e⟩)]
      sc := sc ++ rdNames p
  -- Memories (write ports / sync read ports see the full combinational scope)
  let mut mems : List MemDecl := []
  for p in plans.filter (·.kind == .syncBRAM) ++ combPlans do
    let rAddr ← match combRAddr.find? (·.1 == p.name) with
      | some (_, ⟨aw, e⟩, _) => if h : aw = p.aw then pure (h ▸ e) else genExpr sc 2 (.bv p.aw)
      | none => genExpr sc 2 (.bv p.aw)
    let rEn ← if p.kind == .syncBRAM && (← chance 40) then genExpr sc 2 .bit else pure (.litBit true)
    let wEn : HExpr .bit ←
      if p.rom then pure (.litBit false)
      else if ← chance 50 then pure (.ref .bit s!"{p.name}_we")
      else pure (.bAnd (.ref .bit s!"{p.name}_we") (← genExpr sc 2 .bit))
    let wAddr ← genExpr sc 2 (.bv p.aw)
    let wData ← genExpr sc 2 (.bv p.dw)
    let mut extraReads : List (MemReadPort p.aw) := []
    if p.extra then
      let ra2 ← match combRAddr.find? (·.1 == p.name) with
        | some (_, _, some ⟨aw, e⟩) => if h : aw = p.aw then pure (h ▸ e) else genExpr sc 2 (.bv p.aw)
        | _ => genExpr sc 2 (.bv p.aw)
      let re2 ← if p.kind == .syncBRAM && (← chance 40) then genExpr sc 2 .bit else pure (.litBit true)
      extraReads := [{ suffix := "p1", rAddr := ra2, rEn := re2 }]
    let wStrb ← if p.strb then some <$> genExpr sc 2 (.bv (max (p.dw / 8) 1)) else pure none
    mems := mems ++ [{ name := p.name, kind := p.kind, addrWidth := p.aw, dataWidth := p.dw,
                       rAddr, rEn, wEn, wAddr, wData, extraReads, wStrb,
                       initData := p.initData }]
  -- Guarded rules (several rules may target the same register: priority = last wins)
  let mut rules : List HRule := []
  if !regs.isEmpty then
    let nRules ← randRange 1 4
    for ri in [0:nRules] do
      let guard ← if ← chance 25 then pure (.litBit true) else genExpr sc depthE .bit
      let nUpd ← randRange 1 3
      let mut ups : List RegUpdate := []
      for _ in [0:nUpd] do
        let r := regs.getD (← randNat regs.length) { name := "r0", ty := .bit, init := false }
        match r.ty with
        | .vec n el =>
          if h : n > 0 then
            if (isPow2 n || (← getProf).nonPow2Idx) && (← chance 60) then
              let iw ← idxWidthFor n
              ups := ups ++ [.setVecElem r.name n iw h el (← genExpr sc 2 (.bv iw)) (← genExpr sc depthE el)]
            else
              ups := ups ++ [.setReg r.name r.ty (← genExpr sc depthE r.ty)]
          else
            ups := ups ++ [.setReg r.name r.ty (← genExpr sc depthE r.ty)]
        | ty => ups := ups ++ [.setReg r.name ty (← genExpr sc depthE ty)]
      rules := rules ++ [{ name := s!"rule{ri}", guard, updates := ups }]
  -- Outputs: random expressions plus mirrors of state / memory read data / wires
  let mut outputs : List OutAssign := []
  let nOut ← randRange 1 4
  for i in [0:nOut] do
    let ty ← randType
    outputs := outputs ++ [{ name := s!"o{i}", ty, expr := ← genExpr sc depthE ty }]
  for (nm, ty) in sc do
    let isIn := inputs.any (·.name == nm)
    if !isIn && (← chance 70) then
      outputs := outputs ++ [{ name := s!"o_{nm}", ty, expr := .ref ty nm }]
  -- Assertions
  let mut asserts : List HAssert := []
  if (activeHigh || (← getProf).lowRstAssert) && (← chance 30) then
    asserts := [{ name := "a0", cond := ← genExpr sc 2 .bit, msg := "random assertion" }]
  return { name, domain := dom, inputs, outputs, wires, regs, mems, rules, asserts }

/-- Generate a random module accepted by `checkModule` (retrying with fresh randomness). -/
def genCheckedModule (name : String) (seed : UInt64) (prof : Profile) : HModule × Nat := Id.run do
  let mut st : GenState := { rng := seed, prof }
  let mut rejected := 0
  for _ in [0:50] do
    let (m, st') := (genModule name).run st
    st := st'
    match LambdaHDL.Check.checkModule m with
    | .ok () => return (m, rejected)
    | .error _ => rejected := rejected + 1
  return ({ name, inputs := [{ name := "in0", ty := .bit }],
            outputs := [{ name := "o0", ty := .bit, expr := .ref .bit "in0" }] }, rejected)

end LambdaHDL.DiffTest
