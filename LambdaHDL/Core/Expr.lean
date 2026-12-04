import LambdaHDL.Core.Type

/-!
# Strongly-Typed Deeply-Embedded Hardware Expressions (`LambdaHDL.Core.Expr`)

Every combinational hardware expression is a pure typed Lean GADT `HExpr t`
with:
- Zero `MetaM` scraping of `Lean.Expr`
- Total, transparent denotational semantics `HExpr.eval`
- First-class `Vec n` hardware arrays (`vecLit`, `vecGet`, `vecIdx`)
- Ergonomic Lean operator overloads (`+`, `-`, `*`, `&&&`, `|||`, `^^^`, `~~~`, `===`, `=/=`, `<<<`, `>>>`, `++`)
- Verified algebraic + constant-folding peephole optimizer `HExpr.opt`
  (proved sound unconditionally in `LambdaHDL.Proofs.Soundness`!)
-/

namespace LambdaHDL

/-- Runtime hardware environment mapping named ports, registers, wires, and memory outputs to values. -/
structure HEnv where
  bits : String → Bool
  bvs  : (w : Nat) → String → BitVec w
  vecs : (n : Nat) → (el : HType) → String → (Fin n → el.denote)

namespace HEnv

def empty : HEnv :=
  { bits := fun _ => false
    bvs  := fun w _ => BitVec.ofNat w 0
    vecs := fun _ el _ => fun _ => el.zero }

def lookup (env : HEnv) : (t : HType) → String → t.denote
  | .bit,      name => env.bits name
  | .bv w,     name => env.bvs w name
  | .vec n el, name => env.vecs n el name

def setBit (env : HEnv) (name : String) (v : Bool) : HEnv :=
  { env with bits := fun k => if k == name then v else env.bits k }

def setBV (env : HEnv) {w : Nat} (name : String) (v : BitVec w) : HEnv :=
  { env with bvs := fun w' k =>
      if h : w' = w then
        if k == name then h ▸ v else env.bvs w' k
      else env.bvs w' k }

def setVec (env : HEnv) {n : Nat} {el : HType} (name : String) (v : Fin n → el.denote) : HEnv :=
  { env with vecs := fun n' el' k =>
      if hn : n' = n then
        if hel : el' = el then
          if k == name then hn ▸ hel ▸ v else env.vecs n' el' k
        else env.vecs n' el' k
      else env.vecs n' el' k }

def setVal (env : HEnv) : {t : HType} → String → t.denote → HEnv
  | .bit,      name, v => env.setBit name v
  | .bv _,     name, v => env.setBV name v
  | .vec _ _,  name, v => env.setVec name v

end HEnv

/-- Left shift that is cheap for HUGE shift amounts (`x <<< n` materializes `x.toNat * 2^n`
    before truncation, which is infeasible for e.g. `n = 2^35`). Bit-exact: `bvShlSat_eq`. -/
def bvShlSat {w : Nat} (x : BitVec w) (n : Nat) : BitVec w := if n < w then x <<< n else 0#w

theorem bvShlSat_eq {w : Nat} (x : BitVec w) (n : Nat) : bvShlSat x n = x <<< n := by
  unfold bvShlSat
  split
  · rfl
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.zero_mod]
    have hle : w ≤ n := Nat.le_of_not_lt h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.pow_add, Nat.mul_comm (2 ^ w) (2 ^ k), ← Nat.mul_assoc, Nat.mul_mod_left]

/-- Kernel-definitional left shift (`x <<< n`), compiled to `bvShlSat` via `@[csimp]` so
    downstream `rfl` proofs keep working AND huge runtime shifts execute in O(1). -/
def bvShlExact {w : Nat} (x : BitVec w) (n : Nat) : BitVec w := x <<< n

@[csimp] theorem bvShlExact_eq_bvShlSat : @bvShlExact = @bvShlSat := by
  funext w x n; exact (bvShlSat_eq x n).symm

/-- `BitVec.extractLsb'` without computing `2 ^ len` as a big number (`x % 2 ^ len` becomes
    `x % (1 <<< len)`, which stays a machine word for small widths). Compiled in place of
    `BitVec.extractLsb'` via `@[csimp]`; bit-exact by `extractLsb'_eq_fast`. -/
def extractLsbFast' {n : Nat} (start len : Nat) (x : BitVec n) : BitVec len :=
  if h : n ≤ start + len then
    BitVec.ofFin ⟨x.toNat >>> start, extractLsb_lt x h⟩
  else
    BitVec.ofFin ⟨(x.toNat >>> start) % (1 <<< len), by
      rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos len)⟩
where
  extractLsb_lt {n start len : Nat} (x : BitVec n) (h : n ≤ start + len) :
      x.toNat >>> start < 2 ^ len := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos start), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))

@[csimp] theorem extractLsb'_eq_fast : @BitVec.extractLsb' = @extractLsbFast' := by
  funext n start len x
  apply BitVec.eq_of_toNat_eq
  unfold extractLsbFast'
  split
  · rename_i h
    simp [BitVec.extractLsb', Nat.mod_eq_of_lt (extractLsbFast'.extractLsb_lt x h)]
  · simp [BitVec.extractLsb', Nat.one_shiftLeft]

/-- Strongly-typed combinational hardware expression GADT. -/
inductive HExpr : HType → Type where
  | litBit  (b : Bool) : HExpr .bit
  | litBV   {w : Nat} (v : BitVec w) : HExpr (.bv w)
  | ref     (t : HType) (name : String) : HExpr t
  -- Boolean ops
  | bNot    (a : HExpr .bit) : HExpr .bit
  | bAnd    (a b : HExpr .bit) : HExpr .bit
  | bOr     (a b : HExpr .bit) : HExpr .bit
  | bXor    (a b : HExpr .bit) : HExpr .bit
  -- Bitvector ops
  | bvAdd   {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w)
  | bvSub   {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w)
  | bvMul   {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w)
  | bvAnd   {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w)
  | bvOr    {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w)
  | bvXor   {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w)
  | bvNot   {w : Nat} (a : HExpr (.bv w)) : HExpr (.bv w)
  | bvShl   {w sw : Nat} (a : HExpr (.bv w)) (sh : HExpr (.bv sw)) : HExpr (.bv w)
  | bvShr   {w sw : Nat} (a : HExpr (.bv w)) (sh : HExpr (.bv sw)) : HExpr (.bv w)
  | bvAshr  {w sw : Nat} (a : HExpr (.bv w)) (sh : HExpr (.bv sw)) : HExpr (.bv w)
  -- Comparisons
  | bvEq    {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit
  | bvUlt   {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit
  | bvSlt   {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit
  -- Bit manipulation
  | bvSlice {w : Nat} (a : HExpr (.bv w)) (lo len : Nat) : HExpr (.bv len)
  | bvCat   {w1 w2 : Nat} (hi : HExpr (.bv w1)) (lo : HExpr (.bv w2)) : HExpr (.bv (w1 + w2))
  | bvZext  {w : Nat} (a : HExpr (.bv w)) (outW : Nat) : HExpr (.bv outW)
  | bvSext  {w : Nat} (a : HExpr (.bv w)) (outW : Nat) : HExpr (.bv outW)
  -- Polymorphic Mux (works over `bit`, `bv w`, AND `vec n el`!)
  | mux     {t : HType} (cond : HExpr .bit) (tVal fVal : HExpr t) : HExpr t
  -- First-class Hardware Vectors (`Vec n`)
  | vecLit  {n : Nat} {el : HType} (elems : Fin n → HExpr el) : HExpr (.vec n el)
  | vecGet  {n : Nat} {el : HType} (v : HExpr (.vec n el)) (idx : Fin n) : HExpr el
  | vecIdx  {n idxW : Nat} {el : HType} (hn : n > 0) (v : HExpr (.vec n el)) (idx : HExpr (.bv idxW)) : HExpr el

namespace HExpr

/-- Exact, total, kernel-transparent denotational semantics of `HExpr`. -/
def eval (env : HEnv) : {t : HType} → HExpr t → t.denote
  | _, .litBit b       => b
  | _, .litBV v        => v
  | t, .ref _ name     => env.lookup t name
  | _, .bNot a         => !(a.eval env)
  | _, .bAnd a b       => (a.eval env) && (b.eval env)
  | _, .bOr  a b       => (a.eval env) || (b.eval env)
  | _, .bXor a b       => (a.eval env) != (b.eval env)
  | _, .bvAdd a b      => (a.eval env) + (b.eval env)
  | _, .bvSub a b      => (a.eval env) - (b.eval env)
  | _, .bvMul a b      => (a.eval env) * (b.eval env)
  | _, .bvAnd a b      => (a.eval env) &&& (b.eval env)
  | _, .bvOr  a b      => (a.eval env) ||| (b.eval env)
  | _, .bvXor a b      => (a.eval env) ^^^ (b.eval env)
  | _, .bvNot a        => ~~~(a.eval env)
  | _, .bvShl a sh     => bvShlExact (a.eval env) (sh.eval env).toNat
  | _, .bvShr a sh     => (a.eval env) >>> (sh.eval env).toNat
  | _, .bvAshr a sh    => BitVec.sshiftRight (a.eval env) (sh.eval env).toNat
  | _, .bvEq  a b      => (a.eval env) == (b.eval env)
  | _, .bvUlt a b      => BitVec.ult (a.eval env) (b.eval env)
  | _, .bvSlt a b      => BitVec.slt (a.eval env) (b.eval env)
  | _, .bvSlice a lo l => BitVec.extractLsb' lo l (a.eval env)
  | _, .bvCat hi lo    => (hi.eval env) ++ (lo.eval env)
  | _, .bvZext a outW  => BitVec.zeroExtend outW (a.eval env)
  | _, .bvSext a outW  => BitVec.signExtend outW (a.eval env)
  | _, .mux c tV fV    => if c.eval env then tV.eval env else fV.eval env
  | _, .vecLit elems   => fun i => (elems i).eval env
  | _, .vecGet v i     => (v.eval env) i
  | _, .vecIdx hn v ix => (v.eval env) ⟨(ix.eval env).toNat % _, Nat.mod_lt _ hn⟩

/-- Collect all `(name, HType)` references appearing inside an `HExpr` (for static checking). -/
def freeRefs : {t : HType} → HExpr t → List (String × HType)
  | _, .litBit _       => []
  | _, .litBV _        => []
  | t, .ref _ name     => [(name, t)]
  | _, .bNot a         => a.freeRefs
  | _, .bAnd a b       => a.freeRefs ++ b.freeRefs
  | _, .bOr  a b       => a.freeRefs ++ b.freeRefs
  | _, .bXor a b       => a.freeRefs ++ b.freeRefs
  | _, .bvAdd a b      => a.freeRefs ++ b.freeRefs
  | _, .bvSub a b      => a.freeRefs ++ b.freeRefs
  | _, .bvMul a b      => a.freeRefs ++ b.freeRefs
  | _, .bvAnd a b      => a.freeRefs ++ b.freeRefs
  | _, .bvOr  a b      => a.freeRefs ++ b.freeRefs
  | _, .bvXor a b      => a.freeRefs ++ b.freeRefs
  | _, .bvNot a        => a.freeRefs
  | _, .bvShl a sh     => a.freeRefs ++ sh.freeRefs
  | _, .bvShr a sh     => a.freeRefs ++ sh.freeRefs
  | _, .bvAshr a sh    => a.freeRefs ++ sh.freeRefs
  | _, .bvEq  a b      => a.freeRefs ++ b.freeRefs
  | _, .bvUlt a b      => a.freeRefs ++ b.freeRefs
  | _, .bvSlt a b      => a.freeRefs ++ b.freeRefs
  | _, .bvSlice a _ _  => a.freeRefs
  | _, .bvCat hi lo    => hi.freeRefs ++ lo.freeRefs
  | _, .bvZext a _     => a.freeRefs
  | _, .bvSext a _     => a.freeRefs
  | _, .mux c tV fV    => c.freeRefs ++ tV.freeRefs ++ fV.freeRefs
  | _, .vecLit (n := n) elems => (List.finRange n).flatMap fun i => (elems i).freeRefs
  | _, .vecGet v _     => v.freeRefs
  | _, .vecIdx _ v ix  => v.freeRefs ++ ix.freeRefs

-- Ergonomic DSL operators
instance {w : Nat} : Add (HExpr (.bv w)) := ⟨.bvAdd⟩
instance {w : Nat} : Sub (HExpr (.bv w)) := ⟨.bvSub⟩
instance {w : Nat} : Mul (HExpr (.bv w)) := ⟨.bvMul⟩
instance {w : Nat} : AndOp (HExpr (.bv w)) := ⟨.bvAnd⟩
instance {w : Nat} : OrOp (HExpr (.bv w)) := ⟨.bvOr⟩
instance {w : Nat} : XorOp (HExpr (.bv w)) := ⟨.bvXor⟩
instance {w : Nat} : Complement (HExpr (.bv w)) := ⟨.bvNot⟩
instance : AndOp (HExpr .bit) := ⟨.bAnd⟩
instance : OrOp (HExpr .bit) := ⟨.bOr⟩
instance : XorOp (HExpr .bit) := ⟨.bXor⟩
instance : Complement (HExpr .bit) := ⟨.bNot⟩

scoped infix:50 " === " => HExpr.bvEq
scoped infix:50 " =/= " => fun a b => HExpr.bNot (HExpr.bvEq a b)
scoped infixl:75 " <<< " => HExpr.bvShl
scoped infixl:75 " >>> " => HExpr.bvShr
scoped infixr:65 " ++ "  => HExpr.bvCat

abbrev bitRef (name : String) : HExpr .bit := .ref .bit name
abbrev bvRef (w : Nat) (name : String) : HExpr (.bv w) := .ref (.bv w) name
abbrev vecRef (n : Nat) (el : HType) (name : String) : HExpr (.vec n el) := .ref (.vec n el) name

/-- Derived bitvector comparisons & helpers. -/
def bvNeq {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit := .bNot (.bvEq a b)
def bvUle {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit := .bNot (.bvUlt b a)
def bvUge {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit := .bNot (.bvUlt a b)
def bvSle {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit := .bNot (.bvSlt b a)
def bvRedOr {w : Nat} (a : HExpr (.bv w)) : HExpr .bit := .bNot (.bvEq a (.litBV (BitVec.ofNat w 0)))
def bvBit {w : Nat} (a : HExpr (.bv w)) (i : Nat) : HExpr .bit := .bvEq (.bvSlice a i 1) (.litBV (1#1))
def bitToBV1 (b : HExpr .bit) : HExpr (.bv 1) := .mux b (.litBV (1#1)) (.litBV (0#1))

/-- Priority multiplexer chain (`cases` checked first-match-wins, falling back to `defaultVal`). -/
def priorityMux {t : HType} (cases : List (HExpr .bit × HExpr t)) (defaultVal : HExpr t) : HExpr t :=
  cases.foldr (fun (c, v) acc => .mux c v acc) defaultVal

/-- Select from a dense table with a balanced tree of binary muxes. Bit zero is the
    least significant address bit. A width-zero table returns its single entry.
    Construction emits one leaf per address, so use this for small selectors. -/
def indexedMux {t : HType} : {w : Nat} → HExpr (.bv w) → (BitVec w → HExpr t) → HExpr t
  | 0, _, entry => entry 0#0
  | w + 1, sel, entry =>
    let low := bvSlice sel 0 w
    mux (bvBit sel w)
      (indexedMux low (fun i => entry (i.cons true)))
      (indexedMux low (fun i => entry (i.cons false)))

/-- Evaluating the generated circuit selects exactly the indexed table entry. -/
theorem eval_indexedMux {t : HType} (env : HEnv) {w : Nat} (sel : HExpr (.bv w))
    (entry : BitVec w → HExpr t) :
    (indexedMux sel entry).eval env = (entry (sel.eval env)).eval env := by
  induction w with
  | zero => rw [indexedMux, Subsingleton.elim (sel.eval env) 0#0]
  | succ w ih =>
    simp only [indexedMux, HExpr.bvBit, eval, ih]
    generalize hx : sel.eval env = x
    have high (x : BitVec (w + 1)) : x.extractLsb' w 1 = BitVec.ofBool x.msb := by
      ext i hi
      have : i = 0 := by omega
      subst i
      simp [BitVec.getElem_extractLsb', BitVec.msb_eq_getLsbD_last]
    rw [high, ← BitVec.setWidth_eq_extractLsb' (by omega)]
    have reconstruct := BitVec.cons_msb_setWidth x
    cases h : x.msb <;> simp_all

/-- 4-way multiplexer indexed by a 2-bit selector. -/
def mux4 {t : HType} (sel : HExpr (.bv 2)) (x0 x1 x2 x3 : HExpr t) : HExpr t :=
  indexedMux sel fun i => match i.toNat with
    | 0 => x0
    | 1 => x1
    | 2 => x2
    | _ => x3

/-! ## Verified Peephole & Algebraic Optimizer (`HExpr.opt`) -/

/-- Verified peephole combinator for Boolean NOT. -/
def optBNot : HExpr .bit → HExpr .bit
  | .litBit b => .litBit (!b)
  | .bNot x   => x
  | a         => .bNot a

/-- Verified peephole combinator for Boolean AND. -/
def optBAnd (a b : HExpr .bit) : HExpr .bit :=
  match a with
  | .litBit true  => b
  | .litBit false => .litBit false
  | _ =>
    match b with
    | .litBit true  => a
    | .litBit false => .litBit false
    | _             => .bAnd a b

/-- Verified peephole combinator for Boolean OR. -/
def optBOr (a b : HExpr .bit) : HExpr .bit :=
  match a with
  | .litBit true  => .litBit true
  | .litBit false => b
  | _ =>
    match b with
    | .litBit true  => .litBit true
    | .litBit false => a
    | _             => .bOr a b

/-- Verified peephole combinator for Boolean XOR. -/
def optBXor (a b : HExpr .bit) : HExpr .bit :=
  match a with
  | .litBit false => b
  | .litBit true  => optBNot b
  | _ =>
    match b with
    | .litBit false => a
    | .litBit true  => optBNot a
    | _             => .bXor a b

/-- Extract a constant bitvector literal if present. -/
def asLitBV? : {w : Nat} → HExpr (.bv w) → Option (BitVec w)
  | _, .litBV v => some v
  | _, _        => none

/-- Verified peephole + algebraic identity combinator for bitvector ADD (`x+0=x`, `0+x=x`, const fold). -/
def optBvAdd {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x + y)
  | some x, none   => if x == BitVec.ofNat w 0 then b else .bvAdd a b
  | none,   some y => if y == BitVec.ofNat w 0 then a else .bvAdd a b
  | none,   none   => .bvAdd a b

/-- Verified peephole + algebraic identity combinator for bitvector SUB (`x-0=x`, const fold). -/
def optBvSub {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x - y)
  | _,      some y => if y == BitVec.ofNat w 0 then a else .bvSub a b
  | _,      none   => .bvSub a b

/-- Verified peephole + algebraic identity combinator for bitvector MUL (`x*0=0`, `x*1=x`, const fold). -/
def optBvMul {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x * y)
  | some x, none   =>
    if x == BitVec.ofNat w 0 then .litBV (BitVec.ofNat w 0)
    else if x == BitVec.ofNat w 1 then b
    else .bvMul a b
  | none, some y   =>
    if y == BitVec.ofNat w 0 then .litBV (BitVec.ofNat w 0)
    else if y == BitVec.ofNat w 1 then a
    else .bvMul a b
  | none, none     => .bvMul a b

/-- Verified peephole combinator for bitvector AND (`x&0=0`, const fold). -/
def optBvAnd {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x &&& y)
  | some x, none   => if x == BitVec.ofNat w 0 then .litBV (BitVec.ofNat w 0) else .bvAnd a b
  | none,   some y => if y == BitVec.ofNat w 0 then .litBV (BitVec.ofNat w 0) else .bvAnd a b
  | none,   none   => .bvAnd a b

/-- Verified peephole combinator for bitvector OR (`x|0=x`, const fold). -/
def optBvOr {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x ||| y)
  | some x, none   => if x == BitVec.ofNat w 0 then b else .bvOr a b
  | none,   some y => if y == BitVec.ofNat w 0 then a else .bvOr a b
  | none,   none   => .bvOr a b

/-- Verified peephole combinator for bitvector XOR (`x^0=x`, const fold). -/
def optBvXor {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x ^^^ y)
  | some x, none   => if x == BitVec.ofNat w 0 then b else .bvXor a b
  | none,   some y => if y == BitVec.ofNat w 0 then a else .bvXor a b
  | none,   none   => .bvXor a b

/-- Verified peephole combinator for bitvector EQ (const fold). -/
def optBvEq {w : Nat} (a b : HExpr (.bv w)) : HExpr .bit :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBit (x == y)
  | _,      _      => .bvEq a b

/-- Verified peephole combinator for bitvector SLICE (const fold). -/
def optBvSlice {w : Nat} (a : HExpr (.bv w)) (lo len : Nat) : HExpr (.bv len) :=
  match a.asLitBV? with
  | some x => .litBV (BitVec.extractLsb' lo len x)
  | none   => .bvSlice a lo len

/-- Verified peephole combinator for bitvector ZEXT (const fold). -/
def optBvZext {w : Nat} (a : HExpr (.bv w)) (outW : Nat) : HExpr (.bv outW) :=
  match a.asLitBV? with
  | some x => .litBV (BitVec.zeroExtend outW x)
  | none   => .bvZext a outW

/-- Verified peephole combinator for bitvector SEXT (const fold). -/
def optBvSext {w : Nat} (a : HExpr (.bv w)) (outW : Nat) : HExpr (.bv outW) :=
  match a.asLitBV? with
  | some x => .litBV (BitVec.signExtend outW x)
  | none   => .bvSext a outW

/-- Verified peephole combinator for polymorphic MUX. -/
def optMux {t : HType} (c : HExpr .bit) (tV fV : HExpr t) : HExpr t :=
  match c with
  | .litBit true  => tV
  | .litBit false => fV
  | _             => .mux c tV fV

/-- Verified peephole combinator for static vector projection. -/
def optVecGet {n : Nat} {el : HType} (v : HExpr (.vec n el)) (i : Fin n) : HExpr el :=
  match v with
  | .vecLit elems => elems i
  | _             => .vecGet v i

/-- Verified peephole + algebraic optimizer on `HExpr`:
    constant folding, double negation elimination, Boolean & BitVec algebraic identities
    (`+0`, `-0`, `*0`, `*1`, `&0`, `|0`, `^0`), dead-mux pruning, and static vector projection. -/
def opt : {t : HType} → HExpr t → HExpr t
  | _, .litBit b       => .litBit b
  | _, .litBV v        => .litBV v
  | t, .ref _ n        => .ref t n
  | _, .bNot a         => optBNot a.opt
  | _, .bAnd a b       => optBAnd a.opt b.opt
  | _, .bOr a b        => optBOr a.opt b.opt
  | _, .bXor a b       => optBXor a.opt b.opt
  | _, .bvAdd a b      => optBvAdd a.opt b.opt
  | _, .bvSub a b      => optBvSub a.opt b.opt
  | _, .bvMul a b      => optBvMul a.opt b.opt
  | _, .bvAnd a b      => optBvAnd a.opt b.opt
  | _, .bvOr a b       => optBvOr a.opt b.opt
  | _, .bvXor a b      => optBvXor a.opt b.opt
  | _, .bvNot a        => .bvNot a.opt
  | _, .bvShl a sh     => .bvShl a.opt sh.opt
  | _, .bvShr a sh     => .bvShr a.opt sh.opt
  | _, .bvAshr a sh    => .bvAshr a.opt sh.opt
  | _, .bvEq a b       => optBvEq a.opt b.opt
  | _, .bvUlt a b      => .bvUlt a.opt b.opt
  | _, .bvSlt a b      => .bvSlt a.opt b.opt
  | _, .bvSlice a lo l => optBvSlice a.opt lo l
  | _, .bvCat hi lo    => .bvCat hi.opt lo.opt
  | _, .bvZext a ow    => optBvZext a.opt ow
  | _, .bvSext a ow    => optBvSext a.opt ow
  | _, .mux c tV fV    => optMux c.opt tV.opt fV.opt
  | _, .vecLit elems   => .vecLit (fun i => (elems i).opt)
  | _, .vecGet v i     => optVecGet v.opt i
  | _, .vecIdx hn v ix => .vecIdx hn v.opt ix.opt

end HExpr
end LambdaHDL
