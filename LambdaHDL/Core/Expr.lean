import LambdaHDL.Core.Type

/-!
# Strongly-Typed Deeply-Embedded Hardware Expressions (`LambdaHDL.Core.Expr`)

Every combinational hardware expression is a pure typed Lean GADT `HExpr t`
with:
- Zero `MetaM` scraping of `Lean.Expr`
- Total, transparent denotational semantics `HExpr.eval`
- First-class `Vec n` hardware arrays (`vecLit`, `vecGet`, `vecIdx`)
- Ergonomic Lean operator overloads (`+`, `-`, `*`, `&&&`, `|||`, `^^^`, `~~~`, `===`, `<<<`, `>>>`, `++`)
- Verified peephole optimizer `HExpr.opt` (proved sound unconditionally in `LambdaHDL.Proofs.Soundness`!)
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
  | _, .bvShl a sh     => (a.eval env) <<< (sh.eval env).toNat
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
scoped infixl:75 " <<< " => HExpr.bvShl
scoped infixl:75 " >>> " => HExpr.bvShr
scoped infixr:65 " ++ "  => HExpr.bvCat

abbrev bitRef (name : String) : HExpr .bit := .ref .bit name
abbrev bvRef (w : Nat) (name : String) : HExpr (.bv w) := .ref (.bv w) name
abbrev vecRef (n : Nat) (el : HType) (name : String) : HExpr (.vec n el) := .ref (.vec n el) name

/-- Priority multiplexer chain (`condList` checked first-match-wins, falling back to `defaultVal`). -/
def priorityMux {t : HType} (cases : List (HExpr .bit × HExpr t)) (defaultVal : HExpr t) : HExpr t :=
  cases.foldr (fun (c, v) acc => .mux c v acc) defaultVal

/-- 4-way multiplexer indexed by 2-bit selector. -/
def mux4 {t : HType} (sel : HExpr (.bv 2)) (x0 x1 x2 x3 : HExpr t) : HExpr t :=
  .mux (sel === .litBV (0#2)) x0
    (.mux (sel === .litBV (1#2)) x1
      (.mux (sel === .litBV (2#2)) x2 x3))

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

/-- Extract a constant bitvector literal if present. -/
def asLitBV? : {w : Nat} → HExpr (.bv w) → Option (BitVec w)
  | _, .litBV v => some v
  | _, _        => none

/-- Verified peephole combinator for bitvector ADD. -/
def optBvAdd {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x + y)
  | _, _           => .bvAdd a b

/-- Verified peephole combinator for bitvector SUB. -/
def optBvSub {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x - y)
  | _, _           => .bvSub a b

/-- Verified peephole combinator for bitvector MUL. -/
def optBvMul {w : Nat} (a b : HExpr (.bv w)) : HExpr (.bv w) :=
  match a.asLitBV?, b.asLitBV? with
  | some x, some y => .litBV (x * y)
  | _, _           => .bvMul a b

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

/-- Verified peephole optimizer on `HExpr`:
    constant folding, double negation elimination, Boolean identities,
    dead-mux pruning, and static vector projection `vecGet (vecLit f) i → f i`. -/
def opt : {t : HType} → HExpr t → HExpr t
  | _, .litBit b       => .litBit b
  | _, .litBV v        => .litBV v
  | t, .ref _ n        => .ref t n
  | _, .bNot a         => optBNot a.opt
  | _, .bAnd a b       => optBAnd a.opt b.opt
  | _, .bOr a b        => optBOr a.opt b.opt
  | _, .bXor a b       => .bXor a.opt b.opt
  | _, .bvAdd a b      => optBvAdd a.opt b.opt
  | _, .bvSub a b      => optBvSub a.opt b.opt
  | _, .bvMul a b      => optBvMul a.opt b.opt
  | _, .bvAnd a b      => .bvAnd a.opt b.opt
  | _, .bvOr a b       => .bvOr a.opt b.opt
  | _, .bvXor a b      => .bvXor a.opt b.opt
  | _, .bvNot a        => .bvNot a.opt
  | _, .bvShl a sh     => .bvShl a.opt sh.opt
  | _, .bvShr a sh     => .bvShr a.opt sh.opt
  | _, .bvAshr a sh    => .bvAshr a.opt sh.opt
  | _, .bvEq a b       => .bvEq a.opt b.opt
  | _, .bvUlt a b      => .bvUlt a.opt b.opt
  | _, .bvSlt a b      => .bvSlt a.opt b.opt
  | _, .bvSlice a lo l => .bvSlice a.opt lo l
  | _, .bvCat hi lo    => .bvCat hi.opt lo.opt
  | _, .bvZext a ow    => .bvZext a.opt ow
  | _, .bvSext a ow    => .bvSext a.opt ow
  | _, .mux c tV fV    => optMux c.opt tV.opt fV.opt
  | _, .vecLit elems   => .vecLit (fun i => (elems i).opt)
  | _, .vecGet v i     => optVecGet v.opt i
  | _, .vecIdx hn v ix => .vecIdx hn v.opt ix.opt

end HExpr
end LambdaHDL
