import Std.Data.HashMap
import LambdaHDL.Core.Expr

/-!
# Settling and Environment Caching Helpers (`LambdaHDL.Core.Settle`)

Generic, fully proved building blocks for the compiled implementation of `stepModule`
(`stepModuleFast`, see `LambdaHDL.Core.Module`):

- `AgreeOff W e1 e2` / `agreeOn W e1 e2`: agreement outside / on a finite list of typed slots.
  If a function writes only slots in `W` and its result agrees with its input on `W`, its input
  is a fixpoint (`eq_of_agreeOn`).
- `settleRounds`: iterate a settling round with early exit at the first fixpoint;
  `settleRounds_eq` proves it equal to the fixed-count `Nat.repeat` iteration.
- `FEnv`: a hash-map-backed environment with an `HEnv` fallback. `FEnv.view` turns it back into an
  `HEnv`; `FEnv.view_set` shows that inserting into the map is the same as `HEnv.setVal`, so a
  fold over `FEnv` computes the same environment as the closure-based fold, with constant-time
  lookups instead of walking a chain of closures.
-/

namespace LambdaHDL.Settle

/-! ## Agreement on typed slots -/

/-- Boolean equality on hardware values (pointwise on vectors). -/
def valBEq : (t : HType) → t.denote → t.denote → Bool
  | .bit, a, b => a == b
  | .bv _, a, b => a == b
  | .vec n el, a, b => (List.finRange n).all fun i => valBEq el (a i) (b i)

theorem valBEq_eq : ∀ (t : HType) (a b : t.denote), valBEq t a b = true → a = b
  | .bit, a, b, h => by simpa [valBEq] using h
  | .bv _, a, b, h => by simpa [valBEq] using h
  | .vec n el, a, b, h => by
    funext i
    simp only [valBEq, List.all_eq_true] at h
    exact valBEq_eq el _ _ (h i (List.mem_finRange i))

/-- `e1` and `e2` hold equal values on every slot of `W`. -/
def agreeOn (W : List (String × HType)) (e1 e2 : HEnv) : Bool :=
  W.all fun p => valBEq p.2 (e1.lookup p.2 p.1) (e2.lookup p.2 p.1)

/-- `e1` and `e2` hold equal values on every slot outside `W`. -/
def AgreeOff (W : List (String × HType)) (e1 e2 : HEnv) : Prop :=
  ∀ t nm, (nm, t) ∉ W → e1.lookup t nm = e2.lookup t nm

theorem henv_ext {e1 e2 : HEnv} (h : ∀ t nm, e1.lookup t nm = e2.lookup t nm) : e1 = e2 := by
  cases e1 with
  | mk b1 v1 c1 =>
  cases e2 with
  | mk b2 v2 c2 =>
  have hb : b1 = b2 := funext fun nm => h .bit nm
  have hv : v1 = v2 := funext fun w => funext fun nm => h (.bv w) nm
  have hc : c1 = c2 := funext fun n => funext fun el => funext fun nm => h (.vec n el) nm
  subst hb hv hc
  rfl

theorem eq_of_agreeOn {W : List (String × HType)} {e1 e2 : HEnv}
    (hOff : AgreeOff W e1 e2) (hOn : agreeOn W e1 e2 = true) : e1 = e2 := by
  apply henv_ext
  intro t nm
  by_cases hm : (nm, t) ∈ W
  · simp only [agreeOn, List.all_eq_true] at hOn
    exact valBEq_eq _ _ _ (hOn _ hm)
  · exact hOff t nm hm

theorem AgreeOff.refl (W : List (String × HType)) (e : HEnv) : AgreeOff W e e :=
  fun _ _ _ => rfl

theorem AgreeOff.trans {W : List (String × HType)} {e1 e2 e3 : HEnv}
    (h12 : AgreeOff W e1 e2) (h23 : AgreeOff W e2 e3) : AgreeOff W e1 e3 :=
  fun t nm h => (h12 t nm h).trans (h23 t nm h)

theorem lookup_setVal_other (env : HEnv) {t t' : HType} (nm nm' : String) (v : t.denote)
    (hne : (nm', t') ≠ (nm, t)) : (env.setVal (t := t) nm v).lookup t' nm' = env.lookup t' nm' := by
  cases t <;> cases t' <;>
    simp only [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec] <;>
    (try split) <;> (try split) <;> (try split) <;>
    first
    | rfl
    | (rename_i hk; simp only [beq_iff_eq] at hk; subst hk
       first | exact absurd rfl hne | (subst_vars; exact absurd rfl hne))
    | (subst_vars; simp_all)

theorem lookup_setVal_same (env : HEnv) {t : HType} (nm : String) (v : t.denote) :
    (env.setVal (t := t) nm v).lookup t nm = v := by
  cases t <;> simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec]

theorem setVal_lookup_self (env : HEnv) (t : HType) (nm : String) :
    env.setVal (t := t) nm (env.lookup t nm) = env := by
  apply henv_ext
  intro t' nm'
  by_cases h : (nm', t') = (nm, t)
  · cases h; exact lookup_setVal_same env nm _
  · exact lookup_setVal_other env nm nm' _ h

theorem AgreeOff.setVal {W : List (String × HType)} (e : HEnv) {t : HType} (nm : String)
    (v : t.denote) (hm : (nm, t) ∈ W) : AgreeOff W e (e.setVal (t := t) nm v) := by
  intro t' nm' hOut
  refine (lookup_setVal_other e nm nm' v ?_).symm
  intro heq; rw [heq] at hOut; exact hOut hm

theorem AgreeOff.foldl {β : Type} {W : List (String × HType)} (f : HEnv → β → HEnv) :
    ∀ (l : List β), (∀ x ∈ l, ∀ e, AgreeOff W e (f e x)) → ∀ e, AgreeOff W e (l.foldl f e)
  | [], _, e => AgreeOff.refl W e
  | x :: xs, h, e =>
    (h x List.mem_cons_self e).trans
      (AgreeOff.foldl f xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) (f e x))

theorem AgreeOff.foldl_snd {α β : Type} {W : List (String × HType)} (f : α × HEnv → β → α × HEnv) :
    ∀ (l : List β), (∀ x ∈ l, ∀ a e, AgreeOff W e (f (a, e) x).2) →
      ∀ a e, AgreeOff W e (l.foldl f (a, e)).2
  | [], _, _, e => AgreeOff.refl W e
  | x :: xs, h, a, e =>
    (h x List.mem_cons_self a e).trans
      (AgreeOff.foldl_snd f xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) (f (a, e) x).1 (f (a, e) x).2)

/-! ## Early-exit settling -/

/-- Run up to `n` settling rounds, stopping as soon as a round leaves the slots `W` unchanged,
    then return the result of one more (final) round. -/
def settleRounds {α : Type} (C : HEnv → α × HEnv) (W : List (String × HType)) :
    Nat → HEnv → α × HEnv
  | 0, e => C e
  | n + 1, e =>
    let r := C e
    if agreeOn W e r.2 then r else settleRounds C W n r.2

theorem repeat_fix {α : Type} (f : α → α) (a : α) (h : f a = a) : ∀ n, Nat.repeat f n a = a
  | 0 => rfl
  | n + 1 => by simp only [Nat.repeat, repeat_fix f a h n, h]

theorem repeat_succ' {α : Type} (f : α → α) : ∀ (n : Nat) (a : α),
    Nat.repeat f (n + 1) a = Nat.repeat f n (f a)
  | 0, _ => rfl
  | n + 1, a => by
    show f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a))
    rw [repeat_succ' f n a]

/-- Early exit is exact whenever every round only writes slots in `W`. -/
theorem settleRounds_eq {α : Type} (C : HEnv → α × HEnv) (W : List (String × HType))
    (hC : ∀ e, AgreeOff W e (C e).2) :
    ∀ n e, settleRounds C W n e = C (Nat.repeat (fun e => (C e).2) n e)
  | 0, _ => rfl
  | n + 1, e => by
    simp only [settleRounds]
    split
    · rename_i hOn
      have hfix : (C e).2 = e := (eq_of_agreeOn (hC e) hOn).symm
      rw [repeat_fix (fun e => (C e).2) e hfix]
    · rw [settleRounds_eq C W hC n, repeat_succ']

/-! ## Hash-map-backed environments -/

/-- An environment stored as a hash map of typed slots over a fallback `HEnv`. -/
structure FEnv where
  /-- Typed values by name (a list, since one name may hold values of several types). -/
  map  : Std.HashMap String (List (Σ t : HType, t.denote))
  base : HEnv

namespace FEnv

/-- Find the value of type `t` in a per-name entry list (falling back to `base`). -/
def getIn (base : HEnv) (nm : String) (t : HType) : List (Σ t : HType, t.denote) → t.denote
  | [] => base.lookup t nm
  | ⟨t', v⟩ :: rest => if h : t' = t then h ▸ v else getIn base nm t rest

theorem getIn_filter (base : HEnv) (nm : String) {t t' : HType} (hne : t' ≠ t) :
    ∀ l : List (Σ t : HType, t.denote),
      getIn base nm t' (l.filter fun e => e.1 != t) = getIn base nm t' l
  | [] => rfl
  | ⟨t0, v0⟩ :: rest => by
    by_cases h0 : t0 = t
    · subst h0
      have : t0 ≠ t' := fun h => hne h.symm
      simp [List.filter, getIn, this, getIn_filter base nm hne rest]
    · have hb : ((⟨t0, v0⟩ : Σ t : HType, t.denote).1 != t) = true := by simp [h0]
      rw [List.filter_cons_of_pos (p := fun e : (Σ t : HType, t.denote) => e.1 != t) hb]
      simp only [getIn]
      split
      · rfl
      · exact getIn_filter base nm hne rest

/-- Read a typed slot (map first, then the fallback environment). -/
def get (fe : FEnv) (t : HType) (nm : String) : t.denote :=
  getIn fe.base nm t (fe.map.getD nm [])

/-- The `HEnv` denoted by an `FEnv`. `@[noinline]` so the closures capture an already-built
    `FEnv` (the compiler must not float the computation of `fe` into them). -/
@[noinline] def view (fe : FEnv) : HEnv :=
  { bits := fun nm => fe.get .bit nm
    bvs  := fun w nm => fe.get (.bv w) nm
    vecs := fun n el nm => fe.get (.vec n el) nm }

/-- Write a typed slot (the `FEnv` counterpart of `HEnv.setVal`). -/
def set (fe : FEnv) {t : HType} (nm : String) (v : t.denote) : FEnv :=
  match fe with
  | ⟨m, b⟩ =>
    let old := m.getD nm []
    let rest := match old with
      | [] => []
      | _ => old.filter fun e => e.1 != t
    ⟨m.insert nm (⟨t, v⟩ :: rest), b⟩

/-- An `FEnv` with an empty map, denoting exactly `e`. -/
def ofEnv (e : HEnv) : FEnv := ⟨∅, e⟩

theorem lookup_view (fe : FEnv) (t : HType) (nm : String) : fe.view.lookup t nm = fe.get t nm := by
  cases t <;> rfl

theorem view_ofEnv (e : HEnv) : (ofEnv e).view = e := by
  apply henv_ext
  intro t nm
  rw [lookup_view]
  simp [get, ofEnv, getIn]

theorem view_set (fe : FEnv) {t : HType} (nm : String) (v : t.denote) :
    (fe.set nm v).view = fe.view.setVal (t := t) nm v := by
  apply henv_ext
  intro t' nm'
  obtain ⟨m, b⟩ := fe
  rw [lookup_view]
  have hrest : ∀ old : List (Σ t : HType, t.denote),
      (match old with | [] => [] | _ => old.filter fun e => e.1 != t) =
        old.filter fun e => e.1 != t := by
    intro old; cases old <;> rfl
  by_cases h : (nm', t') = (nm, t)
  · cases h
    rw [lookup_setVal_same]
    simp [get, set, getIn]
  · rw [lookup_setVal_other _ _ _ _ h, lookup_view]
    by_cases hn : nm = nm'
    · subst hn
      have ht : t' ≠ t := fun ht => h (by rw [ht])
      have ht' : t ≠ t' := fun e => ht e.symm
      simp only [get, set, Std.HashMap.getD_insert, beq_self_eq_true, if_true, getIn, ht', dite_false]
      rw [hrest, getIn_filter b nm ht]
    · have hb : (nm == nm') = false := by simp [hn]
      simp only [get, set, Std.HashMap.getD_insert, hb, Bool.false_eq_true, if_false]

theorem view_setBV (fe : FEnv) {w : Nat} (nm : String) (v : BitVec w) :
    (fe.set (t := .bv w) nm v).view = fe.view.setBV nm v :=
  view_set fe (t := .bv w) nm v

/-- A fold over `FEnv` denotes the corresponding fold over `HEnv`. -/
theorem foldl_view {β : Type} (g : FEnv → β → FEnv) (f : HEnv → β → HEnv)
    (h : ∀ fe x, (g fe x).view = f fe.view x) :
    ∀ (l : List β) (fe : FEnv), (l.foldl g fe).view = l.foldl f fe.view
  | [], _ => rfl
  | x :: xs, fe => by
    simp only [List.foldl_cons]
    rw [foldl_view g f h xs (g fe x), h]

/-- A fold over `(α × FEnv)` denotes the corresponding fold over `(α × HEnv)`. -/
theorem foldl_view_pair {α β : Type} (g : α × FEnv → β → α × FEnv) (f : α × HEnv → β → α × HEnv)
    (h : ∀ a fe x, ((g (a, fe) x).1, (g (a, fe) x).2.view) = f (a, fe.view) x) :
    ∀ (l : List β) (a : α) (fe : FEnv),
      ((l.foldl g (a, fe)).1, (l.foldl g (a, fe)).2.view) = l.foldl f (a, fe.view)
  | [], _, _ => rfl
  | x :: xs, a, fe => by
    simp only [List.foldl_cons]
    rw [foldl_view_pair g f h xs (g (a, fe) x).1 (g (a, fe) x).2, h]

theorem foldl_view' {β : Type} {g : FEnv → β → FEnv} {f : HEnv → β → HEnv}
    {l : List β} {fe : FEnv} {e : HEnv}
    (h : ∀ fe x, (g fe x).view = f fe.view x) (he : fe.view = e) :
    (l.foldl g fe).view = l.foldl f e := by
  rw [← he]; exact foldl_view g f h l fe

theorem foldl_view_pair' {α β : Type} {g : α × FEnv → β → α × FEnv} {f : α × HEnv → β → α × HEnv}
    {l : List β} {a : α} {fe : FEnv} {e : HEnv}
    (h : ∀ a fe x, ((g (a, fe) x).1, (g (a, fe) x).2.view) = f (a, fe.view) x) (he : fe.view = e) :
    ((l.foldl g (a, fe)).1, (l.foldl g (a, fe)).2.view) = l.foldl f (a, e) := by
  rw [← he]; exact foldl_view_pair g f h l a fe

end FEnv

/-- `HExpr.eval` reading an `FEnv` directly (no `HEnv` closures). Equal to evaluating in the
    view: `HExpr.evalF_eq`. -/
def _root_.LambdaHDL.HExpr.evalF (fe : FEnv) : {t : HType} → HExpr t → t.denote
  | _, .litBit b       => b
  | _, .litBV v        => v
  | t, .ref _ name     => fe.get t name
  | _, .bNot a         => !(a.evalF fe)
  | _, .bAnd a b       => (a.evalF fe) && (b.evalF fe)
  | _, .bOr  a b       => (a.evalF fe) || (b.evalF fe)
  | _, .bXor a b       => (a.evalF fe) != (b.evalF fe)
  | _, .bvAdd a b      => (a.evalF fe) + (b.evalF fe)
  | _, .bvSub a b      => (a.evalF fe) - (b.evalF fe)
  | _, .bvMul a b      => (a.evalF fe) * (b.evalF fe)
  | _, .bvAnd a b      => (a.evalF fe) &&& (b.evalF fe)
  | _, .bvOr  a b      => (a.evalF fe) ||| (b.evalF fe)
  | _, .bvXor a b      => (a.evalF fe) ^^^ (b.evalF fe)
  | _, .bvNot a        => ~~~(a.evalF fe)
  | _, .bvShl a sh     => bvShlExact (a.evalF fe) (sh.evalF fe).toNat
  | _, .bvShr a sh     => (a.evalF fe) >>> (sh.evalF fe).toNat
  | _, .bvAshr a sh    => BitVec.sshiftRight (a.evalF fe) (sh.evalF fe).toNat
  | _, .bvEq  a b      => (a.evalF fe) == (b.evalF fe)
  | _, .bvUlt a b      => BitVec.ult (a.evalF fe) (b.evalF fe)
  | _, .bvSlt a b      => BitVec.slt (a.evalF fe) (b.evalF fe)
  | _, .bvSlice a lo l => BitVec.extractLsb' lo l (a.evalF fe)
  | _, .bvCat hi lo    => (hi.evalF fe) ++ (lo.evalF fe)
  | _, .bvZext a outW  => BitVec.zeroExtend outW (a.evalF fe)
  | _, .bvSext a outW  => BitVec.signExtend outW (a.evalF fe)
  | _, .mux c tV fV    => if c.evalF fe then tV.evalF fe else fV.evalF fe
  | _, .vecLit elems   => fun i => (elems i).evalF fe
  | _, .vecGet v i     => (v.evalF fe) i
  | _, .vecIdx hn v ix => (v.evalF fe) ⟨(ix.evalF fe).toNat % _, Nat.mod_lt _ hn⟩

theorem _root_.LambdaHDL.HExpr.evalF_eq (fe : FEnv) {t : HType} (e : HExpr t) : e.evalF fe = e.eval fe.view := by
  induction e with
  | ref t nm => simp only [HExpr.evalF, HExpr.eval, FEnv.lookup_view]
  | vecLit elems ih => simp only [HExpr.evalF, HExpr.eval]; funext i; exact ih i
  | _ => simp only [HExpr.evalF, HExpr.eval, *]

/-- A function value in a box (see `materialize.arrFn`, `cacheFn.mkCache`). -/
structure FnBox (α : Type) where
  fn : α
  /-- Second field so the box is a real heap object (one-field structures are unboxed). -/
  keep : Bool := true

/-- Materialize a value: vectors become array-backed (`Fin n → _` closures built by `vecLit` or
    by repeated `setVecElem` would otherwise be re-evaluated on every read). The result is boxed
    (`FnBox`) so the compiler cannot eta-expand the vector case and rebuild the array inside the
    returned closure on every read. Identity: `materializeB_fn`. -/
def materializeB : (t : HType) → t.denote → FnBox t.denote
  | .bit, v => { fn := v }
  | .bv _, v => { fn := v }
  | .vec n el, v => arrFn (Array.ofFn (fun i : Fin n => (materializeB el (v i)).fn)) Array.size_ofFn
where
  /-- Read an array as a function. `@[noinline]` keeps the array an argument, built before the
      closure exists. -/
  @[noinline] arrFn {α : Type} {n : Nat} (arr : Array α) (h : arr.size = n) : FnBox (Fin n → α) :=
    { fn := fun i => arr[i.val]'(h ▸ i.isLt) }

theorem materializeB_fn : ∀ (t : HType) (v : t.denote), (materializeB t v).fn = v
  | .bit, _ => rfl
  | .bv _, _ => rfl
  | .vec n el, v => by
    funext i
    simp [materializeB, materializeB.arrFn, Array.getElem_ofFn, materializeB_fn el]

/-- `materializeB` without the box for scalar values (which need no materialization). -/
def materialize : (t : HType) → t.denote → t.denote
  | .vec n el, v => (materializeB (.vec n el) v).fn
  | .bit, v => v
  | .bv _, v => v

theorem materialize_eq : ∀ (t : HType) (v : t.denote), materialize t v = v
  | .vec n el, v => materializeB_fn (.vec n el) v
  | .bit, _ => rfl
  | .bv _, _ => rfl

/-- Snapshot `e` on the slots `keys` into a hash map (lookups of those slots no longer walk the
    closure chain of `e`). Denotationally the identity: `cacheOn_eq`. -/
def cacheOn (keys : List (String × HType)) (e : HEnv) : HEnv :=
  (keys.foldl (fun fe p => fe.set (t := p.2) p.1 (materialize p.2 (e.lookup p.2 p.1)))
    (FEnv.ofEnv e)).view

theorem cacheOn_eq (keys : List (String × HType)) (e : HEnv) : cacheOn keys e = e := by
  unfold cacheOn
  rw [FEnv.foldl_view _ (fun env p => env.setVal (t := p.2) p.1 (e.lookup p.2 p.1))
    (fun fe p => by rw [FEnv.view_set, materialize_eq]), FEnv.view_ofEnv]
  induction keys with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [setVal_lookup_self]
    exact ih

/-- Memoize `f` on `keys`: the table is built once, when `cacheFnB` is applied, and the
    memoized function is `(cacheFnB keys f).fn` (boxed, see `materializeB`). Identity:
    `cacheFnB_fn`. -/
def cacheFnB {α : Type} (keys : List String) (f : String → α) : FnBox (String → α) :=
  mkCache (keys.map fun k => (k, f k)) f
where
  /-- `@[noinline]` keeps the table an argument, built before the closure exists. -/
  @[noinline] mkCache (entries : List (String × α)) (f : String → α) : FnBox (String → α) :=
    { fn := fun k =>
        match entries.find? (fun e => e.1 == k) with
        | some e => e.2
        | none => f k }

theorem cacheFnB_fn {α : Type} (keys : List String) (f : String → α) : (cacheFnB keys f).fn = f := by
  funext k
  unfold cacheFnB cacheFnB.mkCache
  dsimp only
  cases h : (keys.map fun k => (k, f k)).find? (fun e => e.1 == k) with
  | none => rfl
  | some e =>
    have found := List.find?_some h
    obtain ⟨k', _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    simp only [beq_iff_eq] at found
    simp only [found]

/-- `settleRounds` over `FEnv`. Also reports whether it stopped at a fixpoint (`true`), in which
    case the returned round's input denotes the same environment as its output
    (`settleRoundsF_exit`). -/
def settleRoundsF {β : Type} (C : FEnv → β × FEnv) (W : List (String × HType)) :
    Nat → FEnv → (β × FEnv) × Bool
  | 0, fe => (C fe, false)
  | n + 1, fe =>
    let r := C fe
    if agreeOn W fe.view r.2.view then (r, true) else settleRoundsF C W n r.2

theorem settleRoundsF_view {α β : Type} (π : β → α) (CF : FEnv → β × FEnv) (C : HEnv → α × HEnv)
    (W : List (String × HType)) (hC : ∀ fe, (π (CF fe).1, (CF fe).2.view) = C fe.view) :
    ∀ n fe, (π (settleRoundsF CF W n fe).1.1, (settleRoundsF CF W n fe).1.2.view) =
      settleRounds C W n fe.view
  | 0, fe => hC fe
  | n + 1, fe => by
    have h2 : (CF fe).2.view = (C fe.view).2 := congrArg Prod.snd (hC fe)
    simp only [settleRoundsF, settleRounds]
    rw [← h2]
    split
    · exact hC fe
    · rw [settleRoundsF_view π CF C W hC n (CF fe).2]

theorem settleRoundsF_exit {β : Type} (CF : FEnv → β × FEnv) (W : List (String × HType)) :
    ∀ n fe, (settleRoundsF CF W n fe).2 = true →
      ∃ i, (settleRoundsF CF W n fe).1 = CF i ∧ agreeOn W i.view (CF i).2.view = true
  | 0, _, h => by simp [settleRoundsF] at h
  | n + 1, fe, h => by
    simp only [settleRoundsF] at h ⊢
    split
    · rename_i hOn; exact ⟨fe, rfl, hOn⟩
    · rename_i hOn
      rw [if_neg hOn] at h
      exact settleRoundsF_exit CF W n _ h

/-- `settleRoundsF` that runs the first round without a fixpoint check (the input of the first
    round has not been written by a round yet, so the check would almost never succeed). -/
def settle1F {β : Type} (C : FEnv → β × FEnv) (W : List (String × HType)) :
    Nat → FEnv → (β × FEnv) × Bool
  | 0, fe => (C fe, false)
  | n + 1, fe => settleRoundsF C W n (C fe).2

/-- `settle1F` computes exactly the fixed-count iteration, whenever every round only writes
    slots in `W`. -/
theorem settle1F_view {α β : Type} (π : β → α) (CF : FEnv → β × FEnv) (C : HEnv → α × HEnv)
    (W : List (String × HType)) (hC : ∀ fe, (π (CF fe).1, (CF fe).2.view) = C fe.view)
    (hOff : ∀ e, AgreeOff W e (C e).2) :
    ∀ n fe, (π (settle1F CF W n fe).1.1, (settle1F CF W n fe).1.2.view) =
      C (Nat.repeat (fun e => (C e).2) n fe.view)
  | 0, fe => hC fe
  | n + 1, fe => by
    have h2 : (CF fe).2.view = (C fe.view).2 := congrArg Prod.snd (hC fe)
    simp only [settle1F]
    rw [settleRoundsF_view π CF C W hC n (CF fe).2, h2, settleRounds_eq C W hOff, repeat_succ']

/-- When `settle1F` stops at a fixpoint, the returned round's input denotes the same environment
    as its output. -/
theorem settle1F_exit {α β : Type} (π : β → α) (CF : FEnv → β × FEnv) (C : HEnv → α × HEnv)
    (W : List (String × HType)) (hC : ∀ fe, (π (CF fe).1, (CF fe).2.view) = C fe.view)
    (hOff : ∀ e, AgreeOff W e (C e).2) :
    ∀ n fe, (settle1F CF W n fe).2 = true →
      ∃ i, (settle1F CF W n fe).1 = CF i ∧ i.view = (CF i).2.view
  | 0, _, h => by simp [settle1F] at h
  | n + 1, fe, h => by
    simp only [settle1F] at h ⊢
    obtain ⟨i, hi, hOn⟩ := settleRoundsF_exit CF W n _ h
    have h2 : (CF i).2.view = (C i.view).2 := congrArg Prod.snd (hC i)
    rw [h2] at hOn
    exact ⟨i, hi, h2 ▸ eq_of_agreeOn (hOff _) hOn⟩

end LambdaHDL.Settle
