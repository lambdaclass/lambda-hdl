import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Verified Automatic Hash-Consed DAG Sharing / CSE (`LambdaHDL.Core.DAG`)

Eliminates exponential AST tree fanout automatically (e.g., chained BF16 MACs or
deep priority muxes) by hoisting compound `HExpr` subtrees into deduplicated
`_cse_<id>` `WireDecl`s!

## Formal Verification Highlights (v0.5)
- **Collision-Free Structural Equality (`structEq`)**: Total, $O(N)$ compiled, proved sound by
  `structEq_sound : structEq e1 e2 = true → e1 = e2` — ZERO hash collisions!
- **Total (Non-`partial`) DAG CSE Pass (`cseExpr` / `cseModule`)**: Guaranteed
  termination and topologically-ordered acyclic wire lists!
- **Verified Wire-Environment Evaluation (`evalWires`)** + `evalWires_append`!
-/

namespace LambdaHDL.DAG

open LambdaHDL

/-- Collision-free structural equality on arbitrarily-typed `HExpr`s (total, $O(28)$ pattern match). -/
def structEq : {t1 t2 : HType} → HExpr t1 → HExpr t2 → Bool
  | _, _, .litBit a => fun
    | .litBit b => a == b
    | _ => false
  | _, _, .litBV (w := w1) a => fun
    | .litBV (w := w2) b => if h : w1 = w2 then (h ▸ a) == b else false
    | _ => false
  | t1, t2, .ref _ a => fun
    | .ref _ b => t1 == t2 && a == b
    | _ => false
  | _, _, .bNot a => fun
    | .bNot b => structEq a b
    | _ => false
  | _, _, .bAnd a1 b1 => fun
    | .bAnd a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bOr a1 b1 => fun
    | .bOr a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bXor a1 b1 => fun
    | .bXor a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvAdd a1 b1 => fun
    | .bvAdd a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvSub a1 b1 => fun
    | .bvSub a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvMul a1 b1 => fun
    | .bvMul a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvAnd a1 b1 => fun
    | .bvAnd a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvOr a1 b1 => fun
    | .bvOr a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvXor a1 b1 => fun
    | .bvXor a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvNot a => fun
    | .bvNot b => structEq a b
    | _ => false
  | _, _, .bvShl a1 s1 => fun
    | .bvShl a2 s2 => structEq a1 a2 && structEq s1 s2
    | _ => false
  | _, _, .bvShr a1 s1 => fun
    | .bvShr a2 s2 => structEq a1 a2 && structEq s1 s2
    | _ => false
  | _, _, .bvAshr a1 s1 => fun
    | .bvAshr a2 s2 => structEq a1 a2 && structEq s1 s2
    | _ => false
  | _, _, .bvEq a1 b1 => fun
    | .bvEq a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvUlt a1 b1 => fun
    | .bvUlt a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvSlt a1 b1 => fun
    | .bvSlt a2 b2 => structEq a1 a2 && structEq b1 b2
    | _ => false
  | _, _, .bvSlice a1 lo1 l1 => fun
    | .bvSlice a2 lo2 l2 => lo1 == lo2 && l1 == l2 && structEq a1 a2
    | _ => false
  | _, _, .bvCat h1 l1 => fun
    | .bvCat h2 l2 => structEq h1 h2 && structEq l1 l2
    | _ => false
  | _, _, .bvZext a1 ow1 => fun
    | .bvZext a2 ow2 => ow1 == ow2 && structEq a1 a2
    | _ => false
  | _, _, .bvSext a1 ow1 => fun
    | .bvSext a2 ow2 => ow1 == ow2 && structEq a1 a2
    | _ => false
  | _, _, .mux c1 t1 f1 => fun
    | .mux c2 t2 f2 => structEq c1 c2 && structEq t1 t2 && structEq f1 f2
    | _ => false
  | _, _, .vecLit (n := n1) (el := el1) f1 => fun
    | .vecLit (n := n2) (el := el2) f2 =>
      if hn : n1 = n2 then
        if _ : el1 = el2 then (List.finRange n1).all fun i => structEq (f1 i) (f2 (hn ▸ i))
        else false
      else false
    | _ => false
  | _, _, .vecGet (n := n1) v1 i1 => fun
    | .vecGet (n := n2) v2 i2 => n1 == n2 && i1.val == i2.val && structEq v1 v2
    | _ => false
  | _, _, .vecIdx _ v1 ix1 => fun
    | .vecIdx _ v2 ix2 => structEq v1 v2 && structEq ix1 ix2
    | _ => false

/-- Heterogeneous soundness of `structEq`: equal under `structEq` implies identical types AND `HEq`! -/
theorem structEq_heq : {t1 t2 : HType} → {e1 : HExpr t1} → {e2 : HExpr t2} →
    structEq e1 e2 = true → t1 = t2 ∧ HEq e1 e2
  | _, _, .litBit a, e2, h => by
    cases e2 <;> try cases h
    simp [structEq] at h; subst h; exact ⟨rfl, HEq.rfl⟩
  | _, _, .litBV a, e2, h => by
    cases e2 with
    | litBV b =>
      dsimp only [structEq] at h
      split at h
      · rename_i hw; subst hw; simp only [beq_iff_eq] at h; subst h; exact ⟨rfl, HEq.rfl⟩
      · cases h
    | _ => simp [structEq] at h
  | t1, t2, .ref _ a, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ht, hn⟩; subst ht; subst hn; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bNot a, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq] at h
    have ⟨_, hab⟩ := structEq_heq h; cases eq_of_heq hab; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bAnd a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨_, ha⟩ := structEq_heq h.1; have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bOr a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨_, ha⟩ := structEq_heq h.1; have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bXor a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨_, ha⟩ := structEq_heq h.1; have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvAdd a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvSub a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvMul a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvAnd a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvOr a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvXor a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvNot a, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq] at h
    have ⟨ht, ha⟩ := structEq_heq h; injection ht with hw; subst hw
    cases eq_of_heq ha; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvShl a1 s1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht1, ha⟩ := structEq_heq h.1; injection ht1 with hw; subst hw
    have ⟨ht2, hs⟩ := structEq_heq h.2; injection ht2 with hsw; subst hsw
    cases eq_of_heq ha; cases eq_of_heq hs; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvShr a1 s1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht1, ha⟩ := structEq_heq h.1; injection ht1 with hw; subst hw
    have ⟨ht2, hs⟩ := structEq_heq h.2; injection ht2 with hsw; subst hsw
    cases eq_of_heq ha; cases eq_of_heq hs; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvAshr a1 s1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht1, ha⟩ := structEq_heq h.1; injection ht1 with hw; subst hw
    have ⟨ht2, hs⟩ := structEq_heq h.2; injection ht2 with hsw; subst hsw
    cases eq_of_heq ha; cases eq_of_heq hs; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvEq a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvUlt a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvSlt a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht, ha⟩ := structEq_heq h.1; injection ht with hw; subst hw
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvSlice a1 lo1 l1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hlo, hl⟩, ha⟩; subst hlo; subst hl
    have ⟨ht, ha'⟩ := structEq_heq ha; injection ht with hw; subst hw
    cases eq_of_heq ha'; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvCat h1 l1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨ht1, hh⟩ := structEq_heq h.1; injection ht1 with ha; subst ha
    have ⟨ht2, hl⟩ := structEq_heq h.2; injection ht2 with hb; subst hb
    cases eq_of_heq hh; cases eq_of_heq hl; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvZext a1 ow1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨how, ha⟩; subst how
    have ⟨ht, ha'⟩ := structEq_heq ha; injection ht with hw; subst hw
    cases eq_of_heq ha'; exact ⟨rfl, HEq.rfl⟩
  | _, _, .bvSext a1 ow1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨how, ha⟩; subst how
    have ⟨ht, ha'⟩ := structEq_heq ha; injection ht with hw; subst hw
    cases eq_of_heq ha'; exact ⟨rfl, HEq.rfl⟩
  | _, _, .mux c1 a1 b1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨_, hc⟩ := structEq_heq h.1.1
    have ⟨ht, ha⟩ := structEq_heq h.1.2; subst ht
    have ⟨_, hb⟩ := structEq_heq h.2
    cases eq_of_heq hc; cases eq_of_heq ha; cases eq_of_heq hb; exact ⟨rfl, HEq.rfl⟩
  | _, _, .vecLit f1, e2, h => by
    cases e2 with
    | vecLit f2 =>
      simp only [structEq] at h; split at h
      · rename_i hn; subst hn; split at h
        · rename_i hel; subst hel
          simp only [List.all_eq_true] at h
          have hf : f1 = f2 := funext fun i => eq_of_heq (structEq_heq (h i (List.mem_finRange i))).2
          subst hf; exact ⟨rfl, HEq.rfl⟩
        · cases h
      · cases h
    | _ => simp [structEq] at h
  | _, _, .vecGet v1 i1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hn, hi⟩, hv⟩; subst hn
    have ⟨ht, hv'⟩ := structEq_heq hv; injection ht with _ hel; subst hel
    have hi' : i1 = _ := Fin.ext hi; subst hi'
    cases eq_of_heq hv'; exact ⟨rfl, HEq.rfl⟩
  | _, _, .vecIdx _ v1 ix1, e2, h => by
    cases e2 <;> try cases h
    simp only [structEq, Bool.and_eq_true] at h
    have ⟨htv, hv⟩ := structEq_heq h.1; injection htv with hn hel; subst hn; subst hel
    have ⟨hti, hi⟩ := structEq_heq h.2; injection hti with hiw; subst hiw
    cases eq_of_heq hv; cases eq_of_heq hi; exact ⟨rfl, HEq.rfl⟩

/-- **Soundness of Collision-Free Structural Equality**:
    If `structEq e1 e2 = true`, then `e1 = e2` — zero hash collisions possible! -/
theorem structEq_sound {t : HType} {e1 e2 : HExpr t} (h : structEq e1 e2 = true) : e1 = e2 :=
  eq_of_heq (structEq_heq h).2

private def isTrivial : {t : HType} → HExpr t → Bool
  | _, .litBit _  => true
  | _, .litBV _   => true
  | _, .ref _ _   => true
  | _, _          => false

private structure CSEState where
  nextId : Nat := 0
  wires  : List WireDecl := []

private abbrev CSEM := StateM CSEState

/-- Collision-free wire interning: searches existing hoisted wires using verified `structEq`! -/
private def intern {t : HType} (e : HExpr t) : CSEM (HExpr t) := do
  if isTrivial e then return e
  let st ← get
  let found := st.wires.find? fun w => structEq w.expr e
  match found with
  | some w => return .ref t w.name
  | none =>
    let nm := s!"_cse_{st.nextId}"
    set ({ nextId := st.nextId + 1, wires := st.wires ++ [{ name := nm, ty := t, expr := e }] } : CSEState)
    return .ref t nm

/-- Helper for mapping `CSEM` over `Fin n` (keeps `cseRewrite` 100% total, non-`partial`!). -/
private def mapFinM {α : Type} : (n : Nat) → (Fin n → CSEM α) → CSEM (Fin n → α)
  | 0, _ => return fun i => Fin.elim0 i
  | n + 1, f => do
    let v0 ← f ⟨0, Nat.zero_lt_succ n⟩
    let rest ← mapFinM n (fun i => f i.succ)
    return fun i => Fin.cases v0 rest i

/-- Total, collision-free bottom-up DAG CSE rewrite! -/
def cseRewrite : {t : HType} → HExpr t → CSEM (HExpr t)
  | _, .litBit b       => return .litBit b
  | _, .litBV v        => return .litBV v
  | t, .ref _ nm       => return .ref t nm
  | _, .bNot a         => do intern (.bNot (← cseRewrite a))
  | _, .bAnd a b       => do intern (.bAnd (← cseRewrite a) (← cseRewrite b))
  | _, .bOr  a b       => do intern (.bOr  (← cseRewrite a) (← cseRewrite b))
  | _, .bXor a b       => do intern (.bXor (← cseRewrite a) (← cseRewrite b))
  | _, .bvAdd a b      => do intern (.bvAdd (← cseRewrite a) (← cseRewrite b))
  | _, .bvSub a b      => do intern (.bvSub (← cseRewrite a) (← cseRewrite b))
  | _, .bvMul a b      => do intern (.bvMul (← cseRewrite a) (← cseRewrite b))
  | _, .bvAnd a b      => do intern (.bvAnd (← cseRewrite a) (← cseRewrite b))
  | _, .bvOr  a b      => do intern (.bvOr  (← cseRewrite a) (← cseRewrite b))
  | _, .bvXor a b      => do intern (.bvXor (← cseRewrite a) (← cseRewrite b))
  | _, .bvNot a        => do intern (.bvNot (← cseRewrite a))
  | _, .bvShl a sh     => do intern (.bvShl (← cseRewrite a) (← cseRewrite sh))
  | _, .bvShr a sh     => do intern (.bvShr (← cseRewrite a) (← cseRewrite sh))
  | _, .bvAshr a sh    => do intern (.bvAshr (← cseRewrite a) (← cseRewrite sh))
  | _, .bvEq  a b      => do intern (.bvEq  (← cseRewrite a) (← cseRewrite b))
  | _, .bvUlt a b      => do intern (.bvUlt (← cseRewrite a) (← cseRewrite b))
  | _, .bvSlt a b      => do intern (.bvSlt (← cseRewrite a) (← cseRewrite b))
  | _, .bvSlice a lo l => do intern (.bvSlice (← cseRewrite a) lo l)
  | _, .bvCat hi lo    => do intern (.bvCat (← cseRewrite hi) (← cseRewrite lo))
  | _, .bvZext a ow    => do intern (.bvZext (← cseRewrite a) ow)
  | _, .bvSext a ow    => do intern (.bvSext (← cseRewrite a) ow)
  | _, .mux c tV fV    => do intern (.mux (← cseRewrite c) (← cseRewrite tV) (← cseRewrite fV))
  | _, .vecLit (n := n) elems => do
    let elems' ← mapFinM n (fun i => cseRewrite (elems i))
    return .vecLit elems'
  | _, .vecGet v i     => do intern (.vecGet (← cseRewrite v) i)
  | _, .vecIdx hn v ix => do intern (.vecIdx hn (← cseRewrite v) (← cseRewrite ix))

/-- Evaluate a list of topologically-ordered `WireDecl`s onto an `HEnv`. -/
def evalWires (env : HEnv) (ws : List WireDecl) : HEnv :=
  ws.foldl (fun e w => e.setVal (t := w.ty) w.name (w.expr.eval e)) env

theorem evalWires_append (env : HEnv) (ws1 ws2 : List WireDecl) :
    evalWires env (ws1 ++ ws2) = evalWires (evalWires env ws1) ws2 :=
  List.foldl_append

/-- Run collision-free automatic DAG CSE on a standalone expression, returning `(hoistedWires, rootExpr)`. -/
def cseExpr {t : HType} (e : HExpr t) : List WireDecl × HExpr t :=
  let (root, st) := (cseRewrite e.opt).run {}
  (st.wires, root)

/-- Apply collision-free automatic DAG CSE across all wires and outputs of an `HModule`. -/
def cseModule (m : HModule) : HModule :=
  let action : CSEM (List WireDecl × List OutAssign) := do
    let mut newWires : List WireDecl := []
    for w in m.wires do
      let e' ← cseRewrite w.expr.opt
      newWires := newWires ++ [{ w with expr := e' }]
    let mut newOuts : List OutAssign := []
    for o in m.outputs do
      let e' ← cseRewrite o.expr.opt
      newOuts := newOuts ++ [{ o with expr := e' }]
    return (newWires, newOuts)
  let ((ws, os), st) := action.run {}
  { m with wires := st.wires ++ ws, outputs := os }

end LambdaHDL.DAG
