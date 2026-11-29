import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Proofs.Soundness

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

structure CSEState where
  nextId : Nat := 0
  wires  : List WireDecl := []

abbrev CSEM := StateM CSEState

/-- Collision-free wire interning: searches existing hoisted wires using verified `structEq`! -/
private def intern {t : HType} (e : HExpr t) : CSEM (HExpr t) := fun st =>
  if isTrivial e then (e, st)
  else
    match st.wires.find? fun w => structEq w.expr e with
    | some w => (.ref t w.name, st)
    | none =>
      let nm := "_cse_" ++ toString st.nextId
      let collides :=
        st.wires.any (fun w => w.name == nm || w.expr.freeRefs.any (fun p => p.1 == nm)) ||
        e.freeRefs.any (fun p => p.1 == nm)
      if collides then (e, st)
      else (.ref t nm, { nextId := st.nextId + 1, wires := st.wires ++ [{ name := nm, ty := t, expr := e }] })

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

/-! ## Closed-Loop Machine-Checked Soundness of DAG CSE (`cseExpr_sound`) -/

private theorem lookup_setVal_self (env : HEnv) {t : HType} (nm : String) (v : t.denote) :
    (env.setVal (t := t) nm v).lookup t nm = v := by
  cases t <;> simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec]

private theorem lookup_setVal_ne (env : HEnv) {t1 t2 : HType} (nm1 nm2 : String)
    (v : t1.denote) (hne : nm2 ≠ nm1) :
    (env.setVal (t := t1) nm1 v).lookup t2 nm2 = env.lookup t2 nm2 := by
  cases t1 <;> cases t2 <;>
    simp [HEnv.setVal, HEnv.lookup, HEnv.setBit, HEnv.setBV, HEnv.setVec, hne]

/-- Updating a signal name `nm` that does NOT occur in `e.freeRefs` leaves `e.eval` unchanged. -/
theorem eval_setVal_of_not_mem (env : HEnv) {t1 t2 : HType} (nm : String) (v : t1.denote)
    (e : HExpr t2) (hNotMem : ∀ ty, (nm, ty) ∉ e.freeRefs) :
    e.eval (env.setVal (t := t1) nm v) = e.eval env := by
  induction e with
  | litBit _ => rfl
  | litBV _ => rfl
  | ref ty rnm =>
    have hne : rnm ≠ nm := fun h => hNotMem ty (by simp [HExpr.freeRefs, h])
    exact lookup_setVal_ne env nm rnm v hne
  | bNot a ih =>
    simp only [HExpr.eval]; rw [ih (fun ty h => hNotMem ty h)]
  | bAnd a b iha ihb | bOr a b iha ihb | bXor a b iha ihb
  | bvAdd a b iha ihb | bvSub a b iha ihb | bvMul a b iha ihb
  | bvAnd a b iha ihb | bvOr a b iha ihb | bvXor a b iha ihb
  | bvShl a b iha ihb | bvShr a b iha ihb | bvAshr a b iha ihb
  | bvEq a b iha ihb | bvUlt a b iha ihb | bvSlt a b iha ihb
  | bvCat a b iha ihb =>
    simp only [HExpr.eval]
    rw [iha (fun ty h => hNotMem ty (List.mem_append_left _ h)),
        ihb (fun ty h => hNotMem ty (List.mem_append_right _ h))]
  | bvNot a ih | bvSlice a _ _ ih | bvZext a _ ih | bvSext a _ ih | vecGet a _ ih =>
    simp only [HExpr.eval]; rw [ih (fun ty h => hNotMem ty h)]
  | mux c a b ihc iha ihb =>
    simp only [HExpr.eval]
    rw [ihc (fun ty h => hNotMem ty (List.mem_append_left _ (List.mem_append_left _ h))),
        iha (fun ty h => hNotMem ty (List.mem_append_left _ (List.mem_append_right _ h))),
        ihb (fun ty h => hNotMem ty (List.mem_append_right _ h))]
  | vecLit elems ih =>
    simp only [HExpr.eval]; funext i
    exact ih i (fun ty h => hNotMem ty (by
      simp only [HExpr.freeRefs, List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, h⟩))
  | vecIdx hn v ix ihv ihix =>
    have hv := ihv (fun ty h => hNotMem ty (List.mem_append_left _ h))
    have hix := ihix (fun ty h => hNotMem ty (List.mem_append_right _ h))
    simp only [HExpr.eval, hv, hix]

/-- Predicate characterizing internal DAG CSE wire names (`"_cse_" ++ tail`). -/
def hasCsePrefix (nm : String) : Prop := ∃ tail : String, nm = "_cse_" ++ tail

/-- Executable check for the reserved `_cse_` prefix. -/
def csePrefixB (nm : String) : Bool := "_cse_".toList.isPrefixOf nm.toList

theorem not_hasCsePrefix_of_csePrefixB {nm : String} (h : csePrefixB nm = false) :
    ¬hasCsePrefix nm := by
  rintro ⟨tail, rfl⟩
  have : csePrefixB ("_cse_" ++ tail) = true := by
    unfold csePrefixB
    rw [List.isPrefixOf_iff_prefix, String.toList_append]
    exact List.prefix_append _ _
  rw [this] at h; cases h

/-- A reference is *safe* w.r.t. a hoisted-wire table `ws` and a predicate `P` on user signal
    names if it is either a non-`_cse_` name satisfying `P`, or the name of a hoisted wire.
    (`P` tracks which user signals a hoisted wire may read; `P := fun _ => True` is the
    unrestricted case.) -/
def safeRefP (P : String → Prop) (ws : List WireDecl) (nm : String) : Prop :=
  (¬hasCsePrefix nm ∧ P nm) ∨ (∃ w ∈ ws, w.name = nm)

def exprSafeP (P : String → Prop) (ws : List WireDecl) {t : HType} (e : HExpr t) : Prop :=
  ∀ p ∈ e.freeRefs, safeRefP P ws p.1

def stateGoodP (P : String → Prop) (baseEnv : HEnv) (st : CSEState) : Prop :=
  (∀ w ∈ st.wires, hasCsePrefix w.name) ∧
  (∀ w ∈ st.wires, exprSafeP P st.wires w.expr) ∧
  (∀ w ∈ st.wires, (evalWires baseEnv st.wires).lookup w.ty w.name = w.expr.eval (evalWires baseEnv st.wires))

abbrev safeRef (ws : List WireDecl) (nm : String) : Prop := safeRefP (fun _ => True) ws nm

abbrev exprSafe (ws : List WireDecl) {t : HType} (e : HExpr t) : Prop := exprSafeP (fun _ => True) ws e

abbrev stateGood (baseEnv : HEnv) (st : CSEState) : Prop := stateGoodP (fun _ => True) baseEnv st

def stateExt (st1 st2 : CSEState) : Prop :=
  ∃ extra : List WireDecl,
    st2.wires = st1.wires ++ extra ∧
    (∀ w ∈ extra, hasCsePrefix w.name ∧ ∀ w0 ∈ st1.wires, w0.name ≠ w.name)

theorem stateExt_refl (st : CSEState) : stateExt st st :=
  ⟨[], by simp, by intro _ h; cases h⟩

theorem stateExt_trans {s1 s2 s3 : CSEState} (h12 : stateExt s1 s2) (h23 : stateExt s2 s3) :
    stateExt s1 s3 := by
  rcases h12 with ⟨e1, hw1, hp1⟩
  rcases h23 with ⟨e2, hw2, hp2⟩
  refine ⟨e1 ++ e2, by rw [hw2, hw1, List.append_assoc], ?_⟩
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact hp1 w h
  · have ⟨hs, hne⟩ := hp2 w h
    exact ⟨hs, fun w0 hw0 => hne w0 (by rw [hw1]; exact List.mem_append_left _ hw0)⟩

theorem safeRef_mono {P : String → Prop} {ws1 ws2 : List WireDecl} {nm : String}
    (h : safeRefP P ws1 nm) (hsub : ∀ w ∈ ws1, w ∈ ws2) : safeRefP P ws2 nm := by
  rcases h with h1 | ⟨w, hw, heq⟩
  · exact Or.inl h1
  · exact Or.inr ⟨w, hsub w hw, heq⟩

theorem exprSafe_mono {P : String → Prop} {ws1 ws2 : List WireDecl} {t : HType} {e : HExpr t}
    (h : exprSafeP P ws1 e) (hsub : ∀ w ∈ ws1, w ∈ ws2) : exprSafeP P ws2 e :=
  fun p hp => safeRef_mono (h p hp) hsub

theorem stateExt_sub {s1 s2 : CSEState} (h : stateExt s1 s2) :
    ∀ w ∈ s1.wires, w ∈ s2.wires := by
  rcases h with ⟨extra, hw, _⟩
  intro w hmem; rw [hw]; exact List.mem_append_left _ hmem

theorem eval_evalWires_of_fresh (env : HEnv) (ws : List WireDecl) {t : HType} (e : HExpr t)
    (hFresh : ∀ w ∈ ws, ∀ ty, (w.name, ty) ∉ e.freeRefs) :
    e.eval (evalWires env ws) = e.eval env := by
  induction ws generalizing env with
  | nil => rfl
  | cons w ws ih =>
    change e.eval (evalWires (env.setVal (t := w.ty) w.name (w.expr.eval env)) ws) = e.eval env
    rw [ih (env.setVal (t := w.ty) w.name (w.expr.eval env)) (fun w' hw' => hFresh w' (List.mem_cons_of_mem w hw'))]
    exact eval_setVal_of_not_mem env w.name _ e (hFresh w (List.mem_cons_self ..))

theorem eval_preserved_by_ext {P : String → Prop} (baseEnv : HEnv) {s1 s2 : CSEState}
    (hext : stateExt s1 s2) {t : HType} {e : HExpr t} (hsafe : exprSafeP P s1.wires e) :
    e.eval (evalWires baseEnv s2.wires) = e.eval (evalWires baseEnv s1.wires) := by
  rcases hext with ⟨extra, hw, hp⟩
  rw [hw, evalWires_append]
  apply eval_evalWires_of_fresh
  intro w hw_ex ty hmem
  have ⟨hs, hne⟩ := hp w hw_ex
  rcases hsafe (w.name, ty) hmem with hns | ⟨w0, hw0, heq⟩
  · exact hns.1 hs
  · exact hne w0 hw0 heq

private theorem intern_sound {P : String → Prop} (baseEnv : HEnv) {t : HType} (e : HExpr t) (st : CSEState)
    (hGood : stateGoodP P baseEnv st) (hSafe : exprSafeP P st.wires e) :
    let (res, st') := (intern e).run st
    stateGoodP P baseEnv st' ∧ stateExt st st' ∧ exprSafeP P st'.wires res ∧
      res.eval (evalWires baseEnv st'.wires) = e.eval (evalWires baseEnv st.wires) := by
  simp only [intern, StateT.run]
  by_cases htriv : isTrivial e = true
  · simp only [htriv, ↓reduceIte]
    exact ⟨hGood, stateExt_refl st, hSafe, trivial⟩
  · simp only [htriv]
    cases hfind : st.wires.find? (fun w => structEq w.expr e) with
    | some w =>
      have hwMem : w ∈ st.wires := List.mem_of_find?_eq_some hfind
      have hseq : structEq w.expr e = true := List.find?_some (p := fun (w : WireDecl) => structEq w.expr e) hfind
      have ⟨hty, hheq⟩ := structEq_heq hseq
      refine ⟨hGood, stateExt_refl st, ?_, ?_⟩
      · intro p hp; simp only [HExpr.freeRefs, List.mem_singleton] at hp
        subst hp; exact Or.inr ⟨w, hwMem, rfl⟩
      · simp only [HExpr.eval]
        have hlu := hGood.2.2 w hwMem
        cases hty
        have heq : w.expr = e := eq_of_heq hheq
        rw [heq] at hlu
        exact hlu
    | none =>
      by_cases hCol : (st.wires.any (fun w => w.name == "_cse_" ++ toString st.nextId ||
          w.expr.freeRefs.any (fun p => p.1 == "_cse_" ++ toString st.nextId)) ||
          e.freeRefs.any (fun p => p.1 == "_cse_" ++ toString st.nextId)) = true
      · simp only [hCol, ↓reduceIte]
        exact ⟨hGood, stateExt_refl st, hSafe, rfl⟩
      · simp only [hCol]
        have hNoCol := hCol
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, not_or, not_exists, not_and] at hNoCol
        rcases hNoCol with ⟨hNoW, hNoE⟩
        let nm := "_cse_" ++ toString st.nextId
        let wNew : WireDecl := { name := nm, ty := t, expr := e }
        have hNmPfx : hasCsePrefix nm := ⟨toString st.nextId, rfl⟩
        have hExt : stateExt st { nextId := st.nextId + 1, wires := st.wires ++ [wNew] } := by
          refine ⟨[wNew], rfl, ?_⟩
          intro w hw; simp only [List.mem_singleton] at hw; subst hw
          exact ⟨hNmPfx, fun w0 hw0 heq => (hNoW w0 hw0).1 heq⟩
        have hSub : ∀ w ∈ st.wires, w ∈ st.wires ++ [wNew] := fun w hw => List.mem_append_left _ hw
        have hEvalNew : evalWires baseEnv (st.wires ++ [wNew]) =
            (evalWires baseEnv st.wires).setVal (t := t) nm (e.eval (evalWires baseEnv st.wires)) := by
          rw [evalWires_append]; rfl
        refine ⟨?_, hExt, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · intro w hw
            rcases List.mem_append.mp hw with h1 | h2
            · exact hGood.1 w h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hNmPfx
          · intro w hw
            rcases List.mem_append.mp hw with h1 | h2
            · exact exprSafe_mono (hGood.2.1 w h1) hSub
            · simp only [List.mem_singleton] at h2; subst h2; exact exprSafe_mono hSafe hSub
          · intro w hw
            rw [hEvalNew]
            rcases List.mem_append.mp hw with h1 | h2
            · have hne : w.name ≠ nm := (hNoW w h1).1
              have hnotm : ∀ ty, (nm, ty) ∉ w.expr.freeRefs := fun ty hm => (hNoW w h1).2 (nm, ty) hm rfl
              rw [lookup_setVal_ne _ nm w.name _ hne, eval_setVal_of_not_mem _ nm _ w.expr hnotm]
              exact hGood.2.2 w h1
            · simp only [List.mem_singleton] at h2; subst h2
              have hnotm : ∀ ty, (nm, ty) ∉ e.freeRefs := fun ty hm => hNoE (nm, ty) hm rfl
              rw [lookup_setVal_self, eval_setVal_of_not_mem _ nm _ e hnotm]
        · intro p hp; simp only [HExpr.freeRefs, List.mem_singleton] at hp; subst hp
          exact Or.inr ⟨wNew, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · simp only [HExpr.eval]
          rw [hEvalNew, lookup_setVal_self]

private theorem mapFinM_sound {P : String → Prop} (baseEnv : HEnv) {el : HType} :
    (n : Nat) → (elems : Fin n → HExpr el) → (st : CSEState) →
    stateGoodP P baseEnv st →
    (∀ i : Fin n, exprSafeP P st.wires (elems i)) →
    (∀ i : Fin n, ∀ st0, stateGoodP P baseEnv st0 → exprSafeP P st0.wires (elems i) →
      let (r, st1) := (cseRewrite (elems i)).run st0
      stateGoodP P baseEnv st1 ∧ stateExt st0 st1 ∧ exprSafeP P st1.wires r ∧
        r.eval (evalWires baseEnv st1.wires) = (elems i).eval (evalWires baseEnv st0.wires)) →
    let (elems', st') := (mapFinM n (fun i => cseRewrite (elems i))).run st
    stateGoodP P baseEnv st' ∧ stateExt st st' ∧
      (∀ i : Fin n, exprSafeP P st'.wires (elems' i)) ∧
      (∀ i : Fin n, (elems' i).eval (evalWires baseEnv st'.wires) = (elems i).eval (evalWires baseEnv st.wires))
  | 0, _, st, hGood, _, _ => by
    refine ⟨hGood, stateExt_refl st, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, elems, st, hGood, hSafe, hIH => by
    dsimp only [mapFinM, StateT.run, bind, StateT.bind, pure, StateT.pure]
    have h0 := hIH ⟨0, Nat.zero_lt_succ n⟩ st hGood (hSafe ⟨0, Nat.zero_lt_succ n⟩)
    cases hrun0 : (cseRewrite (elems ⟨0, Nat.zero_lt_succ n⟩)) st with
    | mk v0 st1 =>
      simp only [StateT.run] at h0; rw [hrun0] at h0; dsimp only at h0 ⊢
      rcases h0 with ⟨hGood1, hExt01, hSafeV0, hEvalV0⟩
      have hSub01 := stateExt_sub hExt01
      have hRest := mapFinM_sound baseEnv n (fun i => elems i.succ) st1 hGood1
        (fun i => exprSafe_mono (hSafe i.succ) hSub01)
        (fun i st0 hg hs => hIH i.succ st0 hg hs)
      cases hrunR : (mapFinM n (fun i => cseRewrite (elems i.succ))) st1 with
      | mk rest st2 =>
        simp only [StateT.run] at hRest; rw [hrunR] at hRest; dsimp only at hRest ⊢
        rcases hRest with ⟨hGood2, hExt12, hSafeRest, hEvalRest⟩
        have hSub12 := stateExt_sub hExt12
        refine ⟨hGood2, stateExt_trans hExt01 hExt12, ?_, ?_⟩
        · intro i; refine Fin.cases ?_ ?_ i
          · exact exprSafe_mono hSafeV0 hSub12
          · intro j; exact hSafeRest j
        · intro i; refine Fin.cases ?_ ?_ i
          · simp only [Fin.cases_zero]; rw [eval_preserved_by_ext baseEnv hExt12 hSafeV0, hEvalV0]; rfl
          · intro j
            simp only [Fin.cases_succ]; rw [hEvalRest j, eval_preserved_by_ext baseEnv hExt01 (hSafe j.succ)]

private theorem cseUnary_sound {P : String → Prop} (baseEnv : HEnv) {t1 t2 : HType}
    (ctor : HExpr t1 → HExpr t2) (a : HExpr t1) (st : CSEState)
    (_hGood : stateGoodP P baseEnv st) (_hSafe : exprSafeP P st.wires a)
    (hFree : ∀ x, (ctor x).freeRefs = x.freeRefs)
    (hEval : ∀ env1 env2 x y, x.eval env1 = y.eval env2 → (ctor x).eval env1 = (ctor y).eval env2)
    (ha : let (a', st1) := (cseRewrite a).run st
          stateGoodP P baseEnv st1 ∧ stateExt st st1 ∧ exprSafeP P st1.wires a' ∧
            a'.eval (evalWires baseEnv st1.wires) = a.eval (evalWires baseEnv st.wires)) :
    let (res, st') := (do intern (ctor (← cseRewrite a))).run st
    stateGoodP P baseEnv st' ∧ stateExt st st' ∧ exprSafeP P st'.wires res ∧
      res.eval (evalWires baseEnv st'.wires) = (ctor a).eval (evalWires baseEnv st.wires) := by
  dsimp only [StateT.run, bind, StateT.bind] at ha ⊢
  cases hra : (cseRewrite a) st with
  | mk a' st1 =>
    rw [hra] at ha; dsimp only at ha ⊢
    rcases ha with ⟨hG1, hE01, hSa', hEvA⟩
    have hSc : exprSafeP P st1.wires (ctor a') := fun p hp => by rw [hFree] at hp; exact hSa' p hp
    have hi := intern_sound baseEnv (ctor a') st1 hG1 hSc
    cases hri : (intern (ctor a')) st1 with
    | mk r st2 =>
      simp only [StateT.run] at hi; rw [hri] at hi; dsimp only at hi ⊢
      rcases hi with ⟨hG2, hE12, hSr, hEvR⟩
      exact ⟨hG2, stateExt_trans hE01 hE12, hSr, hEvR.trans (hEval _ _ a' a hEvA)⟩

private theorem cseBin_sound {P : String → Prop} (baseEnv : HEnv) {t1 t2 t3 : HType}
    (ctor : HExpr t1 → HExpr t2 → HExpr t3) (a : HExpr t1) (b : HExpr t2) (st : CSEState)
    (hGood : stateGoodP P baseEnv st) (hSafeA : exprSafeP P st.wires a) (hSafeB : exprSafeP P st.wires b)
    (hFree : ∀ x y, (ctor x y).freeRefs = x.freeRefs ++ y.freeRefs)
    (hEval : ∀ env1 env2 x1 x2 y1 y2,
      x1.eval env1 = y1.eval env2 → x2.eval env1 = y2.eval env2 →
      (ctor x1 x2).eval env1 = (ctor y1 y2).eval env2)
    (iha : ∀ st0, stateGoodP P baseEnv st0 → exprSafeP P st0.wires a →
      let (a', st1) := (cseRewrite a).run st0
      stateGoodP P baseEnv st1 ∧ stateExt st0 st1 ∧ exprSafeP P st1.wires a' ∧
        a'.eval (evalWires baseEnv st1.wires) = a.eval (evalWires baseEnv st0.wires))
    (ihb : ∀ st0, stateGoodP P baseEnv st0 → exprSafeP P st0.wires b →
      let (b', st1) := (cseRewrite b).run st0
      stateGoodP P baseEnv st1 ∧ stateExt st0 st1 ∧ exprSafeP P st1.wires b' ∧
        b'.eval (evalWires baseEnv st1.wires) = b.eval (evalWires baseEnv st0.wires)) :
    let (res, st') := (do intern (ctor (← cseRewrite a) (← cseRewrite b))).run st
    stateGoodP P baseEnv st' ∧ stateExt st st' ∧ exprSafeP P st'.wires res ∧
      res.eval (evalWires baseEnv st'.wires) = (ctor a b).eval (evalWires baseEnv st.wires) := by
  dsimp only [StateT.run, bind, StateT.bind]
  have ha := iha st hGood hSafeA
  cases hra : (cseRewrite a) st with
  | mk a' st1 =>
    simp only [StateT.run] at ha; rw [hra] at ha; dsimp only at ha ⊢
    rcases ha with ⟨hG1, hE01, hSa', hEvA⟩
    have hb := ihb st1 hG1 (exprSafe_mono hSafeB (stateExt_sub hE01))
    cases hrb : (cseRewrite b) st1 with
    | mk b' st2 =>
      simp only [StateT.run] at hb; rw [hrb] at hb; dsimp only at hb ⊢
      rcases hb with ⟨hG2, hE12, hSb', hEvB⟩
      have hSa2 : exprSafeP P st2.wires a' := exprSafe_mono hSa' (stateExt_sub hE12)
      have hSc : exprSafeP P st2.wires (ctor a' b') := fun p hp => by
        rw [hFree] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hSa2 p h1
        · exact hSb' p h2
      have hi := intern_sound baseEnv (ctor a' b') st2 hG2 hSc
      cases hri : (intern (ctor a' b')) st2 with
      | mk r st3 =>
        simp only [StateT.run] at hi; rw [hri] at hi; dsimp only at hi ⊢
        rcases hi with ⟨hG3, hE23, hSr, hEvR⟩
        have hAeq := (eval_preserved_by_ext baseEnv hE12 hSa').trans hEvA
        have hBeq := hEvB.trans (eval_preserved_by_ext baseEnv hE01 hSafeB)
        exact ⟨hG3, stateExt_trans (stateExt_trans hE01 hE12) hE23, hSr, hEvR.trans (hEval _ _ a' b' a b hAeq hBeq)⟩

/-- **Main Structural Soundness Theorem for Total Collision-Free DAG CSE (`cseRewrite_sound`)**:
    For every well-scoped `HExpr t` and good `CSEState`, `cseRewrite` preserves state
    well-formedness, monotonically extends the hoisted wire table, and produces an
    expression that evaluates **bit-for-bit identically** under `evalWires baseEnv st'.wires`! -/
theorem cseRewrite_sound {P : String → Prop} (baseEnv : HEnv) {t : HType} (e : HExpr t) (st : CSEState)
    (hGood : stateGoodP P baseEnv st) (hSafe : exprSafeP P st.wires e) :
    let (res, st') := (cseRewrite e).run st
    stateGoodP P baseEnv st' ∧ stateExt st st' ∧ exprSafeP P st'.wires res ∧
      res.eval (evalWires baseEnv st'.wires) = e.eval (evalWires baseEnv st.wires) := by
  induction e generalizing st with
  | litBit _ => exact ⟨hGood, stateExt_refl st, hSafe, rfl⟩
  | litBV _ => exact ⟨hGood, stateExt_refl st, hSafe, rfl⟩
  | ref _ _ => exact ⟨hGood, stateExt_refl st, hSafe, rfl⟩
  | bNot a iha =>
    exact cseUnary_sound baseEnv .bNot a st hGood hSafe (fun _ => rfl) (fun _ _ _ _ h => by simp [HExpr.eval, h]) (iha st hGood hSafe)
  | bvNot a iha =>
    exact cseUnary_sound baseEnv .bvNot a st hGood hSafe (fun _ => rfl) (fun _ _ _ _ h => by simp [HExpr.eval, h]) (iha st hGood hSafe)
  | bvSlice a lo l iha =>
    exact cseUnary_sound baseEnv (fun x => .bvSlice x lo l) a st hGood hSafe (fun _ => rfl) (fun _ _ _ _ h => by simp [HExpr.eval, h]) (iha st hGood hSafe)
  | bvZext a ow iha =>
    exact cseUnary_sound baseEnv (fun x => .bvZext x ow) a st hGood hSafe (fun _ => rfl) (fun _ _ _ _ h => by simp [HExpr.eval, h]) (iha st hGood hSafe)
  | bvSext a ow iha =>
    exact cseUnary_sound baseEnv (fun x => .bvSext x ow) a st hGood hSafe (fun _ => rfl) (fun _ _ _ _ h => by simp [HExpr.eval, h]) (iha st hGood hSafe)
  | vecGet a idx iha =>
    exact cseUnary_sound baseEnv (fun x => .vecGet x idx) a st hGood hSafe (fun _ => rfl) (fun _ _ _ _ h => by simp [HExpr.eval, h]) (iha st hGood hSafe)
  | bAnd a b iha ihb =>
    exact cseBin_sound baseEnv .bAnd a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bOr a b iha ihb =>
    exact cseBin_sound baseEnv .bOr a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bXor a b iha ihb =>
    exact cseBin_sound baseEnv .bXor a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvAdd a b iha ihb =>
    exact cseBin_sound baseEnv .bvAdd a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvSub a b iha ihb =>
    exact cseBin_sound baseEnv .bvSub a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvMul a b iha ihb =>
    exact cseBin_sound baseEnv .bvMul a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvAnd a b iha ihb =>
    exact cseBin_sound baseEnv .bvAnd a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvOr a b iha ihb =>
    exact cseBin_sound baseEnv .bvOr a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvXor a b iha ihb =>
    exact cseBin_sound baseEnv .bvXor a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvShl a b iha ihb =>
    exact cseBin_sound baseEnv .bvShl a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvShr a b iha ihb =>
    exact cseBin_sound baseEnv .bvShr a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvAshr a b iha ihb =>
    exact cseBin_sound baseEnv .bvAshr a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvEq a b iha ihb =>
    exact cseBin_sound baseEnv .bvEq a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvUlt a b iha ihb =>
    exact cseBin_sound baseEnv .bvUlt a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvSlt a b iha ihb =>
    exact cseBin_sound baseEnv .bvSlt a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | bvCat a b iha ihb =>
    exact cseBin_sound baseEnv .bvCat a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | vecIdx hn a b iha ihb =>
    exact cseBin_sound baseEnv (.vecIdx hn) a b st hGood (fun p hp => hSafe p (List.mem_append_left _ hp)) (fun p hp => hSafe p (List.mem_append_right _ hp)) (fun _ _ => rfl) (fun _ _ _ _ _ _ h1 h2 => by simp [HExpr.eval, h1, h2]) iha ihb
  | mux c a b ihc iha ihb =>
    dsimp only [cseRewrite, StateT.run, bind, StateT.bind]
    have hSafeC : exprSafeP P st.wires c := fun p hp => hSafe p (List.mem_append_left _ (List.mem_append_left _ hp))
    have hSafeA : exprSafeP P st.wires a := fun p hp => hSafe p (List.mem_append_left _ (List.mem_append_right _ hp))
    have hSafeB : exprSafeP P st.wires b := fun p hp => hSafe p (List.mem_append_right _ hp)
    have hc := ihc st hGood hSafeC
    cases hrc : (cseRewrite c) st with
    | mk c' st1 =>
      simp only [StateT.run] at hc; rw [hrc] at hc; dsimp only at hc ⊢
      rcases hc with ⟨hG1, hE01, hSc', hEvC⟩
      have ha := iha st1 hG1 (exprSafe_mono hSafeA (stateExt_sub hE01))
      cases hra : (cseRewrite a) st1 with
      | mk a' st2 =>
        simp only [StateT.run] at ha; rw [hra] at ha; dsimp only at ha ⊢
        rcases ha with ⟨hG2, hE12, hSa', hEvA⟩
        have hE02 := stateExt_trans hE01 hE12
        have hb := ihb st2 hG2 (exprSafe_mono hSafeB (stateExt_sub hE02))
        cases hrb : (cseRewrite b) st2 with
        | mk b' st3 =>
          simp only [StateT.run] at hb; rw [hrb] at hb; dsimp only at hb ⊢
          rcases hb with ⟨hG3, hE23, hSb', hEvB⟩
          have hE13 := stateExt_trans hE12 hE23
          have hSc3 := exprSafe_mono hSc' (stateExt_sub hE13)
          have hSa3 := exprSafe_mono hSa' (stateExt_sub hE23)
          have hSafeM : exprSafeP P st3.wires (.mux c' a' b') := fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · rcases List.mem_append.mp h1 with h3 | h4
              · exact hSc3 p h3
              · exact hSa3 p h4
            · exact hSb' p h2
          have hi := intern_sound baseEnv (.mux c' a' b') st3 hG3 hSafeM
          cases hri : (intern (.mux c' a' b')) st3 with
          | mk r st4 =>
            simp only [StateT.run] at hi; rw [hri] at hi; dsimp only at hi ⊢
            rcases hi with ⟨hG4, hE34, hSr, hEvR⟩
            refine ⟨hG4, stateExt_trans (stateExt_trans hE02 hE23) hE34, hSr, ?_⟩
            have hCeq := (eval_preserved_by_ext baseEnv hE13 hSc').trans hEvC
            have hAeq := (eval_preserved_by_ext baseEnv hE23 hSa').trans (hEvA.trans (eval_preserved_by_ext baseEnv hE01 hSafeA))
            have hBeq := hEvB.trans (eval_preserved_by_ext baseEnv hE02 hSafeB)
            rw [hEvR]; simp only [HExpr.eval, hCeq, hAeq, hBeq]
  | vecLit elems ih =>
    dsimp only [cseRewrite, StateT.run, bind, StateT.bind, pure, StateT.pure]
    have hSafeEl : ∀ i, exprSafeP P st.wires (elems i) := fun i p hp =>
      hSafe p (by simp only [HExpr.freeRefs, List.mem_flatMap]; exact ⟨i, List.mem_finRange i, hp⟩)
    have hm := mapFinM_sound baseEnv _ elems st hGood hSafeEl ih
    cases hrm : (mapFinM _ (fun i => cseRewrite (elems i))) st with
    | mk elems' st1 =>
      simp only [StateT.run] at hm; rw [hrm] at hm; dsimp only at hm ⊢
      rcases hm with ⟨hG1, hE01, hSe', hEvE⟩
      refine ⟨hG1, hE01, ?_, ?_⟩
      · intro p hp; simp only [HExpr.freeRefs, List.mem_flatMap] at hp
        rcases hp with ⟨i, _, hpi⟩; exact hSe' i p hpi
      · simp only [HExpr.eval]; funext i; exact hEvE i

/-- Run collision-free automatic DAG CSE on a standalone expression, returning `(hoistedWires, rootExpr)`. -/
def cseExpr {t : HType} (e : HExpr t) : List WireDecl × HExpr t :=
  let (root, st) := (cseRewrite e.opt).run {}
  (st.wires, root)

/-- **End-to-End Soundness of Collision-Free Automatic DAG CSE (`cseExpr_sound`)**:
    For ANY user expression `e : HExpr t` (not referencing internal `_cse_` wires) and
    ANY hardware environment `env`, optimizing + hoisting common subexpressions via
    `cseExpr e` evaluates **100% bit-for-bit identically** to `e.eval env`! -/
theorem cseExpr_sound {t : HType} (e : HExpr t) (env : HEnv)
    (hFresh : ∀ p ∈ e.opt.freeRefs, ¬hasCsePrefix p.1) :
    let (ws, root) := cseExpr e
    root.eval (evalWires env ws) = e.eval env := by
  unfold cseExpr
  have hGood0 : stateGood env ({} : CSEState) :=
    ⟨(by intro _ h; cases h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
  have hSafe0 : exprSafe ({} : CSEState).wires e.opt := fun p hp => Or.inl ⟨hFresh p hp, trivial⟩
  have h := cseRewrite_sound env e.opt {} hGood0 hSafe0
  cases hr : (cseRewrite e.opt) {} with
  | mk root st =>
    simp only [StateT.run] at h ⊢; rw [hr] at h ⊢; dsimp only at h ⊢
    rw [h.2.2.2]
    exact LambdaHDL.Proofs.eval_opt env e

/-- Rewrite a single `WireDecl` in `CSEM`, returning `(hoisted ++ [rewrittenWire])` in strict topological order. -/
def cseWireDecl (w : WireDecl) : CSEM (List WireDecl) := do
  let prevLen := (← get).wires.length
  let e' ← cseRewrite w.expr.opt
  let added := (← get).wires.drop prevLen
  return added ++ [{ w with expr := e' }]

/-- Soundness of single-wire DAG CSE (`cseWireDecl_sound`):
    Evaluating the emitted hoisted wires + rewritten wire from `env` preserves `w.name`'s
    exact value (`w.expr.eval env`) AND leaves every other non-`_cse_` signal unchanged! -/
theorem cseWireDecl_sound (w : WireDecl) (env : HEnv) (id0 : Nat)
    (hFresh : ∀ p ∈ w.expr.opt.freeRefs, ¬hasCsePrefix p.1) :
    let (ws, _) := (cseWireDecl w).run { nextId := id0 }
    (evalWires env ws).lookup w.ty w.name = w.expr.eval env ∧
    (∀ t nm, ¬hasCsePrefix nm → nm ≠ w.name → (evalWires env ws).lookup t nm = env.lookup t nm) := by
  unfold cseWireDecl
  have hGood0 : stateGood env ({ nextId := id0, wires := [] } : CSEState) :=
    ⟨(by intro _ h; cases h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
  have hSafe0 : exprSafe ({ nextId := id0, wires := [] } : CSEState).wires w.expr.opt :=
    fun p hp => Or.inl ⟨hFresh p hp, trivial⟩
  have h := cseRewrite_sound env w.expr.opt { nextId := id0, wires := [] } hGood0 hSafe0
  cases hr : (cseRewrite w.expr.opt) { nextId := id0, wires := [] } with
  | mk e' st =>
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, List.length_nil, List.drop_zero] at h ⊢
    rw [hr] at h ⊢
    dsimp only at h ⊢
    rcases h with ⟨hGood1, _, _, hEv⟩
    rw [evalWires_append]
    change ((evalWires env st.wires).setVal (t := w.ty) w.name (e'.eval (evalWires env st.wires))).lookup w.ty w.name =
        w.expr.eval env ∧
      ∀ t nm, ¬hasCsePrefix nm → nm ≠ w.name →
        ((evalWires env st.wires).setVal (t := w.ty) w.name (e'.eval (evalWires env st.wires))).lookup t nm =
          env.lookup t nm
    constructor
    · rw [lookup_setVal_self, hEv]
      exact LambdaHDL.Proofs.eval_opt env w.expr
    · intro t nm hNmFresh hNe
      rw [lookup_setVal_ne _ w.name nm _ hNe]
      have hOut : ∀ (ws : List WireDecl) (e0 : HEnv),
          (∀ w0 ∈ ws, hasCsePrefix w0.name) →
          (evalWires e0 ws).lookup t nm = e0.lookup t nm := by
        intro ws
        induction ws with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro e0 hx
          change (evalWires (e0.setVal (t := x.ty) x.name (x.expr.eval e0)) xs).lookup t nm = e0.lookup t nm
          rw [ih _ (fun y hy => hx y (List.mem_cons_of_mem x hy))]
          have hneX : nm ≠ x.name := fun heq => hNmFresh (heq ▸ hx x List.mem_cons_self)
          exact lookup_setVal_ne e0 x.name nm _ hneX
      exact hOut st.wires env hGood1.1

/-- Apply collision-free automatic DAG CSE across a list of `OutAssign`s against a shared `CSEState`. -/
def cseOutList : List OutAssign → CSEM (List OutAssign)
  | [] => return []
  | o :: rest => do
    let e' ← cseRewrite o.expr.opt
    let rest' ← cseOutList rest
    return { o with expr := e' } :: rest'

/-- **Multi-Output DAG CSE Preservation (`cseOutList_sound`)**:
    Hoisting shared subexpressions across ALL outputs `os` of a combinational module preserves
    **100% bit-for-bit identical evaluation of EVERY output** in `os`! -/
theorem cseOutList_sound (os : List OutAssign) (env : HEnv) (st0 : CSEState)
    (hGood : stateGood env st0)
    (hFresh : ∀ o ∈ os, ∀ p ∈ o.expr.opt.freeRefs, ¬hasCsePrefix p.1) :
    let (os', st1) := (cseOutList os).run st0
    stateGood env st1 ∧ stateExt st0 st1 ∧
    ∀ acc : HEnv,
      os'.foldl (fun (e : HEnv) o => e.setVal (t := o.ty) o.name (o.expr.eval (evalWires env st1.wires))) acc =
      os.foldl  (fun (e : HEnv) o => e.setVal (t := o.ty) o.name (o.expr.eval env)) acc := by
  induction os generalizing st0 with
  | nil =>
    simp only [cseOutList, StateT.run, pure, StateT.pure, List.foldl_nil]
    exact ⟨hGood, stateExt_refl st0, fun _ => trivial⟩
  | cons o rest ih =>
    simp only [cseOutList, StateT.run, bind, StateT.bind, pure, StateT.pure]
    have hSafeO : exprSafe st0.wires o.expr.opt :=
      fun p hp => Or.inl ⟨hFresh o List.mem_cons_self p hp, trivial⟩
    have ho := cseRewrite_sound env o.expr.opt st0 hGood hSafeO
    cases hr : (cseRewrite o.expr.opt) st0 with
    | mk e' st1 =>
      simp only [StateT.run] at ho; rw [hr] at ho; dsimp only at ho
      rcases ho with ⟨hG1, hE01, hSe', hEvO⟩
      have hRest := ih st1 hG1 (fun x hx => hFresh x (List.mem_cons_of_mem o hx))
      cases hrr : (cseOutList rest) st1 with
      | mk rest' st2 =>
        simp only [StateT.run] at hRest ⊢; rw [hrr] at hRest ⊢; dsimp only at hRest ⊢
        rcases hRest with ⟨hG2, hE12, hFold⟩
        refine ⟨hG2, stateExt_trans hE01 hE12, fun acc => ?_⟩
        simp only [List.foldl_cons]
        have hSt0Fresh : o.expr.opt.eval (evalWires env st0.wires) = o.expr.opt.eval env :=
          eval_evalWires_of_fresh env st0.wires o.expr.opt fun w hw ty hmem =>
            hFresh o List.mem_cons_self (w.name, ty) hmem (hGood.1 w hw)
        have hEqO : e'.eval (evalWires env st2.wires) = o.expr.eval env := by
          rw [eval_preserved_by_ext env hE12 hSe', hEvO, hSt0Fresh]
          exact LambdaHDL.Proofs.eval_opt env o.expr
        rw [hEqO]
        exact hFold _

/-- Rewrite a wire list in order against one shared `CSEState`, emitting each wire's newly
    hoisted `_cse_*` wires immediately before the rewritten wire. -/
def cseWireList : List WireDecl → CSEM (List WireDecl)
  | [] => return []
  | w :: rest => do
    let ws ← cseWireDecl w
    let rest' ← cseWireList rest
    return ws ++ rest'

/-- The stateful part of `cseModule`: rewrite all wires, then all outputs, against one shared
    hoisting table; output-hoisted wires are appended after the rewritten wire list. -/
def cseAction (m : HModule) : CSEM (List WireDecl × List OutAssign) := do
  let emittedWires ← cseWireList m.wires
  let prevOutLen := (← get).wires.length
  let newOuts ← cseOutList m.outputs
  let addedOutWires := (← get).wires.drop prevOutLen
  return (emittedWires ++ addedOutWires, newOuts)

/-- First `_cse_` index not used by any input, register, wire or output name of `m`. -/
def cseInitNextId (m : HModule) : Nat :=
  let usedNames : List String :=
    m.inputs.map (·.name) ++ m.regs.map (·.name) ++ m.wires.map (·.name) ++ m.outputs.map (·.name)
  usedNames.foldl (fun acc nm =>
    if nm.startsWith "_cse_" then
      match (nm.drop 5).toNat? with
      | some k => max acc (k + 1)
      | none => max acc (acc + 1)
    else acc) 0

/-- Apply collision-free automatic DAG CSE across all wires and outputs of an `HModule`,
    preserving topological wire ordering (every hoisted `_cse_*` wire is emitted immediately
    before the wire or output that references it) and starting IDs past any existing `_cse_` names!
    Soundness: `CSEModule.stepModule_cseModule_eq`. -/
def cseModule (m : HModule) : HModule :=
  let r := (cseAction m).run { nextId := cseInitNextId m }
  { m with wires := r.1.1, outputs := r.1.2 }

end LambdaHDL.DAG
