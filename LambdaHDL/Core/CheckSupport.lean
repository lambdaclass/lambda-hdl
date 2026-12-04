import Std.Data.HashMap
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module

/-!
# Combinational support and cycle detection for the checker (`LambdaHDL.Core.CheckSupport`)

`Check.combOutputSupport`, `Check.subOutputDeps` and `Check.wireAcyclic` (the combinational
cycle check run by `Check.checkModule`) are written once, generic over a finite-map
implementation (`MapImpl`), and instantiated twice:

* with association lists (`assocImpl`). This is the definition: the kernel can evaluate it, so
  `Check.checkDesign d = .ok ()` is provable by `decide +kernel` / `rfl`;
* with `Std.HashMap` (`hashImpl`), which the compiled code runs. `String.hash` is an opaque
  `@[extern]`, so the kernel cannot evaluate it.

Both instances satisfy `MapImpl.Lawful` (`get?` of `insert`), and every function here only reads
its maps through `get?`, so the two instances give equal results (`combOutputSupportWith_eq`,
`subOutputDepsWith_eq`, `wireAcyclicWith_eq`). The `@[csimp]` lemmas at the end swap the hash-map
versions in for compiled code, the same pattern as `stepModule`.

Sets are maps to `Unit`. Sets that are iterated (the support of a node) are kept as a list in
insertion order next to the membership map, so the iteration order is the same in both
instances.
-/

namespace LambdaHDL.Check

open LambdaHDL

/-- A finite-map implementation: `get?` of `insert` is all the algorithms below observe. -/
structure MapImpl where
  Map : (κ : Type) → [BEq κ] → [Hashable κ] → Type → Type
  empty : {κ β : Type} → [BEq κ] → [Hashable κ] → Map κ β
  insert : {κ β : Type} → [BEq κ] → [Hashable κ] → Map κ β → κ → β → Map κ β
  get? : {κ β : Type} → [BEq κ] → [Hashable κ] → Map κ β → κ → Option β

/-- The map laws, for keys with lawful equality. -/
structure MapImpl.Lawful (I : MapImpl) : Prop where
  get?_empty : ∀ {κ β : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (k : κ),
    I.get? (I.empty : I.Map κ β) k = none
  get?_insert : ∀ {κ β : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (m : I.Map κ β) (k : κ)
    (v : β) (k' : κ), I.get? (I.insert m k v) k' = if k == k' then some v else I.get? m k'

/-- Replace-or-append insertion into an association list. -/
def assocInsert {κ β : Type} [BEq κ] : List (κ × β) → κ → β → List (κ × β)
  | [], k, v => [(k, v)]
  | (k', v') :: t, k, v => if k' == k then (k, v) :: t else (k', v') :: assocInsert t k v

/-- Association-list lookup. -/
def assocGet? {κ β : Type} [BEq κ] : List (κ × β) → κ → Option β
  | [], _ => none
  | (k', v') :: t, k => if k' == k then some v' else assocGet? t k

/-- Association lists: the reference instance, evaluable by the kernel. -/
def assocImpl : MapImpl where
  Map κ _ _ β := List (κ × β)
  empty := []
  insert m k v := assocInsert m k v
  get? m k := assocGet? m k

/-- `Std.HashMap`: the instance compiled code runs. -/
def hashImpl : MapImpl where
  Map κ _ _ β := Std.HashMap κ β
  empty := {}
  insert m k v := m.insert k v
  get? m k := m.get? k

theorem assocGet?_assocInsert {κ β : Type} [BEq κ] [LawfulBEq κ] (m : List (κ × β)) (k : κ)
    (v : β) (k' : κ) :
    assocGet? (assocInsert m k v) k' = if k == k' then some v else assocGet? m k' := by
  induction m with
  | nil => simp [assocInsert, assocGet?]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak; by_cases h : a = k' <;> simp [assocInsert, assocGet?, h]
    · simp only [assocInsert, beq_iff_eq, hak, ↓reduceIte, assocGet?, ih]
      by_cases h1 : a = k' <;> by_cases h2 : k = k' <;> simp_all

theorem assocImpl_lawful : assocImpl.Lawful where
  get?_empty _ := rfl
  get?_insert m k v k' := assocGet?_assocInsert m k v k'

theorem hashImpl_lawful : hashImpl.Lawful where
  get?_empty _ := Std.HashMap.get?_emptyWithCapacity
  get?_insert _ _ _ _ := Std.HashMap.get?_insert

section Generic

variable (I : MapImpl)

/-- Support of a node, kept as (elements, newest first; membership). -/
abbrev OSet := List String × I.Map String Unit

/-- Add `d` to a support set unless it is already there. -/
def osAdd (acc : OSet I) (d : String) : OSet I :=
  if (I.get? acc.2 d).isSome then acc else (d :: acc.1, I.insert acc.2 d ())

/-- The membership map of a list. -/
def setOf (l : List String) : I.Map String Unit :=
  l.foldl (fun s d => I.insert s d ()) I.empty

/-- Add what reference `r` depends on: `r` itself if it is an input, else the current support of
    node `r` (nothing if `r` is not a node yet, e.g. a register). -/
def refDeps (inputs : I.Map String Unit) (tbl : I.Map String (List String)) (acc : OSet I)
    (r : String) : OSet I :=
  if (I.get? inputs r).isSome then osAdd I acc r
  else match I.get? tbl r with
    | some ds => ds.foldl (osAdd I) acc
    | none => acc

/-- Recompute one node's support in place (Gauss-Seidel); the flag records any change. -/
def nodeStep (inputs : I.Map String Unit) (st : Bool × I.Map String (List String))
    (node : String × List String) : Bool × I.Map String (List String) :=
  let prev := (I.get? st.2 node.1).getD []
  let cur := node.2.foldl (refDeps I inputs st.2) (prev, setOf I prev)
  if cur.1.length != prev.length then (true, I.insert st.2 node.1 cur.1) else st

/-- At most `n` rounds over all nodes, stopping after the first round that changes nothing. -/
def supRounds (inputs : I.Map String Unit) (nodes : List (String × List String)) :
    Nat → I.Map String (List String) → I.Map String (List String)
  | 0, t => t
  | n + 1, t =>
    let st := nodes.foldl (nodeStep I inputs) (false, t)
    if st.1 then supRounds inputs nodes n st.2 else st.2

/-- Child support cache: which child modules were looked up (`true`: found), and the support of
    each `(child module, output port)`. -/
abbrev SupCache := I.Map String Bool × I.Map (String × String) (List String)

/-- Look `sub`'s module up once and cache its output support (computed by `rec`). -/
def cacheAdd (rec : HModule → List (String × List String)) (lookupMod : String → Option HModule)
    (c : SupCache I) (sub : SubModInst) : SupCache I :=
  if (I.get? c.1 sub.moduleName).isSome then c
  else match lookupMod sub.moduleName with
    | none => (I.insert c.1 sub.moduleName false, c.2)
    | some cm =>
      (I.insert c.1 sub.moduleName true,
        (rec cm).foldl (fun t x => I.insert t (sub.moduleName, x.1) x.2) c.2)

/-- Input ports of `sub`'s child that output `o` depends on, from the cache (every input port if
    the child is unknown). -/
def cachePorts (c : SupCache I) (sub : SubModInst) (o : String) : List String :=
  match I.get? c.1 sub.moduleName with
  | some true => (I.get? c.2 (sub.moduleName, o)).getD []
  | _ => sub.inWires.map (·.portName)

end Generic

/-- Fuel exhausted: every child output depends on every child input. -/
def allPorts (sub : SubModInst) (_ : String) : List String := sub.inWires.map (·.portName)

/-- Per-port nodes `(<inst>_<out>, referenced parent signals)` of the submodule instances of `m`,
    given the input ports each child output depends on. -/
def subNodes (m : HModule) (ports : SubModInst → String → List String) :
    List (String × List String) :=
  m.submods.flatMap fun sub => sub.outPorts.map fun op =>
    let ps := ports sub op.name
    (sub.instName ++ "_" ++ op.name,
      (sub.inWires.filter fun iw => ps.contains iw.portName).flatMap fun iw =>
        iw.expr.freeRefs.map (·.1))

/-- `combLUT` read-port nodes `(<mem>_rdata, address references)`. -/
def combMemNodes (m : HModule) : List (String × List String) :=
  m.mems.flatMap fun mem =>
    match mem.kind with
    | .combLUT =>
      (mem.name ++ "_rdata", mem.rAddr.freeRefs.map (·.1)) ::
        mem.extraReads.map fun rp => (s!"{mem.name}_{rp.suffix}_rdata", rp.rAddr.freeRefs.map (·.1))
    | .syncBRAM => []

/-- The nodes of the support analysis: wires, `combLUT` read ports, submodule outputs. -/
def supportNodes (m : HModule) (ports : SubModInst → String → List String) :
    List (String × List String) :=
  ((m.wires.map fun w => (w.name, w.expr.freeRefs.map (·.1))) ++ combMemNodes m ++
    subNodes m ports).map fun (nm, refs) => (nm, refs.eraseDups)

section Generic

variable (I : MapImpl)

/-- Output support of `m`, given the ports each child output depends on. -/
def supportCore (m : HModule) (ports : SubModInst → String → List String) :
    List (String × List String) :=
  let nodes := supportNodes m ports
  let inputs := m.inputs.foldl (fun s p => I.insert s p.name ()) I.empty
  let tbl := supRounds I inputs nodes (nodes.length + 1) I.empty
  m.outputs.map fun o =>
    (o.name, (o.expr.freeRefs.foldl (fun acc p => refDeps I inputs tbl acc p.1) ([], I.empty)).1.reverse)

/-- `combOutputSupport` over the map implementation `I`. -/
def combOutputSupportWith : Nat → (String → Option HModule) → HModule → List (String × List String)
  | 0, _, m => supportCore I m allPorts
  | fuel + 1, lookupMod, m =>
    supportCore I m (cachePorts I
      (m.submods.foldl (cacheAdd I (combOutputSupportWith fuel lookupMod) lookupMod) (I.empty, I.empty)))

/-- `subOutputDeps` over the map implementation `I`. -/
def subOutputDepsWith (m : HModule) (lookupMod : String → Option HModule) :
    Nat → List (String × List String)
  | 0 => subNodes m allPorts
  | fuel + 1 =>
    subNodes m (cachePorts I
      (m.submods.foldl (cacheAdd I (combOutputSupportWith I fuel lookupMod) lookupMod) (I.empty, I.empty)))

/-- Peel nodes whose dependencies are all resolved until none are left (`.ok`) or none can be
    peeled (a combinational cycle). -/
def peelWith (modName : String) :
    Nat → I.Map String Unit → List (String × List String) → Except String Unit
  | 0, _, remaining =>
    if remaining.isEmpty then .ok ()
    else .error s!"[{modName}] Combinational cycle detected involving: {String.intercalate ", " (remaining.map (·.1))}"
  | fuel + 1, resolved, remaining =>
    if remaining.isEmpty then .ok ()
    else
      let ready := remaining.filter fun x => x.2.all fun d => (I.get? resolved d).isSome
      if ready.isEmpty then
        .error s!"[{modName}] Combinational cycle detected involving: {String.intercalate ", " (remaining.map (·.1))}"
      else
        let resolved' := ready.foldl (fun s x => I.insert s x.1 ()) resolved
        let remaining' := remaining.filter fun x => !(I.get? resolved' x.1).isSome
        peelWith modName fuel resolved' remaining'

/-- Cycle check over the given dependency nodes (dependencies on non-nodes are dropped). -/
def peelAll (modName : String) (rawNodes : List (String × List String)) : Except String Unit :=
  let nodeSet := rawNodes.foldl (fun s x => I.insert s x.1 ()) I.empty
  let allNodes := rawNodes.map fun x =>
    (x.1, (x.2.filter fun d => (I.get? nodeSet d).isSome).eraseDups)
  peelWith I modName (allNodes.length + 1) I.empty allNodes

/-- Wire nodes `(name, references)`. -/
def wireNodes (m : HModule) : List (String × List String) :=
  m.wires.map fun w => (w.name, w.expr.freeRefs.map (·.1))

/-- `wireAcyclic` over the map implementation `I`. -/
def wireAcyclicWith (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    Except String Unit :=
  peelAll I m.name (wireNodes m ++ combMemNodes m ++ subOutputDepsWith I m lookupMod fuel)

end Generic

/-! ## The two instances agree -/

section Agree

variable {I J : MapImpl}

/-- Two maps (of different implementations) with the same lookups. -/
def MRel (I J : MapImpl) {κ β : Type} [BEq κ] [Hashable κ] (a : I.Map κ β) (b : J.Map κ β) :
    Prop :=
  ∀ k, I.get? a k = J.get? b k

theorem MRel.empty (hI : I.Lawful) (hJ : J.Lawful) {κ β : Type} [BEq κ] [Hashable κ]
    [LawfulBEq κ] : MRel I J (I.empty : I.Map κ β) (J.empty : J.Map κ β) := by
  intro k; rw [hI.get?_empty, hJ.get?_empty]

theorem MRel.insert (hI : I.Lawful) (hJ : J.Lawful) {κ β : Type} [BEq κ] [Hashable κ]
    [LawfulBEq κ] {a : I.Map κ β} {b : J.Map κ β} (h : MRel I J a b) (k : κ) (v : β) :
    MRel I J (I.insert a k v) (J.insert b k v) := by
  intro k'; rw [hI.get?_insert, hJ.get?_insert, h k']

theorem foldl_rel {α σ τ : Type} (R : σ → τ → Prop) (f : σ → α → σ) (g : τ → α → τ)
    (h : ∀ s t a, R s t → R (f s a) (g t a)) :
    ∀ (l : List α) (s : σ) (t : τ), R s t → R (l.foldl f s) (l.foldl g t)
  | [], _, _, hst => hst
  | a :: l, s, t, hst => foldl_rel R f g h l _ _ (h s t a hst)

/-- Related support sets: same element list, same membership. -/
def ORel (I J : MapImpl) (a : OSet I) (b : OSet J) : Prop := a.1 = b.1 ∧ MRel I J a.2 b.2

theorem osAdd_rel (hI : I.Lawful) (hJ : J.Lawful) {a : OSet I} {b : OSet J} (h : ORel I J a b)
    (d : String) : ORel I J (osAdd I a d) (osAdd J b d) := by
  unfold osAdd; rw [h.2 d]
  split
  · exact h
  · exact ⟨by rw [h.1], h.2.insert hI hJ d ()⟩

theorem setOf_rel (hI : I.Lawful) (hJ : J.Lawful) (l : List String) :
    MRel I J (setOf I l) (setOf J l) :=
  foldl_rel (MRel I J) _ _ (fun _ _ d h => h.insert hI hJ d ()) l _ _ (MRel.empty hI hJ)

theorem refDeps_rel (hI : I.Lawful) (hJ : J.Lawful) {inI : I.Map String Unit}
    {inJ : J.Map String Unit} (hin : MRel I J inI inJ) {tI : I.Map String (List String)}
    {tJ : J.Map String (List String)} (ht : MRel I J tI tJ) {a : OSet I} {b : OSet J}
    (h : ORel I J a b) (r : String) : ORel I J (refDeps I inI tI a r) (refDeps J inJ tJ b r) := by
  unfold refDeps; rw [hin r, ht r]
  split
  · exact osAdd_rel hI hJ h r
  · split
    · exact foldl_rel (ORel I J) _ _ (fun _ _ d h => osAdd_rel hI hJ h d) _ _ _ h
    · exact h

theorem nodeStep_rel (hI : I.Lawful) (hJ : J.Lawful) {inI : I.Map String Unit}
    {inJ : J.Map String Unit} (hin : MRel I J inI inJ) {s : Bool × I.Map String (List String)}
    {t : Bool × J.Map String (List String)} (hst : s.1 = t.1 ∧ MRel I J s.2 t.2)
    (node : String × List String) :
    (nodeStep I inI s node).1 = (nodeStep J inJ t node).1 ∧
      MRel I J (nodeStep I inI s node).2 (nodeStep J inJ t node).2 := by
  have hc := foldl_rel (ORel I J) _ _ (fun _ _ r ho => refDeps_rel hI hJ hin hst.2 ho r) node.2
    ((I.get? s.2 node.1).getD [], setOf I ((I.get? s.2 node.1).getD []))
    ((J.get? t.2 node.1).getD [], setOf J ((J.get? t.2 node.1).getD []))
    (by rw [hst.2 node.1]; exact ⟨rfl, setOf_rel hI hJ _⟩)
  unfold nodeStep
  simp only
  rw [hc.1, hst.2 node.1]
  split
  · exact ⟨rfl, MRel.insert hI hJ hst.2 _ _⟩
  · exact hst

theorem supRounds_rel (hI : I.Lawful) (hJ : J.Lawful) {inI : I.Map String Unit}
    {inJ : J.Map String Unit} (hin : MRel I J inI inJ) (nodes : List (String × List String)) :
    ∀ (n : Nat) (tI : I.Map String (List String)) (tJ : J.Map String (List String)),
      MRel I J tI tJ → MRel I J (supRounds I inI nodes n tI) (supRounds J inJ nodes n tJ)
  | 0, _, _, h => h
  | n + 1, tI, tJ, h => by
    have hs := foldl_rel (fun (s : Bool × I.Map String (List String)) t =>
        s.1 = t.1 ∧ MRel I J s.2 t.2) _ _ (fun _ _ nd h => nodeStep_rel hI hJ hin h nd) nodes
      (false, tI) (false, tJ) ⟨rfl, h⟩
    simp only [supRounds]
    rw [hs.1]
    split
    · exact supRounds_rel hI hJ hin nodes n _ _ hs.2
    · exact hs.2

theorem supportCore_eq (hI : I.Lawful) (hJ : J.Lawful) (m : HModule)
    (ports : SubModInst → String → List String) : supportCore I m ports = supportCore J m ports := by
  unfold supportCore
  simp only
  have hin : MRel I J (m.inputs.foldl (fun s p => I.insert s p.name ()) I.empty)
      (m.inputs.foldl (fun s p => J.insert s p.name ()) J.empty) :=
    foldl_rel (MRel I J) _ _ (fun _ _ p h => h.insert hI hJ p.name ()) _ _ _ (MRel.empty hI hJ)
  have ht := supRounds_rel hI hJ hin (supportNodes m ports) ((supportNodes m ports).length + 1)
    _ _ (MRel.empty hI hJ)
  apply List.map_congr_left
  intro o _
  have ho := foldl_rel (ORel I J) _ _ (fun _ _ p h => refDeps_rel hI hJ hin ht h p.1)
    o.expr.freeRefs ([], I.empty) ([], J.empty) ⟨rfl, MRel.empty hI hJ⟩
  rw [ho.1]

/-- Related caches: both maps have the same lookups. -/
def CRel (I J : MapImpl) (a : SupCache I) (b : SupCache J) : Prop :=
  MRel I J a.1 b.1 ∧ MRel I J a.2 b.2

theorem cacheAdd_rel (hI : I.Lawful) (hJ : J.Lawful) (rec : HModule → List (String × List String))
    (lookupMod : String → Option HModule) {a : SupCache I} {b : SupCache J} (h : CRel I J a b)
    (sub : SubModInst) : CRel I J (cacheAdd I rec lookupMod a sub) (cacheAdd J rec lookupMod b sub) := by
  unfold cacheAdd; rw [h.1 sub.moduleName]
  split
  · exact h
  · split
    · exact ⟨h.1.insert hI hJ _ _, h.2⟩
    · exact ⟨h.1.insert hI hJ _ _,
        foldl_rel (MRel I J) _ _ (fun _ _ x h => h.insert hI hJ (sub.moduleName, x.1) x.2) _ _ _ h.2⟩

theorem cachePorts_eq {a : SupCache I} {b : SupCache J} (h : CRel I J a b) :
    cachePorts I a = cachePorts J b := by
  funext sub o
  unfold cachePorts; rw [h.1 sub.moduleName, h.2 (sub.moduleName, o)]

theorem cache_rel (hI : I.Lawful) (hJ : J.Lawful) (rec : HModule → List (String × List String))
    (lookupMod : String → Option HModule) (m : HModule) :
    CRel I J (m.submods.foldl (cacheAdd I rec lookupMod) (I.empty, I.empty))
      (m.submods.foldl (cacheAdd J rec lookupMod) (J.empty, J.empty)) :=
  foldl_rel (CRel I J) _ _ (fun _ _ sub h => cacheAdd_rel hI hJ rec lookupMod h sub) _ _ _
    ⟨MRel.empty hI hJ, MRel.empty hI hJ⟩

theorem combOutputSupportWith_eq (hI : I.Lawful) (hJ : J.Lawful) :
    combOutputSupportWith I = combOutputSupportWith J := by
  funext fuel lookupMod m
  induction fuel generalizing m with
  | zero => exact supportCore_eq hI hJ m _
  | succ n ih =>
    simp only [combOutputSupportWith]
    have hrec : combOutputSupportWith I n lookupMod = combOutputSupportWith J n lookupMod :=
      funext ih
    rw [supportCore_eq hI hJ, hrec, cachePorts_eq (cache_rel hI hJ _ lookupMod m)]

theorem subOutputDepsWith_eq (hI : I.Lawful) (hJ : J.Lawful) :
    subOutputDepsWith I = subOutputDepsWith J := by
  funext m lookupMod fuel
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [subOutputDepsWith]
    rw [combOutputSupportWith_eq hI hJ, cachePorts_eq (cache_rel hI hJ _ lookupMod m)]

theorem peelWith_eq (hI : I.Lawful) (hJ : J.Lawful) (modName : String) :
    ∀ (n : Nat) (rI : I.Map String Unit) (rJ : J.Map String Unit), MRel I J rI rJ →
      ∀ remaining, peelWith I modName n rI remaining = peelWith J modName n rJ remaining
  | 0, _, _, _, _ => rfl
  | n + 1, rI, rJ, h, remaining => by
    have hready : (remaining.filter fun (x : String × List String) =>
          x.2.all fun d => (I.get? rI d).isSome) =
        remaining.filter fun (x : String × List String) => x.2.all fun d => (J.get? rJ d).isSome := by
      have h' : ∀ k, I.get? rI k = J.get? rJ k := h
      simp only [h']
    simp only [peelWith]
    rw [hready]
    split
    · rfl
    · split
      · rfl
      · have hr := foldl_rel (MRel I J) (fun s (x : String × List String) => I.insert s x.1 ())
          (fun s (x : String × List String) => J.insert s x.1 ())
          (fun _ _ x h => h.insert hI hJ x.1 ())
          (remaining.filter fun (x : String × List String) => x.2.all fun d => (J.get? rJ d).isSome)
          _ _ h
        have hrem : (remaining.filter fun (x : String × List String) =>
              !(I.get? ((remaining.filter fun (x : String × List String) =>
                x.2.all fun d => (J.get? rJ d).isSome).foldl
                  (fun s (x : String × List String) => I.insert s x.1 ()) rI) x.1).isSome) =
            remaining.filter fun (x : String × List String) =>
              !(J.get? ((remaining.filter fun (x : String × List String) =>
                x.2.all fun d => (J.get? rJ d).isSome).foldl
                  (fun s (x : String × List String) => J.insert s x.1 ()) rJ) x.1).isSome := by
          have hr' : ∀ k, _ = _ := hr
          simp only [hr']
        rw [hrem]
        exact peelWith_eq hI hJ modName n _ _ hr _

theorem peelAll_eq (hI : I.Lawful) (hJ : J.Lawful) (modName : String)
    (raw : List (String × List String)) : peelAll I modName raw = peelAll J modName raw := by
  have hn : MRel I J (raw.foldl (fun s x => I.insert s x.1 ()) I.empty)
      (raw.foldl (fun s x => J.insert s x.1 ()) J.empty) :=
    foldl_rel (MRel I J) _ _ (fun _ _ x h => h.insert hI hJ x.1 ()) _ _ _ (MRel.empty hI hJ)
  have hall : (raw.map fun x => (x.1, (x.2.filter fun d =>
        (I.get? (raw.foldl (fun s x => I.insert s x.1 ()) I.empty) d).isSome).eraseDups)) =
      raw.map fun x => (x.1, (x.2.filter fun d =>
        (J.get? (raw.foldl (fun s x => J.insert s x.1 ()) J.empty) d).isSome).eraseDups) := by
    have hn' : ∀ k, _ = _ := hn
    simp only [hn']
  unfold peelAll
  simp only []
  rw [hall]
  exact peelWith_eq hI hJ _ _ _ _ (MRel.empty hI hJ) _

theorem wireAcyclicWith_eq (hI : I.Lawful) (hJ : J.Lawful) :
    wireAcyclicWith I = wireAcyclicWith J := by
  funext m lookupMod fuel
  unfold wireAcyclicWith
  rw [subOutputDepsWith_eq hI hJ]
  exact peelAll_eq hI hJ _ _

end Agree

/-! ## The checker's entry points: association lists by definition, hash maps when compiled -/

/-- Combinational support of a module's outputs: for every output port, the list of input ports
    it depends on WITHOUT crossing a register or `syncBRAM` latch (through wires, `combLUT` reads,
    and recursively through child submodules). Unknown children (or exhausted `fuel`) are treated
    conservatively: every child output depends on every child input. Ports are listed in the
    order the analysis first reaches them.
    Gauss-Seidel fixed-point iteration with early exit and per-child-module memoization. The
    definition uses association lists so the kernel can evaluate it; compiled code runs
    `combOutputSupportFast` (`Std.HashMap`), equal by `combOutputSupport_eq_fast`. -/
def combOutputSupport (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) :
    List (String × List String) :=
  combOutputSupportWith assocImpl fuel lookupMod m

/-- `combOutputSupport` over `Std.HashMap`. -/
def combOutputSupportFast (fuel : Nat) (lookupMod : String → Option HModule) (m : HModule) :
    List (String × List String) :=
  combOutputSupportWith hashImpl fuel lookupMod m

@[csimp] theorem combOutputSupport_eq_fast : @combOutputSupport = @combOutputSupportFast := by
  funext fuel lookupMod m
  simp only [combOutputSupport, combOutputSupportFast,
    combOutputSupportWith_eq assocImpl_lawful hashImpl_lawful]

/-- Per-port combinational dependency nodes `(<inst>_<out>, referenced parent signals)` of the
    submodule instances of `m` (an output only depends on the inputs in its child's support). -/
def subOutputDeps (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    List (String × List String) :=
  subOutputDepsWith assocImpl m lookupMod fuel

/-- `subOutputDeps` over `Std.HashMap`. -/
def subOutputDepsFast (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    List (String × List String) :=
  subOutputDepsWith hashImpl m lookupMod fuel

@[csimp] theorem subOutputDeps_eq_fast : @subOutputDeps = @subOutputDepsFast := by
  funext m lookupMod fuel
  simp only [subOutputDeps, subOutputDepsFast,
    subOutputDepsWith_eq assocImpl_lawful hashImpl_lawful]

/-- Combinational wires, `combLUT` read ports and submodule output -> input dependencies form an
    acyclic graph. Submodule outputs are tracked per port using the child's combinational support
    (`combOutputSupport`), so only TRUE combinational cycles are rejected. -/
def wireAcyclic (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    Except String Unit :=
  wireAcyclicWith assocImpl m lookupMod fuel

/-- `wireAcyclic` over `Std.HashMap`. -/
def wireAcyclicFast (m : HModule) (lookupMod : String → Option HModule) (fuel : Nat) :
    Except String Unit :=
  wireAcyclicWith hashImpl m lookupMod fuel

@[csimp] theorem wireAcyclic_eq_fast : @wireAcyclic = @wireAcyclicFast := by
  funext m lookupMod fuel
  simp only [wireAcyclic, wireAcyclicFast, wireAcyclicWith_eq assocImpl_lawful hashImpl_lawful]

end LambdaHDL.Check
