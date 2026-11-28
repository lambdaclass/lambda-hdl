import LambdaHDL.Core.Module

namespace LambdaHDL.Refinement

/-- A step can emit observable events. Internal cycles emit an empty list. -/
abbrev Step (State Input Event : Type) := State → Input → State × List Event

def run (step : Step State Input Event) (state : State) :
    List Input → State × List Event
  | [] => (state, [])
  | input :: inputs =>
    let (next, emitted) := step state input
    let (final, rest) := run step next inputs
    (final, emitted ++ rest)

/-- The abstraction can consume a transaction or stutter on each concrete cycle. -/
def advance (step : Step State Input Event) (state : State) :
    Option Input → State × List Event
  | none => (state, [])
  | some input => step state input

def write [DecidableEq Address] (memory : Address → Word) (address : Address) (word : Word) :
    Address → Word :=
  fun a => if a = address then word else memory a

private def lookupCached (entries : List (String × Value)) (read : String → Value)
    (key : String) : Value :=
  match entries.find? (fun entry => entry.1 == key) with
  | some entry => entry.2
  | none => read key

private theorem lookupCached_eq (keys : List String) (read : String → Value) :
    lookupCached (keys.map fun key => (key, read key)) read = read := by
  funext key
  unfold lookupCached
  cases h : (keys.map fun k => (k, read k)).find? (fun entry => entry.1 == key) with
  | none => rfl
  | some entry =>
    have found := List.find?_some h
    have member := List.mem_of_find?_eq_some h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
    simp only [beq_iff_eq] at found
    rw [found]

/-- Materialize the declared memories once per cycle. Repeated reads of a lazy
    `stepModule` memory state can otherwise recompute prior cycles. -/
def cacheMemories (m : HModule) (s : ModState) : ModState :=
  let keys := m.mems.map (·.name)
  let entries := keys.map fun key => (key, s.mems key)
  .mk s.regs (lookupCached entries s.mems) s.children

theorem cacheMemories_eq (m : HModule) (s : ModState) : cacheMemories m s = s := by
  cases s
  simp only [cacheMemories, lookupCached_eq, ModState.regs, ModState.mems, ModState.children]

private def projectInputs (step : Step C I E) (project : C → I → Option J)
    (state : C) : List I → List (Option J)
  | [] => []
  | input :: rest => project state input :: projectInputs step project (step state input).1 rest

theorem run_refines
    (concrete : Step C I E) (spec : Step S J E)
    (project : C → I → Option J) (related : C → S → Prop)
    (simulate : ∀ c s i, related c s →
      related (concrete c i).1 (advance spec s (project c i)).1 ∧
      (concrete c i).2 = (advance spec s (project c i)).2)
    (inputs : List I) (c : C) (s : S) (initial : related c s) :
    let actual := run concrete c inputs
    let expected := run (advance spec) s (projectInputs concrete project c inputs)
    related actual.1 expected.1 ∧ actual.2 = expected.2 := by
  induction inputs generalizing c s with
  | nil => exact ⟨initial, rfl⟩
  | cons i rest ih =>
    obtain ⟨next, events⟩ := simulate c s i initial
    obtain ⟨final, suffix⟩ := ih _ _ next
    refine ⟨final, ?_⟩
    change (concrete c i).2 ++ (run concrete (concrete c i).1 rest).2 =
      (advance spec s (project c i)).2 ++
        (run (advance spec) (advance spec s (project c i)).1 (projectInputs concrete project (concrete c i).1 rest)).2
    rw [events, suffix]

end LambdaHDL.Refinement
