import LambdaHDL.Proofs.Support
import LambdaHDL.Core.Check
import LambdaHDL.Examples.Showcase

/-!
# Two-lane non-interference by support analysis (`LambdaHDL.Examples.SupportExample`)

`TwoLane` has two 8-bit accumulator lanes that share an enable `en` and a clear `clr`. Lane 1
also mixes lane 0's accumulator into its update (a one-way channel from lane 0 to lane 1), and
an extra output `total` reads both lanes.

* `lane0_isolated`: `isolatedB` holds for lane 0's output and register with respect to lane 0's
  own input and the shared control inputs. `lane0_noninterference` is the resulting theorem:
  two runs with the same lane-0 state and the same lane-0 / control inputs agree on `acc0` and
  `out0` on every cycle, whatever lane 1's state and inputs are.
* `lane1_not_isolated`: the same check for lane 1 fails, because lane 1 reads `acc0`.

The checks are closed by `decide`: the kernel evaluates the support analysis on the design.
-/

namespace LambdaHDL.Examples.SupportExample

open LambdaHDL LambdaHDL.Support

def twoLane : HModule where
  name := "TwoLane"
  inputs := [
    { name := "in0", ty := .bv 8 }, { name := "in1", ty := .bv 8 },
    { name := "en", ty := .bit }, { name := "clr", ty := .bit } ]
  regs := [
    { name := "acc0", ty := .bv 8, init := (0 : BitVec 8) },
    { name := "acc1", ty := .bv 8, init := (0 : BitVec 8) } ]
  wires := [
    { name := "sum0", ty := .bv 8, expr := .bvAdd (.ref (.bv 8) "acc0") (.ref (.bv 8) "in0") },
    { name := "mix1", ty := .bv 8, expr := .bvXor (.ref (.bv 8) "in1") (.ref (.bv 8) "acc0") },
    { name := "sum1", ty := .bv 8, expr := .bvAdd (.ref (.bv 8) "acc1") (.ref (.bv 8) "mix1") } ]
  outputs := [
    { name := "out0", ty := .bv 8, expr := .ref (.bv 8) "sum0" },
    { name := "out1", ty := .bv 8, expr := .ref (.bv 8) "sum1" },
    { name := "total", ty := .bv 8, expr := .bvAdd (.ref (.bv 8) "acc0") (.ref (.bv 8) "acc1") } ]
  rules := [
    { name := "clear", guard := .ref .bit "clr",
      updates := [.setReg "acc0" (.bv 8) (.litBV 0#8), .setReg "acc1" (.bv 8) (.litBV 0#8)] },
    { name := "step0", guard := .bAnd (.ref .bit "en") (.bNot (.ref .bit "clr")),
      updates := [.setReg "acc0" (.bv 8) (.ref (.bv 8) "sum0")] },
    { name := "step1", guard := .bAnd (.ref .bit "en") (.bNot (.ref .bit "clr")),
      updates := [.setReg "acc1" (.bv 8) (.ref (.bv 8) "sum1")] } ]

theorem twoLane_flat : Flat twoLane := ⟨rfl, rfl⟩

/-- Lane 0's state and the inputs lane 0 is allowed to see. -/
def lane0Regs : List Slot := [("acc0", .bv 8)]
def lane0Inputs : List Slot := [("in0", .bv 8), ("en", .bit), ("clr", .bit)]

theorem lane0_isolated : isolatedB twoLane ["out0"] lane0Regs lane0Inputs = true := by decide

/-- **Lane 0 does not depend on lane 1.** -/
theorem lane0_noninterference (fuel : Nat) (lookupMod : String → Option HModule)
    (st1 st2 : ModState) (ins1 ins2 : Nat → HEnv)
    (hacc : st1.regs.bvs 8 "acc0" = st2.regs.bvs 8 "acc0")
    (hin : ∀ n, (ins1 n).bvs 8 "in0" = (ins2 n).bvs 8 "in0" ∧
      (ins1 n).bits "en" = (ins2 n).bits "en" ∧ (ins1 n).bits "clr" = (ins2 n).bits "clr")
    (n : Nat) :
    (stepN fuel lookupMod twoLane ins1 st1 n).regs.bvs 8 "acc0" =
        (stepN fuel lookupMod twoLane ins2 st2 n).regs.bvs 8 "acc0" ∧
      (stepModule fuel lookupMod twoLane (stepN fuel lookupMod twoLane ins1 st1 n) (ins1 n)).2.bvs
          8 "out0" =
        (stepModule fuel lookupMod twoLane (stepN fuel lookupMod twoLane ins2 st2 n)
          (ins2 n)).2.bvs 8 "out0" := by
  have h := noninterference fuel lookupMod twoLane twoLane_flat ["out0"] lane0Regs lane0Inputs
    lane0_isolated st1 st2 ins1 ins2
    (by
      intro t nm hp
      simp only [InS, lane0Regs, List.mem_singleton, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact hacc)
    (by
      intro k t nm hp
      simp only [InS, lane0Inputs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hin k).1
      · exact (hin k).2.1
      · exact (hin k).2.2) n
  exact ⟨h.1 (.bv 8) "acc0" (by simp [InS, lane0Regs]), h.2 "out0" (by simp) (.bv 8)⟩

/-- Lane 1 reads `acc0`, so the same check for lane 1 fails. -/
theorem lane1_not_isolated :
    isolatedB twoLane ["out1"] [("acc1", .bv 8)] [("in1", .bv 8), ("en", .bit), ("clr", .bit)] =
      false := by decide

/-- The computed supports. -/
example : outputSupport twoLane "out0" = [("acc0", .bv 8), ("in0", .bv 8)] := by decide
example : regSupport twoLane "acc1" =
    [("clr", .bit), ("en", .bit), ("acc1", .bv 8), ("in1", .bv 8), ("acc0", .bv 8)] := by decide

/-! ## Cross-check against `Check.combOutputSupport`

The checker's `combOutputSupport` (unproved; hierarchical) lists the *input ports* each output
reaches combinationally. On a flat design it must equal the input names in `outputSupport`. -/

def inputNamesOf (m : HModule) (o : String) : List String :=
  ((outputSupport m o).filter (fun p => (inputSlots m).contains p)).map (·.1)

def agreesWithCheck (m : HModule) : Bool :=
  (Check.combOutputSupport 1 (fun _ => none) m).all fun (o, ins) =>
    let a := inputNamesOf m o
    a.all ins.contains && ins.all a.contains

#guard agreesWithCheck twoLane

/-- The checker's support analysis and the whole checker are kernel-evaluable (`Check.combOutputSupport`
    is defined over association lists; compiled code runs the `Std.HashMap` version). -/
theorem agreesWithCheck_twoLane : agreesWithCheck twoLane = true := by decide +kernel

theorem twoLane_wf : Check.checkModule twoLane = .ok () := rfl

/-- A hierarchical design (per-port child support through `VecMACCore`), checked by the kernel. -/
theorem dualCoreTopDesign_wf : Check.checkDesign LambdaHDL.Examples.dualCoreTopDesign = .ok () := rfl

end LambdaHDL.Examples.SupportExample
