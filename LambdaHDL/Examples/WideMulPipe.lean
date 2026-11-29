import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder

/-!
# Wide Wire-DAG Typed-Submodule Stress Regression (`LambdaHDL.Examples.WideMulPipe`)

`mulPipeMod n` is a generated, pipelined `n × n → 2n` unsigned multiplier built from
**bit-level partial products** (`pp_i_j = a[j] & b[i]`, i.e. `n²` one-bit wires plus `n² + n`
bit-slice wires and `n` shifted row wires), followed by a registered binary adder tree
(`⌈log₂ n⌉` pipeline stages, plus one partial-product register stage) and a `valid` shift chain.
For `n = 32` this is a **> 2 100-wire** combinational DAG.

`mulPipeTop32` instantiates it via `submodTyped` + `SubInputWire.bind` + `TypedSubMod.out`
with **default** `maxRecDepth` / `maxHeartbeats`. Before the kernel-cheap Bool checks
(`HModule.hasInputB` / `hasOutputB` discharged by `typed_submod_check` = `decide +kernel`),
`by decide` on this child already timed out at `n = 16`.
-/

namespace LambdaHDL.Examples.WideMulPipe

open LambdaHDL HExpr LambdaHDL.Builder

/-- One registered adder-tree level: pairwise-add `xs`, register each sum. -/
def treeLevel (w lvl : Nat) (xs : List (HExpr (.bv w))) : ModuleM (List (HExpr (.bv w))) := do
  let rec go (k : Nat) : List (HExpr (.bv w)) → ModuleM (List (HExpr (.bv w)))
    | x :: y :: rest => do
      let s ← wire s!"sum_l{lvl}_{k}" (.bvAdd x y)
      let r ← reg (ty := .bv w) s!"sum_l{lvl}_{k}_r"
      alwaysRule s!"pipe_l{lvl}_{k}" do assign r s
      return r.val :: (← go (k + 1) rest)
    | [x] => do
      let r ← reg (ty := .bv w) s!"sum_l{lvl}_{k}_r"
      alwaysRule s!"pipe_l{lvl}_{k}" do assign r x
      return [r.val]
    | [] => return []
  go 0 xs

/-- Reduce `xs` to a single value through registered adder-tree levels (`fuel` bounds depth). -/
def treeReduce (w : Nat) : Nat → Nat → List (HExpr (.bv w)) → ModuleM (HExpr (.bv w) × Nat)
  | _, lvl, [x] => return (x, lvl)
  | 0, lvl, _ => return (.litBV 0, lvl)
  | fuel + 1, lvl, xs => do
    let ys ← treeLevel w lvl xs
    treeReduce w fuel (lvl + 1) ys

/-- Generated pipelined `n × n` multiplier from bit-level partial products.
    Latency = `1 + ⌈log₂ n⌉` cycles; `out_valid` tracks `in_valid` through the pipeline. -/
def mulPipeMod (n : Nat) : HModule := buildModule s!"MulPipe{n}" do
  let a ← input "a" (.bv n)
  let b ← input "b" (.bv n)
  let inV ← inputBit "in_valid"
  let mut rows : Array (HExpr (.bv (2 * n))) := #[]
  for i in List.range n do
    let bi ← wire s!"b_{i}" (.bvSlice b i 1)
    let mut row : HExpr (.bv (2 * n)) := .litBV 0
    for j in List.range n do
      let aj ← wire s!"a_{i}_{j}" (.bvSlice a j 1)
      let p ← wire s!"pp_{i}_{j}" (aj &&& bi)
      row := .bvOr row (.bvShl (.bvZext p (2 * n)) (.litBV (BitVec.ofNat 16 (i + j))))
    let rw ← wire s!"row_{i}" row
    let rr ← reg (ty := .bv (2 * n)) s!"row_{i}_r"
    alwaysRule s!"pipe_row_{i}" do assign rr rw
    rows := rows.push rr.val
  let (prod, depth) ← treeReduce (2 * n) (n + 1) 0 rows.toList
  -- valid shift chain: 1 (row regs) + `depth` (tree levels)
  let mut v : HExpr .bit := inV
  for k in List.range (depth + 1) do
    let vr ← reg (ty := .bit) s!"valid_p{k}_r"
    alwaysRule s!"pipe_valid_{k}" do assign vr v
    v := vr.val
  output "p" prod
  output "out_valid" v

/-- Pipeline latency of `mulPipeMod n` (cycles from input to `p`/`out_valid`). -/
def mulPipeLatency (n : Nat) : Nat :=
  1 + ((List.range (n + 1)).foldl (fun (acc : Nat × Nat) _ =>
    if acc.1 ≤ 1 then acc else ((acc.1 + 1) / 2, acc.2 + 1)) (n, 0)).2

/-- The wide child, as a top-level constant (as in user code). -/
def mulPipe32 : HModule := mulPipeMod 32

/-- Typed parent: **every** port binding and output lookup is kernel-checked at elaboration
    time against the > 2 100-wire child, under default `maxRecDepth` / `maxHeartbeats`. -/
def mulPipeTop32 : HModule := buildModule "MulPipeTop32" do
  let x ← inputBV "x" 32
  let y ← inputBV "y" 32
  let v ← inputBit "v"
  let u ← submodTyped "u_mul" mulPipe32 [
    SubInputWire.bind mulPipe32 "a" x (by typed_submod_check),
    SubInputWire.bind mulPipe32 "b" y,                -- default auto-param = typed_submod_check
    SubInputWire.bind mulPipe32 "in_valid" v]
  output "prod" (u.out "p" (.bv 64))
  output "prod_valid" (u.out "out_valid" .bit (by typed_submod_check))

/-- The same check against an inline (non-constant) child expression also scales. -/
def mulPipeTop16Inline : HModule := buildModule "MulPipeTop16" do
  let x ← inputBV "x" 16
  let y ← inputBV "y" 16
  let u ← submodTyped "u_mul" (mulPipeMod 16) [
    SubInputWire.bind (mulPipeMod 16) "a" x,
    SubInputWire.bind (mulPipeMod 16) "b" y,
    SubInputWire.bind (mulPipeMod 16) "in_valid" (.litBit true)]
  output "prod" (u.out "p" (.bv 32))

def mulPipeTop32Design : HDesign := { top := "MulPipeTop32", modules := [mulPipe32, mulPipeTop32] }

/-- Deterministic stimulus `(x, y, v)` for cycle `t`. -/
def stim (t : Nat) : Nat × Nat × Bool :=
  ((t * 2654435761 + 12345) % 2 ^ 32, (t * 40503 + 0xDEADBEEF) % 2 ^ 32, t % 3 != 1)

/-- Functional self-test through the reference `runDesign` semantics: after the pipeline
    latency, `prod = x * y` (mod 2^64) and `prod_valid = v`, for every cycle. -/
def selfTest (cycles : Nat := 16) : Except String Unit := do
  let lat := mulPipeLatency 32
  let ins := (List.range cycles).map fun t =>
    let (x, y, v) := stim t
    HEnv.empty |>.setBV (w := 32) "x" (BitVec.ofNat 32 x)
      |>.setBV (w := 32) "y" (BitVec.ofNat 32 y) |>.setBit "v" v
  let outs := runDesign mulPipeTop32Design ins
  for t in [lat:cycles] do
    let (x, y, v) := stim (t - lat)
    let o := outs.getD t HEnv.empty
    let p := (o.lookup (.bv 64) "prod").toNat
    if p != (x * y) % 2 ^ 64 || o.lookup .bit "prod_valid" != v then
      throw s!"MulPipeTop32 mismatch at cycle {t}: got 0x{Nat.toDigits 16 p |> String.ofList}, expected 0x{Nat.toDigits 16 ((x * y) % 2 ^ 64) |> String.ofList}"

/-! Fail-closed negative regressions: wrong names / wrong widths are *rejected* (kernel-checked). -/
example : mulPipe32.hasInputB "c" (.bv 32) = false := by decide +kernel
example : mulPipe32.hasInputB "a" (.bv 31) = false := by decide +kernel
example : mulPipe32.hasInputB "a" .bit = false := by decide +kernel
example : mulPipe32.hasOutputB "p" (.bv 32) = false := by decide +kernel
example : mulPipe32.hasOutputB "a" (.bv 32) = false := by decide +kernel   -- input, not output

end LambdaHDL.Examples.WideMulPipe
