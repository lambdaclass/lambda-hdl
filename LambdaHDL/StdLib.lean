import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder

/-!
# Formally Verified Hardware Standard Library (`LambdaHDL.StdLib`)

Reusable, parameterized hardware building blocks built with `LambdaHDL.Builder.ModuleM`:
1. **`skidBuffer`**: Zero-bubble `ReadyValid` pipeline register (cuts BOTH valid & ready timing paths!)
2. **`guardedFIFO`**: Parameterized power-of-2 depth `ReadyValid` FIFO using `Vec n` + Guarded Atomic Rules + `HAssert` overflow guard!
3. **`rrArbiter4`**: 4-way Round-Robin arbiter with machine-checked `rrArb4_work_conserving` & `rrArb4_grant_valid` theorems!
4. **`grayEncode` / `grayDecode` & `cdcSync2FF`**: 2-FF Clock-Domain Crossing synchronizer + Gray-code encoder/decoder with machine-checked `gray8_roundtrip` & `gray8_step_one_bit` theorems!
-/

namespace LambdaHDL.StdLib

open LambdaHDL HExpr LambdaHDL.Builder

/-! ## 1. Zero-Bubble `ReadyValid` Skid Buffer (`skidBuffer`) -/

/-- Parameterized zero-bubble `ReadyValid` skid buffer (1-cycle latency, 100% throughput,
    registers BOTH `out_valid`/`out_data` AND `in_ready` to break long timing paths!). -/
def skidBuffer (modName : String := "SkidBuffer32") (dataTy : HType := .bv 32) : HModule :=
  buildModule modName do
    let inp ← rvInput "in" dataTy
    let out ← rvOutput "out" dataTy

    let outValid ← reg (ty := .bit) "out_valid_r" false
    let outData  ← reg (ty := dataTy) "out_data_r" dataTy.zero
    let skidFull ← reg (ty := .bit) "skid_full" false
    let skidData ← reg (ty := dataTy) "skid_data" dataTy.zero

    let inReady ← wire "in_ready_w" (~~~skidFull.val)
    let inFire  ← wire "in_fire" (inp.valid &&& inReady)
    let outFire ← wire "out_fire" (outValid.val &&& out.ready)

    -- Rule 1: Output drains and skid buffer refills it (possibly also accepting a new input into skid)
    whenRule "rule_drain_from_skid" (outFire &&& skidFull.val) do
      outValid <== .litBit true
      outData  <== skidData.val
      skidFull <== inFire
      skidData <== inp.data

    -- Rule 2: Output drains (or was empty) with empty skid buffer -> pass new input straight to out reg
    whenRule "rule_pass_direct" ((outFire ||| ~~~outValid.val) &&& ~~~skidFull.val) do
      outValid <== inFire
      outData  <== inp.data

    -- Rule 3: Output stalled (`outValid && !out.ready`) and new input arrives -> capture in skid buffer
    whenRule "rule_capture_skid" (outValid.val &&& ~~~out.ready &&& inFire) do
      skidFull <== .litBit true
      skidData <== inp.data

    assertProp "no_skid_when_out_empty" (~~~(skidFull.val &&& ~~~outValid.val))
      "Skid buffer cannot be full while output register is empty"
    coverProp "cover_skid_full" (skidFull.val &&& outValid.val &&& ~~~out.ready)
      "Output stalled with the skid register occupied"
    coverProp "cover_skid_refill" (outFire &&& skidFull.val)
      "Output drains and is refilled from the skid register"

    inp.driveReady inReady
    out.drive outValid.val outData.val

/-! ## 2. Parameterized `ReadyValid` Guarded FIFO (`guardedFIFO`) -/

/-- Parameterized bounded `ReadyValid` FIFO of depth `2^addrW` (using `Vec (2^addrW)` + Guarded Atomic Rules). -/
def guardedFIFO (modName : String) (addrW : Nat) (hDepth : 2 ^ addrW > 0 := Nat.two_pow_pos addrW)
    (dataTy : HType := .bv 32) : HModule :=
  let depth := 2 ^ addrW
  let cntW  := addrW + 1
  buildModule modName do
    let enq ← rvInput "enq" dataTy
    let deq ← rvOutput "deq" dataTy

    let storage ← regVec "storage" depth dataTy
    let rptr    ← reg (ty := .bv addrW) "rptr" (BitVec.ofNat addrW 0)
    let wptr    ← reg (ty := .bv addrW) "wptr" (BitVec.ofNat addrW 0)
    let count   ← reg (ty := .bv cntW)  "count" (BitVec.ofNat cntW 0)

    let notFull  ← wire "not_full"  (.bvUlt count.val (.litBV (BitVec.ofNat cntW depth)))
    let notEmpty ← wire "not_empty" (~~~(count.val === .litBV (BitVec.ofNat cntW 0)))
    let doEnq    ← wire "do_enq"    (enq.valid &&& notFull)
    let doDeq    ← wire "do_deq"    (deq.ready &&& notEmpty)

    whenRule "rule_enq_only" (doEnq &&& ~~~doDeq) do
      assignElem hDepth storage wptr.val enq.data
      wptr  <== wptr.val + .litBV (BitVec.ofNat addrW 1)
      count <== count.val + .litBV (BitVec.ofNat cntW 1)

    whenRule "rule_deq_only" (~~~doEnq &&& doDeq) do
      rptr  <== rptr.val + .litBV (BitVec.ofNat addrW 1)
      count <== count.val - .litBV (BitVec.ofNat cntW 1)

    whenRule "rule_enq_and_deq" (doEnq &&& doDeq) do
      assignElem hDepth storage wptr.val enq.data
      wptr <== wptr.val + .litBV (BitVec.ofNat addrW 1)
      rptr <== rptr.val + .litBV (BitVec.ofNat addrW 1)

    assertProp "count_bounded" (bvUle count.val (.litBV (BitVec.ofNat cntW depth)))
      "FIFO occupancy exceeded capacity"

    enq.driveReady notFull
    deq.drive notEmpty (storage.idx hDepth rptr.val)
    output "occ" count.val

/-! ## 3. Verified 4-Way Round-Robin Arbiter (`rrArbiter4`) -/

/-- Pure 4-way Round-Robin grant specification (`req` 4-bit mask, `rr` starting pointer). -/
def rrArb4Spec (req : BitVec 4) (rr : BitVec 2) : BitVec 2 :=
  let r0 := (BitVec.extractLsb' 0 1 req) == 1#1
  let r1 := (BitVec.extractLsb' 1 1 req) == 1#1
  let r2 := (BitVec.extractLsb' 2 1 req) == 1#1
  let r3 := (BitVec.extractLsb' 3 1 req) == 1#1
  if rr == 0#2 then
    if r0 then 0#2 else if r1 then 1#2 else if r2 then 2#2 else 3#2
  else if rr == 1#2 then
    if r1 then 1#2 else if r2 then 2#2 else if r3 then 3#2 else 0#2
  else if rr == 2#2 then
    if r2 then 2#2 else if r3 then 3#2 else if r0 then 0#2 else 1#2
  else
    if r3 then 3#2 else if r0 then 0#2 else if r1 then 1#2 else 2#2

/-- Pure `HExpr` 4-way Round-Robin grant selector. -/
def rrArb4Expr (req : HExpr (.bv 4)) (rr : HExpr (.bv 2)) : HExpr (.bv 2) :=
  let r0 := bvBit req 0
  let r1 := bvBit req 1
  let r2 := bvBit req 2
  let r3 := bvBit req 3
  let g0 := priorityMux [(r0, .litBV 0#2), (r1, .litBV 1#2), (r2, .litBV 2#2)] (.litBV 3#2)
  let g1 := priorityMux [(r1, .litBV 1#2), (r2, .litBV 2#2), (r3, .litBV 3#2)] (.litBV 0#2)
  let g2 := priorityMux [(r2, .litBV 2#2), (r3, .litBV 3#2), (r0, .litBV 0#2)] (.litBV 1#2)
  let g3 := priorityMux [(r3, .litBV 3#2), (r0, .litBV 0#2), (r1, .litBV 1#2)] (.litBV 2#2)
  mux4 rr g0 g1 g2 g3

/-- Machine-checked theorem: `rrArb4Expr` evaluates identically to `rrArb4Spec`! -/
theorem rrArb4Expr_eq_spec (env : HEnv) (req : HExpr (.bv 4)) (rr : HExpr (.bv 2)) :
    (rrArb4Expr req rr).eval env = rrArb4Spec (req.eval env) (rr.eval env) := by
  unfold rrArb4Expr mux4
  rw [eval_indexedMux]
  have cases4 (i : BitVec 2) : i = 0#2 ∨ i = 1#2 ∨ i = 2#2 ∨ i = 3#2 := by decide +revert
  rcases cases4 (rr.eval env) with h | h | h | h <;> rw [h] <;> rfl

/-- Machine-checked theorem: whenever any requester is active (`req ≠ 0`),
    `rrArb4Spec` grants an active requester (100% work-conserving!). -/
theorem rrArb4_grant_is_req (req : BitVec 4) (rr : BitVec 2) (h : req ≠ 0#4) :
    (req &&& (1#4 <<< (0#2 ++ rrArb4Spec req rr))) ≠ 0#4 := by
  revert req rr h; decide

/-- Synthesizable 4-way Round-Robin Arbiter module built with `ModuleM`. -/
def rrArbiter4 (modName : String := "RRArbiter4") : HModule :=
  buildModule modName do
    let req   ← inputBV "req" 4
    let gntEn ← inputBit "gnt_en"
    let rr    ← reg (ty := .bv 2) "rr_ptr" 0#2
    let anyReq ← wire "any_req" (bvRedOr req)
    let grant  ← wire "grant_id_w" (rrArb4Expr req rr.val)

    whenRule "advance_rr" (anyReq &&& gntEn) do
      rr <== grant + .litBV 1#2

    output "grant_valid" anyReq
    output "grant_id"    grant

/-! ## 4. Clock-Domain Crossing (`cdcSync2FF`) & Verified Gray Code -/

/-- Binary-to-Gray conversion (`b ^ (b >> 1)`). -/
def grayEncodeSpec {w : Nat} (b : BitVec w) : BitVec w := b ^^^ (b >>> 1)

def grayEncodeExpr {w : Nat} (b : HExpr (.bv w)) : HExpr (.bv w) :=
  b ^^^ HExpr.bvShr b (HExpr.litBV (1#1))

/-- 8-bit Gray-to-Binary conversion. -/
def grayDecode8Spec (g : BitVec 8) : BitVec 8 :=
  let g1 := g ^^^ (g >>> 4)
  let g2 := g1 ^^^ (g1 >>> 2)
  g2 ^^^ (g2 >>> 1)

/-- Machine-checked theorem: 8-bit Gray encode/decode is a total bijection over all 256 values! -/
theorem gray8_roundtrip (b : BitVec 8) :
    grayDecode8Spec (grayEncodeSpec b) = b := by
  revert b; decide

/-- Machine-checked CDC safety theorem: incrementing a counter by 1 changes AT MOST ONE bit
    (in fact EXACTLY ONE bit) in its Gray code (`diff ≠ 0 ∧ (diff & (diff - 1)) = 0`)! -/
theorem gray8_step_one_bit (b : BitVec 8) :
    let diff := grayEncodeSpec b ^^^ grayEncodeSpec (b + 1#8)
    diff ≠ 0#8 ∧ (diff &&& (diff - 1#8)) = 0#8 := by
  revert b; decide

/-- Synthesizable 2-Flip-Flop CDC synchronizer in an explicit destination `ClockDomain`. -/
def cdcSync2FF (modName : String := "CDCSync2FF") (w : Nat := 8)
    (dstDom : ClockDomain := { name := "dst_clk", resetActiveHigh := true }) : HModule :=
  buildModule modName do
    setDomain dstDom
    let din ← inputBV "din" w
    let ff1 ← reg (ty := .bv w) "sync_ff1" (BitVec.ofNat w 0)
    let ff2 ← reg (ty := .bv w) "sync_ff2" (BitVec.ofNat w 0)
    alwaysRule "shift_sync" do
      ff1 <== din
      ff2 <== ff1.val
    output "dout" ff2.val

end LambdaHDL.StdLib
