import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.Core.Bundle

/-!
# Formally Verified ARM AMBA AXI4-Stream (`AXIS`) IP Library (`LambdaHDL.Protocols.AXIS`)

Provides synthesizable, Z3-verified AXI4-Stream (ARM IHI 0051A) streaming components:
1. **`axisBundleSpec`**: Type-safe bidirectional `BundleSpec` (`tvalid`, `tready`, `tdata`, `tkeep`, `tlast`).
2. **`axisSkid`**: Zero-bubble registered AXI4-Stream pipeline skid buffer with 1-inductive
   ARM IHI 0051A stability `HAssert`s (`axis_tvalid_stable`, `axis_tdata_stable`, `axis_tlast_stable`,
   `axis_no_skid_when_out_empty`) proved **UNSAT** by Z3 BMC + Unbounded $k$-Induction!
3. **`axisWidthUp32to64`**: Streaming 32-bit → 64-bit AXI4-Stream width upsizer (packs pairs
   of 32-bit beats into 64-bit beats, flushing odd-length packets cleanly on `s_axis_tlast`
   with exact 8-bit `m_axis_tkeep` masks!) + Z3-verified ARM IHI 0051A stability `HAssert`s!
-/

namespace LambdaHDL.Protocols.AXIS

open LambdaHDL HExpr LambdaHDL.Builder LambdaHDL.Bundle

/-- Bidirectional ARM AMBA AXI4-Stream `BundleSpec` (`dataW`-bit data, `dataW/8`-bit `tkeep`). -/
def axisBundleSpec (dataW : Nat) : BundleSpec :=
  let keepW := max (dataW / 8) 1
  { name := s!"AXIS{dataW}"
    fields := [
      { suffix := "tvalid", ty := .bit,       dir := .fwd },
      { suffix := "tready", ty := .bit,       dir := .rev },
      { suffix := "tdata",  ty := .bv dataW,  dir := .fwd },
      { suffix := "tkeep",  ty := .bv keepW,  dir := .fwd },
      { suffix := "tlast",  ty := .bit,       dir := .fwd }
    ] }

/-- Zero-bubble ARM AMBA AXI4-Stream Skid Buffer (`AXISSkid`) with full `TDATA`/`TKEEP`/`TLAST`
    preservation and 4 live 1-inductive ARM IHI 0051A stability `HAssert`s. -/
def axisSkid (modName : String := "AXISSkid32") (dataW : Nat := 32) : HModule :=
  let keepW := max (dataW / 8) 1
  buildModule modName do
    let sValid ← inputBit "s_axis_tvalid"
    let sData  ← inputBV  "s_axis_tdata" dataW
    let sKeep  ← inputBV  "s_axis_tkeep" keepW
    let sLast  ← inputBit "s_axis_tlast"
    let mReady ← inputBit "m_axis_tready"

    let outV ← reg (ty := .bit)      "out_v_r"  false
    let outD ← reg (ty := .bv dataW) "out_d_r"  (BitVec.ofNat dataW 0)
    let outK ← reg (ty := .bv keepW) "out_k_r"  (BitVec.ofNat keepW 0)
    let outL ← reg (ty := .bit)      "out_l_r"  false

    let skidV ← reg (ty := .bit)      "skid_v_r" false
    let skidD ← reg (ty := .bv dataW) "skid_d_r" (BitVec.ofNat dataW 0)
    let skidK ← reg (ty := .bv keepW) "skid_k_r" (BitVec.ofNat keepW 0)
    let skidL ← reg (ty := .bit)      "skid_l_r" false

    -- 1-inductive ARM IHI 0051A stability monitor shadow regs
    let prevHold ← reg (ty := .bit)      "prev_hold" false
    let prevData ← reg (ty := .bv dataW) "prev_data" (BitVec.ofNat dataW 0)
    let prevKeep ← reg (ty := .bv keepW) "prev_keep" (BitVec.ofNat keepW 0)
    let prevLast ← reg (ty := .bit)      "prev_last" false

    let sReady ← wire "s_ready_w" (~~~skidV.val)
    let inFire  ← wire "in_fire"  (sValid &&& sReady)
    let outFire ← wire "out_fire" (outV.val &&& mReady)
    let outFree ← wire "out_free" (~~~outV.val ||| mReady)

    whenRule "rule_axis_direct" (inFire &&& outFree &&& ~~~skidV.val) do
      assign outV (.litBit true)
      assign outD sData
      assign outK sKeep
      assign outL sLast

    whenRule "rule_axis_capture_skid" (inFire &&& ~~~outFree) do
      assign skidV (.litBit true)
      assign skidD sData
      assign skidK sKeep
      assign skidL sLast

    whenRule "rule_axis_drain_skid" (outFire &&& skidV.val) do
      assign outV  (.litBit true)
      assign outD  skidD.val
      assign outK  skidK.val
      assign outL  skidL.val
      assign skidV (.litBit false)

    whenRule "rule_axis_drain_empty" (outFire &&& ~~~skidV.val &&& ~~~inFire) do
      assign outV (.litBit false)

    alwaysRule "rule_axis_monitor" do
      assign prevHold (outV.val &&& ~~~mReady)
      assign prevData outD.val
      assign prevKeep outK.val
      assign prevLast outL.val

    assertProp "axis_no_skid_when_out_empty" (~~~(skidV.val &&& ~~~outV.val))
      "AXISSkid invariant: skid buffer valid while output stage is empty"
    coverProp "cover_axis_skid_used" (skidV.val &&& outV.val &&& ~~~mReady)
      "Output stalled with the skid stage occupied"
    coverProp "cover_axis_stall" (prevHold.val &&& outV.val)
      "Output held under backpressure (antecedent of the stability monitors)"
    assertProp "axis_tvalid_stable" (~~~prevHold.val ||| outV.val)
      "ARM AXIS violation: TVALID dropped while TREADY was low"
    assertProp "axis_tdata_stable"  (~~~prevHold.val ||| (outD.val === prevData.val))
      "ARM AXIS violation: TDATA changed while TVALID && !TREADY"
    assertProp "axis_tkeep_stable"  (~~~prevHold.val ||| (outK.val === prevKeep.val))
      "ARM AXIS violation: TKEEP changed while TVALID && !TREADY"
    assertProp "axis_tlast_stable"  (~~~prevHold.val ||| ~~~(.bXor outL.val prevLast.val))
      "ARM AXIS violation: TLAST changed while TVALID && !TREADY"

    output "s_axis_tready" sReady
    output "m_axis_tvalid" outV.val
    output "m_axis_tdata"  outD.val
    output "m_axis_tkeep"  outK.val
    output "m_axis_tlast"  outL.val

/-- Streaming 32-bit → 64-bit ARM AMBA AXI4-Stream Width Upsizer (`AXISWidthUp32to64`):
    Packs two consecutive 32-bit beats `(lo, hi)` into a single 64-bit output beat with
    8-bit `tkeep = {hi_keep, lo_keep}` and flushes odd-length packets immediately when
    `s_axis_tlast` arrives on the low half (`tkeep = {4'b0, lo_keep}`)! -/
def axisWidthUp32to64 (modName : String := "AXISWidthUp32to64") : HModule :=
  buildModule modName do
    let sValid ← inputBit "s_axis_tvalid"
    let sData  ← inputBV  "s_axis_tdata" 32
    let sKeep  ← inputBV  "s_axis_tkeep" 4
    let sLast  ← inputBit "s_axis_tlast"
    let mReady ← inputBit "m_axis_tready"

    let hasLo  ← reg (ty := .bit)   "has_lo_r"  false
    let loData ← reg (ty := .bv 32) "lo_data_r" 0#32
    let loKeep ← reg (ty := .bv 4)  "lo_keep_r" 0#4

    let outV ← reg (ty := .bit)   "out_v_r" false
    let outD ← reg (ty := .bv 64) "out_d_r" 0#64
    let outK ← reg (ty := .bv 8)  "out_k_r" 0#8
    let outL ← reg (ty := .bit)   "out_l_r" false

    let prevHold ← reg (ty := .bit)   "prev_hold" false
    let prevData ← reg (ty := .bv 64) "prev_data" 0#64
    let prevKeep ← reg (ty := .bv 8)  "prev_keep" 0#8
    let prevLast ← reg (ty := .bit)   "prev_last" false

    let outFree ← wire "out_free" (~~~outV.val ||| mReady)
    -- Accept low half unconditionally when idle; accept completing beat (or early TLAST) only when outFree!
    let sReady  ← wire "s_ready_w" (.mux (hasLo.val ||| sLast) outFree (.litBit true))
    let inFire  ← wire "in_fire"   (sValid &&& sReady)
    let outFire ← wire "out_fire"  (outV.val &&& mReady)

    -- 1. Capture low 32-bit half (non-last)
    whenRule "rule_cap_lo" (inFire &&& ~~~hasLo.val &&& ~~~sLast) do
      assign hasLo  (.litBit true)
      assign loData sData
      assign loKeep sKeep
      assign outV   (outV.val &&& ~~~mReady)

    -- 2. Flush odd-length 1-beat packet immediately on TLAST when hasLo == 0
    whenRule "rule_flush_odd" (inFire &&& ~~~hasLo.val &&& sLast) do
      assign outV (.litBit true)
      assign outD (HExpr.bvCat (.litBV 0#32) sData)
      assign outK (HExpr.bvCat (.litBV 0#4)  sKeep)
      assign outL (.litBit true)

    -- 3. Complete 64-bit word (hi + lo) when hasLo == 1
    whenRule "rule_emit_pair" (inFire &&& hasLo.val) do
      assign hasLo (.litBit false)
      assign outV  (.litBit true)
      assign outD  (HExpr.bvCat sData loData.val)
      assign outK  (HExpr.bvCat sKeep loKeep.val)
      assign outL  sLast

    -- 4. Drain output beat when no new beat completes
    whenRule "rule_drain_out" (outFire &&& ~~~(inFire &&& (hasLo.val ||| sLast))) do
      assign outV (.litBit false)

    alwaysRule "rule_widthup_monitor" do
      assign prevHold (outV.val &&& ~~~mReady)
      assign prevData outD.val
      assign prevKeep outK.val
      assign prevLast outL.val

    assertProp "widthup_tvalid_stable" (~~~prevHold.val ||| outV.val)
      "AXISWidthUp32to64 violation: TVALID dropped while TREADY was low"
    assertProp "widthup_tdata_stable"  (~~~prevHold.val ||| (outD.val === prevData.val))
      "AXISWidthUp32to64 violation: TDATA changed while TVALID && !TREADY"
    assertProp "widthup_tkeep_stable"  (~~~prevHold.val ||| (outK.val === prevKeep.val))
      "AXISWidthUp32to64 violation: TKEEP changed while TVALID && !TREADY"
    assertProp "widthup_tlast_stable"  (~~~prevHold.val ||| ~~~(.bXor outL.val prevLast.val))
      "AXISWidthUp32to64 violation: TLAST changed while TVALID && !TREADY"

    output "s_axis_tready" sReady
    output "m_axis_tvalid" outV.val
    output "m_axis_tdata"  outD.val
    output "m_axis_tkeep"  outK.val
    output "m_axis_tlast"  outL.val

def axisSkid32Design : HDesign :=
  { top := "AXISSkid32", modules := [axisSkid "AXISSkid32" 32] }

def axisWidthUp32to64Design : HDesign :=
  { top := "AXISWidthUp32to64", modules := [axisWidthUp32to64 "AXISWidthUp32to64"] }

end LambdaHDL.Protocols.AXIS
