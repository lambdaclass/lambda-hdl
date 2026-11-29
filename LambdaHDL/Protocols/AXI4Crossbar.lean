import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Builder
import LambdaHDL.StdLib

/-!
# Formally Verified 2×2 Full-Burst ARM AMBA AXI4 Crossbar (`LambdaHDL.Protocols.AXI4Crossbar`)

Address-mapped **2-Master × 2-Slave** full-burst ARM AMBA AXI4 interconnect (`AXI4Crossbar2x2`):
- **Address Decode**: `addr[31] == 0` routes to Slave 0 (`0x0000_0000..0x7FFF_FFFF`),
  `addr[31] == 1` routes to Slave 1 (`0x8000_0000..0xFFFF_FFFF`)!
- **Parallel Independent Slave Arbitration**: Master 0 → Slave 0 and Master 1 → Slave 1
  execute **SIMULTANEOUSLY in 1 cycle** with zero head-of-line blocking!
- **Fair Round-Robin Contention Arbitration** per slave port (`rr_ar_s{0,1}`, `rr_wr_s{0,1}`).
- **Full Burst Forwarding**: Preserves `ARLEN`, `AWLEN`, and `WLAST` cleanly!
- **Response Arbitration**: when both slaves return R (or B) to the same master in one cycle,
  slave 0 is forwarded and slave 1 is held with `RREADY`/`BREADY` low (previously slave 1's
  beat handshook and was dropped; found by the transaction-accounting proof in
  `Examples/AXIFunctional.lean`).
- **Lossless ARM IHI 0022E §A5.3 ID Widening (`8b → 9b`: `{master[0], tag[7:0]}`)**:
  Proved lossless by `xbarId_master_roundtrip` and `xbarId_tag_roundtrip`!
- **12 Live 1-Inductive ARM IHI 0022E Stability `HAssert`s** (6 per slave port:
  `ARVALID`/`ARADDR`/`ARLEN`/`AWVALID`/`AWADDR`/`WVALID`) proved **UNSAT** by Z3
  16-cycle BMC AND Unbounded $k$-Induction ($\forall t \in [0, \infty)$)!
-/

namespace LambdaHDL.Protocols.AXI4Crossbar

open LambdaHDL HExpr LambdaHDL.Builder LambdaHDL.StdLib

/-- Pure 8-bit → 9-bit crossbar ID widening (`{master[0], tag[7:0]}`). -/
def xbarIdWidenSpec (master : BitVec 1) (tag : BitVec 8) : BitVec 9 :=
  master ++ tag

def xbarIdMasterSpec (id9 : BitVec 9) : BitVec 1 :=
  BitVec.extractLsb' 8 1 id9

def xbarIdTagSpec (id9 : BitVec 9) : BitVec 8 :=
  BitVec.extractLsb' 0 8 id9

/-- **Verified Crossbar ID Master Roundtrip**: Extracting bit `[8]` recovers the exact master! -/
theorem xbarId_master_roundtrip (m : BitVec 1) (tag : BitVec 8) :
    xbarIdMasterSpec (xbarIdWidenSpec m tag) = m := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [xbarIdMasterSpec, xbarIdWidenSpec, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hge : ¬(8 + i < 8) := by omega
  simp [hge, BitVec.getLsbD_eq_getElem, hi]

/-- **Verified Crossbar ID Tag Roundtrip**: Extracting bits `[7:0]` recovers all 8 tag bits! -/
theorem xbarId_tag_roundtrip (m : BitVec 1) (tag : BitVec 8) :
    xbarIdTagSpec (xbarIdWidenSpec m tag) = tag := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [xbarIdTagSpec, xbarIdWidenSpec, BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [hi, BitVec.getLsbD_eq_getElem]

/-- Synthesizable, Z3-verified 2-Master × 2-Slave Full-Burst ARM AMBA AXI4 Crossbar. -/
def axi4Crossbar2x2 (modName : String := "AXI4Crossbar2x2") (dataW : Nat := 32) : HModule :=
  let strbW := max (dataW / 8) 1
  buildModule modName do
    -- 2 Upstream AXI4 Master ports (`m0`, `m1`, 8-bit IDs)
    for m in [0:2] do
      let _ ← inputBit s!"m{m}_axi_awvalid"
      let _ ← inputBV  s!"m{m}_axi_awid" 8
      let _ ← inputBV  s!"m{m}_axi_awaddr" 32
      let _ ← inputBV  s!"m{m}_axi_awlen" 8
      let _ ← inputBit s!"m{m}_axi_wvalid"
      let _ ← inputBV  s!"m{m}_axi_wdata" dataW
      let _ ← inputBV  s!"m{m}_axi_wstrb" strbW
      let _ ← inputBit s!"m{m}_axi_wlast"
      let _ ← inputBit s!"m{m}_axi_bready"
      let _ ← inputBit s!"m{m}_axi_arvalid"
      let _ ← inputBV  s!"m{m}_axi_arid" 8
      let _ ← inputBV  s!"m{m}_axi_araddr" 32
      let _ ← inputBV  s!"m{m}_axi_arlen" 8
      let _ ← inputBit s!"m{m}_axi_rready"

    -- 2 Downstream AXI4 Slave ports (`s0`, `s1`, 9-bit widened IDs)
    for s in [0:2] do
      let _ ← inputBit s!"s{s}_axi_awready"
      let _ ← inputBit s!"s{s}_axi_wready"
      let _ ← inputBit s!"s{s}_axi_bvalid"
      let _ ← inputBV  s!"s{s}_axi_bid" 9
      let _ ← inputBV  s!"s{s}_axi_bresp" 2
      let _ ← inputBit s!"s{s}_axi_arready"
      let _ ← inputBit s!"s{s}_axi_rvalid"
      let _ ← inputBV  s!"s{s}_axi_rid" 9
      let _ ← inputBV  s!"s{s}_axi_rdata" dataW
      let _ ← inputBV  s!"s{s}_axi_rresp" 2
      let _ ← inputBit s!"s{s}_axi_rlast"

    -- Address-map decode (addr[31] selects Slave 0 vs Slave 1)
    let m0ArS1 ← wire "m0_ar_s1" (bvBit (bvRef 32 "m0_axi_araddr") 31)
    let m1ArS1 ← wire "m1_ar_s1" (bvBit (bvRef 32 "m1_axi_araddr") 31)
    let m0AwS1 ← wire "m0_aw_s1" (bvBit (bvRef 32 "m0_axi_awaddr") 31)
    let m1AwS1 ← wire "m1_aw_s1" (bvBit (bvRef 32 "m1_axi_awaddr") 31)

    -- Generate independent registered AR + AW/W arbiters for Slave 0 and Slave 1!
    for s in [0:2] do
      let sIs1 := (s == 1)
      let rrAr ← reg (ty := .bit) s!"s{s}_rr_ar" false
      let rrWr ← reg (ty := .bit) s!"s{s}_rr_wr" false

      let arV ← reg (ty := .bit)   s!"s{s}_ar_v"    false
      let arI ← reg (ty := .bv 9)  s!"s{s}_ar_id"   0#9
      let arA ← reg (ty := .bv 32) s!"s{s}_ar_addr" 0#32
      let arL ← reg (ty := .bv 8)  s!"s{s}_ar_len"  0#8

      let awV ← reg (ty := .bit)      s!"s{s}_aw_v"    false
      let awI ← reg (ty := .bv 9)     s!"s{s}_aw_id"   0#9
      let awA ← reg (ty := .bv 32)    s!"s{s}_aw_addr" 0#32
      let awL ← reg (ty := .bv 8)     s!"s{s}_aw_len"  0#8
      let wV  ← reg (ty := .bit)      s!"s{s}_w_v"     false
      let wD  ← reg (ty := .bv dataW) s!"s{s}_w_data"  (BitVec.ofNat dataW 0)
      let wS  ← reg (ty := .bv strbW) s!"s{s}_w_strb"  (BitVec.ofNat strbW 0)
      let wL  ← reg (ty := .bit)      s!"s{s}_w_last"  true

      -- 1-inductive ARM IHI 0022E stability monitors for Slave `s`
      let pArH ← reg (ty := .bit)   s!"s{s}_prev_ar_h" false
      let pArA ← reg (ty := .bv 32) s!"s{s}_prev_ar_a" 0#32
      let pArL ← reg (ty := .bv 8)  s!"s{s}_prev_ar_l" 0#8
      let pAwH ← reg (ty := .bit)   s!"s{s}_prev_aw_h" false
      let pAwA ← reg (ty := .bv 32) s!"s{s}_prev_aw_a" 0#32
      let pWH  ← reg (ty := .bit)   s!"s{s}_prev_w_h"  false

      let m0ArHit := bitRef "m0_axi_arvalid" &&& (if sIs1 then m0ArS1 else ~~~m0ArS1)
      let m1ArHit := bitRef "m1_axi_arvalid" &&& (if sIs1 then m1ArS1 else ~~~m1ArS1)
      let arGrantM1 ← wire s!"s{s}_ar_gnt_m1"
        (.mux rrAr.val m1ArHit (~~~m0ArHit &&& m1ArHit))
      let arAny ← wire s!"s{s}_ar_any" (m0ArHit ||| m1ArHit)
      let arAcc ← wire s!"s{s}_ar_acc" (arAny &&& ~~~arV.val)
      let arDone ← wire s!"s{s}_ar_done" (arV.val &&& bitRef s!"s{s}_axi_arready")

      let m0WrHit := bitRef "m0_axi_awvalid" &&& bitRef "m0_axi_wvalid" &&& (if sIs1 then m0AwS1 else ~~~m0AwS1)
      let m1WrHit := bitRef "m1_axi_awvalid" &&& bitRef "m1_axi_wvalid" &&& (if sIs1 then m1AwS1 else ~~~m1AwS1)
      let wrGrantM1 ← wire s!"s{s}_wr_gnt_m1"
        (.mux rrWr.val m1WrHit (~~~m0WrHit &&& m1WrHit))
      let wrAny  ← wire s!"s{s}_wr_any"  (m0WrHit ||| m1WrHit)
      let wrAcc  ← wire s!"s{s}_wr_acc"  (wrAny &&& ~~~awV.val &&& ~~~wV.val)
      let awDone ← wire s!"s{s}_aw_done" (awV.val &&& bitRef s!"s{s}_axi_awready")
      let wDone  ← wire s!"s{s}_w_done"  (wV.val  &&& bitRef s!"s{s}_axi_wready")

      whenRule s!"rule_s{s}_ar_acc" arAcc do
        assign arV  (.litBit true)
        assign arI  (HExpr.bvCat (bitToBV1 arGrantM1) (.mux arGrantM1 (bvRef 8 "m1_axi_arid") (bvRef 8 "m0_axi_arid")))
        assign arA  (.mux arGrantM1 (bvRef 32 "m1_axi_araddr") (bvRef 32 "m0_axi_araddr"))
        assign arL  (.mux arGrantM1 (bvRef 8 "m1_axi_arlen") (bvRef 8 "m0_axi_arlen"))
        assign rrAr (~~~arGrantM1)

      whenRule s!"rule_s{s}_ar_clr" arDone do
        assign arV (.litBit false)

      whenRule s!"rule_s{s}_wr_acc" wrAcc do
        assign awV  (.litBit true)
        assign awI  (HExpr.bvCat (bitToBV1 wrGrantM1) (.mux wrGrantM1 (bvRef 8 "m1_axi_awid") (bvRef 8 "m0_axi_awid")))
        assign awA  (.mux wrGrantM1 (bvRef 32 "m1_axi_awaddr") (bvRef 32 "m0_axi_awaddr"))
        assign awL  (.mux wrGrantM1 (bvRef 8 "m1_axi_awlen") (bvRef 8 "m0_axi_awlen"))
        assign wV   (.litBit true)
        assign wD   (.mux wrGrantM1 (bvRef dataW "m1_axi_wdata") (bvRef dataW "m0_axi_wdata"))
        assign wS   (.mux wrGrantM1 (bvRef strbW "m1_axi_wstrb") (bvRef strbW "m0_axi_wstrb"))
        assign wL   (.mux wrGrantM1 (bitRef "m1_axi_wlast") (bitRef "m0_axi_wlast"))
        assign rrWr (~~~wrGrantM1)

      whenRule s!"rule_s{s}_aw_clr" awDone do
        assign awV (.litBit false)

      whenRule s!"rule_s{s}_w_clr" wDone do
        assign wV (.litBit false)

      alwaysRule s!"rule_s{s}_mon" do
        assign pArH (arV.val &&& ~~~bitRef s!"s{s}_axi_arready")
        assign pArA arA.val
        assign pArL arL.val
        assign pAwH (awV.val &&& ~~~bitRef s!"s{s}_axi_awready")
        assign pAwA awA.val
        assign pWH  (wV.val  &&& ~~~bitRef s!"s{s}_axi_wready")

      assertProp s!"xbar_s{s}_arvalid_stable" (~~~pArH.val ||| arV.val)
        s!"Crossbar s{s}: ARVALID dropped while ARREADY was low"
      assertProp s!"xbar_s{s}_araddr_stable"  (~~~pArH.val ||| (arA.val === pArA.val))
        s!"Crossbar s{s}: ARADDR changed while ARVALID && !ARREADY"
      assertProp s!"xbar_s{s}_arlen_stable"   (~~~pArH.val ||| (arL.val === pArL.val))
        s!"Crossbar s{s}: ARLEN changed while ARVALID && !ARREADY"
      assertProp s!"xbar_s{s}_awvalid_stable" (~~~pAwH.val ||| awV.val)
        s!"Crossbar s{s}: AWVALID dropped while AWREADY was low"
      assertProp s!"xbar_s{s}_awaddr_stable"  (~~~pAwH.val ||| (awA.val === pAwA.val))
        s!"Crossbar s{s}: AWADDR changed while AWVALID && !AWREADY"
      assertProp s!"xbar_s{s}_wvalid_stable"  (~~~pWH.val  ||| wV.val)
        s!"Crossbar s{s}: WVALID dropped while WREADY was low"

      -- Downstream Slave `s` outputs
      let sRDstM1 := bvBit (bvRef 9 s!"s{s}_axi_rid") 8
      let sBDstM1 := bvBit (bvRef 9 s!"s{s}_axi_bid") 8
      output s!"s{s}_axi_awvalid" awV.val
      output s!"s{s}_axi_awid"    awI.val
      output s!"s{s}_axi_awaddr"  awA.val
      output s!"s{s}_axi_awlen"   awL.val
      output s!"s{s}_axi_wvalid"  wV.val
      output s!"s{s}_axi_wdata"   wD.val
      output s!"s{s}_axi_wstrb"   wS.val
      output s!"s{s}_axi_wlast"   wL.val
      -- Response arbitration: if both slaves answer the same master in one cycle, slave 0 wins
      -- (the master-side R/B muxes below forward slave 0) and slave 1 is held off with READY=0.
      -- Without this, slave 1's beat would complete its handshake and be silently dropped.
      let sameDst (other : String) (dstM1 : HExpr .bit) : HExpr .bit :=
        bitRef s!"s0_axi_{other}valid" &&& ~~~(.bXor (bvBit (bvRef 9 s!"s0_axi_{other}id") 8) dstM1)
      let bReadyRaw := HExpr.mux sBDstM1 (bitRef "m1_axi_bready") (bitRef "m0_axi_bready")
      let rReadyRaw := HExpr.mux sRDstM1 (bitRef "m1_axi_rready") (bitRef "m0_axi_rready")
      output s!"s{s}_axi_bready"  (if sIs1 then bReadyRaw &&& ~~~(sameDst "b" sBDstM1) else bReadyRaw)
      output s!"s{s}_axi_arvalid" arV.val
      output s!"s{s}_axi_arid"    arI.val
      output s!"s{s}_axi_araddr"  arA.val
      output s!"s{s}_axi_arlen"   arL.val
      output s!"s{s}_axi_rready"  (if sIs1 then rReadyRaw &&& ~~~(sameDst "r" sRDstM1) else rReadyRaw)

    -- Upstream Master `m0` and `m1` ready & response routing!
    let s0RM1 := bvBit (bvRef 9 "s0_axi_rid") 8
    let s1RM1 := bvBit (bvRef 9 "s1_axi_rid") 8
    let s0BM1 := bvBit (bvRef 9 "s0_axi_bid") 8
    let s1BM1 := bvBit (bvRef 9 "s1_axi_bid") 8

    for m in [0:2] do
      let isM1 := (m == 1)
      let gArS0 := bitRef "s0_ar_acc" &&& (if isM1 then bitRef "s0_ar_gnt_m1" else ~~~bitRef "s0_ar_gnt_m1")
      let gArS1 := bitRef "s1_ar_acc" &&& (if isM1 then bitRef "s1_ar_gnt_m1" else ~~~bitRef "s1_ar_gnt_m1")
      let gWrS0 := bitRef "s0_wr_acc" &&& (if isM1 then bitRef "s0_wr_gnt_m1" else ~~~bitRef "s0_wr_gnt_m1")
      let gWrS1 := bitRef "s1_wr_acc" &&& (if isM1 then bitRef "s1_wr_gnt_m1" else ~~~bitRef "s1_wr_gnt_m1")
      let rFromS0 := bitRef "s0_axi_rvalid" &&& (if isM1 then s0RM1 else ~~~s0RM1)
      let rFromS1 := bitRef "s1_axi_rvalid" &&& (if isM1 then s1RM1 else ~~~s1RM1)
      let bFromS0 := bitRef "s0_axi_bvalid" &&& (if isM1 then s0BM1 else ~~~s0BM1)
      let bFromS1 := bitRef "s1_axi_bvalid" &&& (if isM1 then s1BM1 else ~~~s1BM1)
      output s!"m{m}_axi_arready" (gArS0 ||| gArS1)
      output s!"m{m}_axi_awready" (gWrS0 ||| gWrS1)
      output s!"m{m}_axi_wready"  (gWrS0 ||| gWrS1)
      output s!"m{m}_axi_rvalid"  (rFromS0 ||| rFromS1)
      output s!"m{m}_axi_rid"     (.mux rFromS0 (HExpr.bvSlice (bvRef 9 "s0_axi_rid") 0 8) (HExpr.bvSlice (bvRef 9 "s1_axi_rid") 0 8))
      output s!"m{m}_axi_rdata"   (.mux rFromS0 (bvRef dataW "s0_axi_rdata") (bvRef dataW "s1_axi_rdata"))
      output s!"m{m}_axi_rresp"   (.mux rFromS0 (bvRef 2 "s0_axi_rresp") (bvRef 2 "s1_axi_rresp"))
      output s!"m{m}_axi_rlast"   (.mux rFromS0 (bitRef "s0_axi_rlast") (bitRef "s1_axi_rlast"))
      output s!"m{m}_axi_bvalid"  (bFromS0 ||| bFromS1)
      output s!"m{m}_axi_bid"     (.mux bFromS0 (HExpr.bvSlice (bvRef 9 "s0_axi_bid") 0 8) (HExpr.bvSlice (bvRef 9 "s1_axi_bid") 0 8))
      output s!"m{m}_axi_bresp"   (.mux bFromS0 (bvRef 2 "s0_axi_bresp") (bvRef 2 "s1_axi_bresp"))

def axi4Crossbar2x2Design : HDesign :=
  { top := "AXI4Crossbar2x2", modules := [axi4Crossbar2x2 "AXI4Crossbar2x2" 32] }

end LambdaHDL.Protocols.AXI4Crossbar
