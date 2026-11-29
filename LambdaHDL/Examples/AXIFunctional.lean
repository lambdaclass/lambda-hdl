import LambdaHDL.Core.Builder
import LambdaHDL.Protocols.AXI4
import LambdaHDL.Protocols.AXI4Lite
import LambdaHDL.Protocols.AXI4Mux4
import LambdaHDL.Protocols.AXI4Crossbar
import LambdaHDL.Protocols.AXIS

/-!
# Functional (transaction-level) proof harnesses for the AXI blocks

The stability monitors inside the AXI modules (`prev_*` shadow registers) only say that a
registered channel does not change while stalled; they hold after one transition from any
state. The harnesses here add port-level reference models and check what the blocks are for:

- `AXI4LiteCSR`: every RW/W1P register equals a reference register file updated by the
  committed AW+W writes, B and R appear exactly once per write/read, and a read returns the
  reference value at the address (so a write followed by a read returns the written data).
- `AXI4Mux4`, `AXI4Crossbar2x2`: requests are forwarded with the right widened ID, address and
  data; for a symbolic (universally quantified) transaction ID, the number of requests the
  master issued equals the number in flight downstream plus the number the slave(s) still owe,
  so no response is lost, duplicated, or delivered to a master without an outstanding request.
- `AXISWidthUp32to64`: every output beat is `{second, first}` of two consecutive input beats
  (or the zero-extended single beat of an odd packet), and no completed beat is dropped.
- `SplitToAXI4Bridge`: the AR / AW / W channels carry exactly the accepted request's address,
  ID, length, data, strobes and WLAST, including the beats of a 4-beat write burst.

Monitors read only DUT ports (`observe_<output>` wires and DUT inputs), plus a few internal
registers in the strengthening invariants marked `inv_` that make the properties 1-inductive.
Slave-side behaviour that the blocks rely on (a slave only answers IDs it has outstanding) and
a bound on outstanding transactions are explicit `HAssume`s.
-/

namespace LambdaHDL.Examples.AXIFunctional

open LambdaHDL HExpr LambdaHDL.Builder

/-- Merge a port-level monitor into `dut`: every DUT output `o` is visible to the monitor as the
    wire `observe_o`. The DUT's own registers, rules and assertions are kept unchanged. -/
def attachMonitor (dut monitor : HModule) (suffix : String) : HModule :=
  let observed : List WireDecl := dut.outputs.map fun o =>
    { name := "observe_" ++ o.name, ty := o.ty, expr := o.expr, domain := o.domain }
  { dut with
    name := dut.name ++ suffix
    inputs := dut.inputs.append monitor.inputs
    regs := dut.regs.append monitor.regs
    wires := (dut.wires.append observed).append monitor.wires
    rules := dut.rules.append monitor.rules
    asserts := dut.asserts.append monitor.asserts
    assumes := dut.assumes.append monitor.assumes
    covers := dut.covers.append monitor.covers }

private def ob (n : String) : HExpr .bit := .ref .bit ("observe_" ++ n)
private def ov (w : Nat) (n : String) : HExpr (.bv w) := .ref (.bv w) ("observe_" ++ n)
private def ib (n : String) : HExpr .bit := .ref .bit n
private def iv (w : Nat) (n : String) : HExpr (.bv w) := .ref (.bv w) n
private def beq (a b : HExpr .bit) : HExpr .bit := ~~~(.bXor a b)
private def imp (a b : HExpr .bit) : HExpr .bit := ~~~a ||| b
private def lit (w v : Nat) : HExpr (.bv w) := .litBV (BitVec.ofNat w v)
private def b2v (w : Nat) (b : HExpr .bit) : HExpr (.bv w) := HExpr.bvZext (bitToBV1 b) w
private def sel4 {t : HType} (s : HExpr (.bv 2)) (f : Nat → HExpr t) : HExpr t :=
  HExpr.mux4 s (f 0) (f 1) (f 2) (f 3)
private def sel2 {t : HType} (m1 : HExpr .bit) (f : Nat → HExpr t) : HExpr t :=
  .mux m1 (f 1) (f 0)
private def anyOf (xs : List (HExpr .bit)) : HExpr .bit := xs.foldl (· ||| ·) (.litBit false)
private def atMostOne (xs : List (HExpr .bit)) : HExpr .bit :=
  (xs.zipIdx.flatMap fun (a, i) => (xs.drop (i + 1)).map fun b => ~~~(a &&& b)).foldl (· &&& ·) (.litBit true)

/-- A symbolic input that is constant over the whole trace (a universally quantified value). -/
private def constantInput (name : String) (w : Nat) : ModuleM (HExpr (.bv w)) := do
  let x ← inputBV name w
  let seen ← reg (ty := .bit) (name ++ "_seen") false
  let prev ← reg (ty := .bv w) (name ++ "_prev") (BitVec.ofNat w 0)
  assumeProp (name ++ "_fixed") (~~~seen.val ||| (x === prev.val))
    s!"{name} is one fixed value for the whole trace"
  alwaysRule (name ++ "_sample") do
    assign seen (.litBit true)
    assign prev x
  pure x

/-- Outstanding-transaction counter bookkeeping: `cnt' = cnt + inc - dec`. -/
private def counterNext (cnt : HExpr (.bv 4)) (inc dec : HExpr .bit) : HExpr (.bv 4) :=
  cnt + b2v 4 inc - b2v 4 dec

/-! ## AXI4-Lite CSR: reference register file -/

open LambdaHDL.Protocols.AXI4Lite in
/-- Reference model for `axi4LiteCSR _ csrs`: AW/W are paired port-side; a write commits in
    the cycle both are present, a read samples the reference registers at the AR handshake. -/
def csrMonitor (csrs : List CSRDecl) : HModule := buildModule "AXI4LiteCSRSpec" do
  let awaddr := iv 12 "s_axil_awaddr"
  let wdata  := iv 32 "s_axil_wdata"
  let araddr := iv 12 "s_axil_araddr"
  let atAddr (a : HExpr (.bv 12)) (off : Nat) : HExpr .bit := a === lit 12 off
  let awHs ← wire "spec_aw_hs" (ib "s_axil_awvalid" &&& ob "s_axil_awready")
  let wHs  ← wire "spec_w_hs"  (ib "s_axil_wvalid"  &&& ob "s_axil_wready")
  let arHs ← wire "spec_ar_hs" (ib "s_axil_arvalid" &&& ob "s_axil_arready")
  let rHs  ← wire "spec_r_hs"  (ob "s_axil_rvalid"  &&& ib "s_axil_rready")
  let bHs  ← wire "spec_b_hs"  (ob "s_axil_bvalid"  &&& ib "s_axil_bready")
  let awPend ← reg (ty := .bit)    "spec_aw_pend" false
  let awAddr ← reg (ty := .bv 12)  "spec_aw_addr" 0#12
  let wPend  ← reg (ty := .bit)    "spec_w_pend"  false
  let wData  ← reg (ty := .bv 32)  "spec_w_data"  0#32
  let bPend  ← reg (ty := .bit)    "spec_b_pend"  false
  let rPend  ← reg (ty := .bit)    "spec_r_pend"  false
  let rData  ← reg (ty := .bv 32)  "spec_r_data"  0#32
  let commit ← wire "spec_commit" ((awPend.val ||| awHs) &&& (wPend.val ||| wHs))
  let cAddr  ← wire "spec_commit_addr" (.mux awPend.val awAddr.val awaddr)
  let cData  ← wire "spec_commit_data" (.mux wPend.val wData.val wdata)
  -- Reference register file
  let mut rw : List (CSRDecl × RegRef (.bv 32)) := []
  let mut w1p : List (CSRDecl × RegRef .bit) := []
  let mut readCases : List (HExpr .bit × HExpr (.bv 32)) := []
  for c in csrs do
    match c.access with
    | .rw initVal =>
      let r ← reg (ty := .bv 32) s!"spec_{c.name}" initVal
      rw := rw ++ [(c, r)]
      readCases := readCases ++ [(atAddr araddr c.byteOffset, r.val)]
    | .w1p =>
      let r ← reg (ty := .bit) s!"spec_{c.name}_pulse" false
      w1p := w1p ++ [(c, r)]
    | .ro => readCases := readCases ++ [(atAddr araddr c.byteOffset, iv 32 (c.name ++ "_in"))]
  let expect ← wire "spec_read_value" (priorityMux readCases (lit 32 0))
  -- Ghost state for the write-then-read cover on the first RW register
  let written ← reg (ty := .bit) "spec_first_rw_written" false
  let rFromWrite ← reg (ty := .bit) "spec_r_after_write" false
  let firstRw := rw.head?
  let firstHit : HExpr .bit := match firstRw with
    | some (c, _) => commit &&& atAddr cAddr c.byteOffset
    | none => .litBit false
  let firstRead : HExpr .bit := match firstRw with
    | some (c, _) => atAddr araddr c.byteOffset
    | none => .litBit false
  alwaysRule "spec_csr_step" do
    assign awPend (~~~commit &&& (awPend.val ||| awHs))
    assign awAddr (.mux awHs awaddr awAddr.val)
    assign wPend  (~~~commit &&& (wPend.val ||| wHs))
    assign wData  (.mux wHs wdata wData.val)
    assign bPend  (commit ||| (bPend.val &&& ~~~bHs))
    assign rPend  (arHs ||| (rPend.val &&& ~~~rHs))
    assign rData  (.mux arHs expect rData.val)
    assign written (written.val ||| firstHit)
    assign rFromWrite (.mux arHs (firstRead &&& written.val) rFromWrite.val)
    for (c, r) in rw do
      assign r (.mux (commit &&& atAddr cAddr c.byteOffset) cData r.val)
    for (c, r) in w1p do
      assign r (commit &&& atAddr cAddr c.byteOffset &&& bvBit cData 0)
  -- Functional properties
  for (c, r) in rw do
    assertProp s!"csr_{c.name}_matches_spec" (ov 32 (c.name ++ "_out") === r.val)
      s!"CSR {c.name} differs from the reference register file"
  for (c, r) in w1p do
    assertProp s!"csr_{c.name}_pulse_matches_spec" (beq (ob (c.name ++ "_pulse")) r.val)
      s!"CSR {c.name} pulse differs from the reference"
  assertProp "csr_b_iff_committed_write" (beq (ob "s_axil_bvalid") bPend.val)
    "BVALID must be high exactly while a committed write awaits its response"
  assertProp "csr_bresp_okay" (imp (ob "s_axil_bvalid") (ov 2 "s_axil_bresp" === lit 2 0))
    "BRESP must be OKAY"
  assertProp "csr_single_write_in_flight" (~~~(commit &&& bPend.val))
    "A second write committed before the first write's B response"
  assertProp "csr_r_iff_accepted_read" (beq (ob "s_axil_rvalid") rPend.val)
    "RVALID must be high exactly while an accepted read awaits its response"
  assertProp "csr_read_returns_spec" (imp (ob "s_axil_rvalid") (ov 32 "s_axil_rdata" === rData.val))
    "RDATA differs from the reference register value at the AR handshake"
  -- Strengthening invariants (AW/W capture registers track the port-level pending state)
  assertProp "inv_csr_aw_hold" (beq (ib "aw_hold_r") awPend.val &&& imp awPend.val (iv 12 "aw_addr_r" === awAddr.val))
    "aw_hold_r / aw_addr_r track the pending AW"
  assertProp "inv_csr_w_hold" (beq (ib "w_hold_r") wPend.val &&& imp wPend.val (iv 32 "w_data_r" === wData.val))
    "w_hold_r / w_data_r track the pending W"
  assertProp "inv_csr_holds_exclusive" (~~~(awPend.val &&& wPend.val))
    "AW and W are never both pending without a commit"
  -- Reachability witnesses
  match firstRw with
  | some (c, _) =>
    let initVal : BitVec 32 := match c.access with | .rw v => v | _ => 0#32
    coverProp "cover_csr_write_then_read"
      (rHs &&& rFromWrite.val &&& (ov 32 "s_axil_rdata" =/= .litBV initVal))
      s!"A write to {c.name} followed by a read returns the written (non-reset) value"
  | none => pure ()
  coverProp "cover_csr_aw_before_w" (commit &&& awPend.val &&& ~~~wPend.val)
    "A write whose AW arrived before its W commits"
  coverProp "cover_csr_w_before_aw" (commit &&& wPend.val &&& ~~~awPend.val)
    "A write whose W arrived before its AW commits"
  coverProp "cover_csr_b_stall" (ib "prev_b_hold" &&& ob "s_axil_bvalid")
    "B response held under backpressure (antecedent of the B stability monitors)"
  coverProp "cover_csr_r_stall" (ib "prev_r_hold" &&& ob "s_axil_rvalid")
    "R response held under backpressure (antecedent of the R stability monitors)"
  match w1p.head? with
  | some (c, _) => coverProp "cover_csr_pulse" (ob (c.name ++ "_pulse")) s!"{c.name} pulses"
  | none => pure ()

open LambdaHDL.Protocols.AXI4Lite in
def csrHarness (dut : HModule := gpuAXI4LiteCSR) : HModule :=
  attachMonitor dut (csrMonitor gpuSoCCSRs) "_Func"

/-! ## AXI4Mux4: request forwarding and per-ID transaction accounting -/

def mux4Monitor : HModule := buildModule "AXI4Mux4Spec" do
  let wid ← constantInput "spec_wid" 10
  let wm := HExpr.bvSlice wid 8 2
  let wtag := HExpr.bvSlice wid 0 8
  -- Upstream / downstream handshakes
  let mArHs (c : Nat) : HExpr .bit := ib s!"m{c}_axi_arvalid" &&& ob s!"m{c}_axi_arready"
  let mWrHs (c : Nat) : HExpr .bit :=
    ib s!"m{c}_axi_awvalid" &&& ib s!"m{c}_axi_wvalid" &&& ob s!"m{c}_axi_awready"
  let sArHs := ob "s_axi_arvalid" &&& ib "s_axi_arready"
  let sAwHs := ob "s_axi_awvalid" &&& ib "s_axi_awready"
  let sWHs  := ob "s_axi_wvalid"  &&& ib "s_axi_wready"
  -- (1) Request forwarding: the registered downstream request is the accepted upstream one
  let anyAr := anyOf ((List.range 4).map mArHs)
  let anyWr := anyOf ((List.range 4).map mWrHs)
  let arId : HExpr (.bv 10) := priorityMux ((List.range 4).map fun c =>
    (mArHs c, HExpr.bvCat (lit 2 c) (iv 8 s!"m{c}_axi_arid"))) (lit 10 0)
  let arAddr : HExpr (.bv 32) := priorityMux ((List.range 4).map fun c => (mArHs c, iv 32 s!"m{c}_axi_araddr")) (lit 32 0)
  let arLen  : HExpr (.bv 8)  := priorityMux ((List.range 4).map fun c => (mArHs c, iv 8 s!"m{c}_axi_arlen")) (lit 8 0)
  let awId : HExpr (.bv 10) := priorityMux ((List.range 4).map fun c =>
    (mWrHs c, HExpr.bvCat (lit 2 c) (iv 8 s!"m{c}_axi_awid"))) (lit 10 0)
  let awAddr : HExpr (.bv 32) := priorityMux ((List.range 4).map fun c => (mWrHs c, iv 32 s!"m{c}_axi_awaddr")) (lit 32 0)
  let wData : HExpr (.bv 128) := priorityMux ((List.range 4).map fun c => (mWrHs c, iv 128 s!"m{c}_axi_wdata")) (lit 128 0)
  let wStrb : HExpr (.bv 16) := priorityMux ((List.range 4).map fun c => (mWrHs c, iv 16 s!"m{c}_axi_wstrb")) (lit 16 0)
  let arPend ← reg (ty := .bit) "spec_ar_pend" false
  let arIdR  ← reg (ty := .bv 10) "spec_ar_id" 0#10
  let arAdR  ← reg (ty := .bv 32) "spec_ar_addr" 0#32
  let arLnR  ← reg (ty := .bv 8) "spec_ar_len" 0#8
  let awPend ← reg (ty := .bit) "spec_aw_pend" false
  let awIdR  ← reg (ty := .bv 10) "spec_aw_id" 0#10
  let awAdR  ← reg (ty := .bv 32) "spec_aw_addr" 0#32
  let wPend  ← reg (ty := .bit) "spec_w_pend" false
  let wDatR  ← reg (ty := .bv 128) "spec_w_data" 0#128
  let wStbR  ← reg (ty := .bv 16) "spec_w_strb" 0#16
  alwaysRule "spec_mux_fwd" do
    assign arPend (anyAr ||| (arPend.val &&& ~~~sArHs))
    assign arIdR (.mux anyAr arId arIdR.val)
    assign arAdR (.mux anyAr arAddr arAdR.val)
    assign arLnR (.mux anyAr arLen arLnR.val)
    assign awPend (anyWr ||| (awPend.val &&& ~~~sAwHs))
    assign awIdR (.mux anyWr awId awIdR.val)
    assign awAdR (.mux anyWr awAddr awAdR.val)
    assign wPend (anyWr ||| (wPend.val &&& ~~~sWHs))
    assign wDatR (.mux anyWr wData wDatR.val)
    assign wStbR (.mux anyWr wStrb wStbR.val)
  assertProp "mux_one_ar_grant" (atMostOne ((List.range 4).map fun c => ob s!"m{c}_axi_arready"))
    "At most one master's AR is accepted per cycle"
  assertProp "mux_one_wr_grant" (atMostOne ((List.range 4).map fun c => ob s!"m{c}_axi_awready"))
    "At most one master's AW/W is accepted per cycle"
  assertProp "mux_ar_forwarded" (beq (ob "s_axi_arvalid") arPend.val &&&
      imp arPend.val ((ov 10 "s_axi_arid" === arIdR.val) &&& (ov 32 "s_axi_araddr" === arAdR.val) &&&
        (ov 8 "s_axi_arlen" === arLnR.val)))
    "Downstream AR is exactly the accepted upstream AR with ID {master, tag}"
  assertProp "mux_aw_forwarded" (beq (ob "s_axi_awvalid") awPend.val &&&
      imp awPend.val ((ov 10 "s_axi_awid" === awIdR.val) &&& (ov 32 "s_axi_awaddr" === awAdR.val)))
    "Downstream AW is exactly the accepted upstream AW with ID {master, tag}"
  assertProp "mux_w_forwarded" (beq (ob "s_axi_wvalid") wPend.val &&&
      imp wPend.val ((ov 128 "s_axi_wdata" === wDatR.val) &&& (ov 16 "s_axi_wstrb" === wStbR.val)))
    "Downstream W carries exactly the accepted upstream write data and strobes"
  -- (2) Accounting for the symbolic transaction ID `spec_wid = {master, tag}`
  let upAr ← wire "spec_up_ar" (sel4 wm fun c => mArHs c &&& (iv 8 s!"m{c}_axi_arid" === wtag))
  let xAr  ← wire "spec_x_ar"  (ob "s_axi_arvalid" &&& (ov 10 "s_axi_arid" === wid))
  let dnAr ← wire "spec_dn_ar" (xAr &&& ib "s_axi_arready")
  let upR  ← wire "spec_up_r" (sel4 wm fun c =>
    ob s!"m{c}_axi_rvalid" &&& ib s!"m{c}_axi_rready" &&& ob s!"m{c}_axi_rlast" &&& (ov 8 s!"m{c}_axi_rid" === wtag))
  let dnR  ← wire "spec_dn_r" (ib "s_axi_rvalid" &&& ob "s_axi_rready" &&& ib "s_axi_rlast" &&& (iv 10 "s_axi_rid" === wid))
  let upAw ← wire "spec_up_aw" (sel4 wm fun c => mWrHs c &&& (iv 8 s!"m{c}_axi_awid" === wtag))
  let xAw  ← wire "spec_x_aw"  (ob "s_axi_awvalid" &&& (ov 10 "s_axi_awid" === wid))
  let dnAw ← wire "spec_dn_aw" (xAw &&& ib "s_axi_awready")
  let upB  ← wire "spec_up_b" (sel4 wm fun c =>
    ob s!"m{c}_axi_bvalid" &&& ib s!"m{c}_axi_bready" &&& (ov 8 s!"m{c}_axi_bid" === wtag))
  let dnB  ← wire "spec_dn_b" (ib "s_axi_bvalid" &&& ob "s_axi_bready" &&& (iv 10 "s_axi_bid" === wid))
  let rdUp ← reg (ty := .bv 4) "spec_rd_up" 0#4
  let rdDn ← reg (ty := .bv 4) "spec_rd_dn" 0#4
  let wrUp ← reg (ty := .bv 4) "spec_wr_up" 0#4
  let wrDn ← reg (ty := .bv 4) "spec_wr_dn" 0#4
  let otherR ← reg (ty := .bit) "spec_other_master_r" false
  alwaysRule "spec_mux_count" do
    assign rdUp (counterNext rdUp.val upAr upR)
    assign rdDn (counterNext rdDn.val dnAr dnR)
    assign wrUp (counterNext wrUp.val upAw upB)
    assign wrDn (counterNext wrDn.val dnAw dnB)
    assign otherR (otherR.val ||| (ib "s_axi_rvalid" &&& ob "s_axi_rready" &&&
      (HExpr.bvSlice (iv 10 "s_axi_rid") 8 2 =/= wm)))
  assumeProp "env_slave_r_outstanding" (imp (ib "s_axi_rvalid" &&& (iv 10 "s_axi_rid" === wid)) (bvRedOr rdDn.val))
    "The slave only returns R beats for an ID it has outstanding"
  assumeProp "env_slave_b_outstanding" (imp (ib "s_axi_bvalid" &&& (iv 10 "s_axi_bid" === wid)) (bvRedOr wrDn.val))
    "The slave only returns B for an ID it has outstanding"
  assumeProp "env_master_rd_bounded" (imp (sel4 wm fun c => ib s!"m{c}_axi_arvalid" &&& (iv 8 s!"m{c}_axi_arid" === wtag))
      (rdUp.val =/= lit 4 15)) "At most 15 outstanding reads per ID"
  assumeProp "env_master_wr_bounded" (imp (sel4 wm fun c => ib s!"m{c}_axi_awvalid" &&& (iv 8 s!"m{c}_axi_awid" === wtag))
      (wrUp.val =/= lit 4 15)) "At most 15 outstanding writes per ID"
  let w5 (x : HExpr (.bv 4)) : HExpr (.bv 5) := HExpr.bvZext x 5
  assertProp "mux_rd_conserved" (w5 rdUp.val === w5 rdDn.val + b2v 5 xAr)
    "Reads issued by the master = reads owed by the slave + the one in the AR register (none lost or duplicated)"
  assertProp "mux_wr_conserved" (w5 wrUp.val === w5 wrDn.val + b2v 5 xAw)
    "Writes issued by the master = writes owed by the slave + the one in the AW register"
  assertProp "mux_r_only_when_outstanding" (imp (sel4 wm fun c =>
      ob s!"m{c}_axi_rvalid" &&& (ov 8 s!"m{c}_axi_rid" === wtag)) (bvRedOr rdUp.val))
    "A master never sees an R beat for an ID it has no read outstanding on"
  assertProp "mux_b_only_when_outstanding" (imp (sel4 wm fun c =>
      ob s!"m{c}_axi_bvalid" &&& (ov 8 s!"m{c}_axi_bid" === wtag)) (bvRedOr wrUp.val))
    "A master never sees a B for an ID it has no write outstanding on"
  -- Reachability witnesses
  coverProp "cover_mux_rd_roundtrip" upR "A read for the watched ID completes back at its master"
  coverProp "cover_mux_wr_roundtrip" upB "A write for the watched ID completes back at its master"
  coverProp "cover_mux_two_rd_outstanding" (rdUp.val === lit 4 2) "Two reads with the same ID outstanding"
  coverProp "cover_mux_two_masters_routed" (upR &&& otherR.val)
    "Responses for two different masters are routed, then the watched ID completes"
  coverProp "cover_mux_ar_stall" (ib "prev_ar_hold" &&& ob "s_axi_arvalid") "AR held under backpressure"
  coverProp "cover_mux_aw_stall" (ib "prev_aw_hold" &&& ob "s_axi_awvalid") "AW held under backpressure"
  coverProp "cover_mux_w_stall" (ib "prev_w_hold" &&& ob "s_axi_wvalid") "W held under backpressure"

def mux4Harness (dut : HModule := LambdaHDL.Protocols.AXI4Mux4.axi4Mux4) : HModule :=
  attachMonitor dut mux4Monitor "_Func"

/-- Mutant: the downstream ARID takes its master bits from the round-robin pointer instead of
    the grant, so responses go back to the wrong master. -/
def mux4WrongIdMutant : HModule :=
  let dut := LambdaHDL.Protocols.AXI4Mux4.axi4Mux4
  mux4Harness { dut with rules := dut.rules.map fun r =>
    if r.name == "rule_ar_accept" then
      { r with updates := r.updates.map fun u => match u with
        | .setReg "ar_id_r" _ _ =>
          .setReg "ar_id_r" (.bv 10) (HExpr.bvCat (iv 2 "rr_ar_r") (iv 8 "ar_sel_id"))
        | u => u }
    else r }

/-! ## AXI4Crossbar2x2: forwarding per slave and per-ID accounting across both slaves -/

def crossbarMonitor (dataW : Nat := 32) : HModule := buildModule "AXI4Crossbar2x2Spec" do
  let strbW := max (dataW / 8) 1
  let wid ← constantInput "spec_wid" 9
  let wm := bvBit wid 8
  let wtag := HExpr.bvSlice wid 0 8
  let toSlave (addr : HExpr (.bv 32)) (k : Nat) : HExpr .bit := if k == 1 then bvBit addr 31 else ~~~(bvBit addr 31)
  let mArHs (m : Nat) : HExpr .bit := ib s!"m{m}_axi_arvalid" &&& ob s!"m{m}_axi_arready"
  let mWrHs (m : Nat) : HExpr .bit :=
    ib s!"m{m}_axi_awvalid" &&& ib s!"m{m}_axi_wvalid" &&& ob s!"m{m}_axi_awready"
  let w6 (x : HExpr (.bv 4)) : HExpr (.bv 6) := HExpr.bvZext x 6
  let mut rdDns : List (RegRef (.bv 4)) := []
  let mut wrDns : List (RegRef (.bv 4)) := []
  let mut xArs : List (HExpr .bit) := []
  let mut xAws : List (HExpr .bit) := []
  for k in [0:2] do
    let s := s!"s{k}_axi_"
    -- (1) Forwarding: slave k's registered request is the accepted request decoded to slave k
    let hsAr (m : Nat) := mArHs m &&& toSlave (iv 32 s!"m{m}_axi_araddr") k
    let hsWr (m : Nat) := mWrHs m &&& toSlave (iv 32 s!"m{m}_axi_awaddr") k
    let anyAr := hsAr 0 ||| hsAr 1
    let anyWr := hsWr 0 ||| hsWr 1
    let pick {t : HType} (hs : Nat → HExpr .bit) (f : Nat → HExpr t) : HExpr t := .mux (hs 1) (f 1) (f 0)
    let arPend ← reg (ty := .bit) s!"spec_s{k}_ar_pend" false
    let arId   ← reg (ty := .bv 9) s!"spec_s{k}_ar_id" 0#9
    let arAd   ← reg (ty := .bv 32) s!"spec_s{k}_ar_addr" 0#32
    let arLn   ← reg (ty := .bv 8) s!"spec_s{k}_ar_len" 0#8
    let awPend ← reg (ty := .bit) s!"spec_s{k}_aw_pend" false
    let awId   ← reg (ty := .bv 9) s!"spec_s{k}_aw_id" 0#9
    let awAd   ← reg (ty := .bv 32) s!"spec_s{k}_aw_addr" 0#32
    let awLn   ← reg (ty := .bv 8) s!"spec_s{k}_aw_len" 0#8
    let wPend  ← reg (ty := .bit) s!"spec_s{k}_w_pend" false
    let wDat   ← reg (ty := .bv dataW) s!"spec_s{k}_w_data" (BitVec.ofNat dataW 0)
    let wStb   ← reg (ty := .bv strbW) s!"spec_s{k}_w_strb" (BitVec.ofNat strbW 0)
    let wLst   ← reg (ty := .bit) s!"spec_s{k}_w_last" false
    alwaysRule s!"spec_s{k}_fwd" do
      assign arPend (anyAr ||| (arPend.val &&& ~~~(ob (s ++ "arvalid") &&& ib (s ++ "arready"))))
      assign arId (.mux anyAr (pick hsAr fun m => HExpr.bvCat (lit 1 m) (iv 8 s!"m{m}_axi_arid")) arId.val)
      assign arAd (.mux anyAr (pick hsAr fun m => iv 32 s!"m{m}_axi_araddr") arAd.val)
      assign arLn (.mux anyAr (pick hsAr fun m => iv 8 s!"m{m}_axi_arlen") arLn.val)
      assign awPend (anyWr ||| (awPend.val &&& ~~~(ob (s ++ "awvalid") &&& ib (s ++ "awready"))))
      assign awId (.mux anyWr (pick hsWr fun m => HExpr.bvCat (lit 1 m) (iv 8 s!"m{m}_axi_awid")) awId.val)
      assign awAd (.mux anyWr (pick hsWr fun m => iv 32 s!"m{m}_axi_awaddr") awAd.val)
      assign awLn (.mux anyWr (pick hsWr fun m => iv 8 s!"m{m}_axi_awlen") awLn.val)
      assign wPend (anyWr ||| (wPend.val &&& ~~~(ob (s ++ "wvalid") &&& ib (s ++ "wready"))))
      assign wDat (.mux anyWr (pick hsWr fun m => iv dataW s!"m{m}_axi_wdata") wDat.val)
      assign wStb (.mux anyWr (pick hsWr fun m => iv strbW s!"m{m}_axi_wstrb") wStb.val)
      assign wLst (.mux anyWr (pick hsWr fun m => ib s!"m{m}_axi_wlast") wLst.val)
    assertProp s!"xbar_s{k}_one_grant" (~~~(hsAr 0 &&& hsAr 1) &&& ~~~(hsWr 0 &&& hsWr 1))
      s!"Slave {k} accepts at most one master's request per channel per cycle"
    assertProp s!"xbar_s{k}_ar_forwarded" (beq (ob (s ++ "arvalid")) arPend.val &&&
        imp arPend.val ((ov 9 (s ++ "arid") === arId.val) &&& (ov 32 (s ++ "araddr") === arAd.val) &&&
          (ov 8 (s ++ "arlen") === arLn.val)))
      s!"Slave {k} AR is exactly the accepted request decoded to it, ID (master, tag)"
    assertProp s!"xbar_s{k}_aw_forwarded" (beq (ob (s ++ "awvalid")) awPend.val &&&
        imp awPend.val ((ov 9 (s ++ "awid") === awId.val) &&& (ov 32 (s ++ "awaddr") === awAd.val) &&&
          (ov 8 (s ++ "awlen") === awLn.val)))
      s!"Slave {k} AW is exactly the accepted request decoded to it"
    assertProp s!"xbar_s{k}_w_forwarded" (beq (ob (s ++ "wvalid")) wPend.val &&&
        imp wPend.val ((ov dataW (s ++ "wdata") === wDat.val) &&& (ov strbW (s ++ "wstrb") === wStb.val) &&&
          beq (ob (s ++ "wlast")) wLst.val))
      s!"Slave {k} W carries exactly the accepted write data, strobes and WLAST"
    -- (2) Per-slave halves of the accounting for the symbolic ID
    let xAr ← wire s!"spec_s{k}_x_ar" (ob (s ++ "arvalid") &&& (ov 9 (s ++ "arid") === wid))
    let xAw ← wire s!"spec_s{k}_x_aw" (ob (s ++ "awvalid") &&& (ov 9 (s ++ "awid") === wid))
    let dnAr := xAr &&& ib (s ++ "arready")
    let dnAw := xAw &&& ib (s ++ "awready")
    let dnR := ib (s ++ "rvalid") &&& ob (s ++ "rready") &&& ib (s ++ "rlast") &&& (iv 9 (s ++ "rid") === wid)
    let dnB := ib (s ++ "bvalid") &&& ob (s ++ "bready") &&& (iv 9 (s ++ "bid") === wid)
    let rdDn ← reg (ty := .bv 4) s!"spec_s{k}_rd_dn" 0#4
    let wrDn ← reg (ty := .bv 4) s!"spec_s{k}_wr_dn" 0#4
    alwaysRule s!"spec_s{k}_count" do
      assign rdDn (counterNext rdDn.val dnAr dnR)
      assign wrDn (counterNext wrDn.val dnAw dnB)
    assumeProp s!"env_s{k}_r_outstanding" (imp (ib (s ++ "rvalid") &&& (iv 9 (s ++ "rid") === wid)) (bvRedOr rdDn.val))
      s!"Slave {k} only returns R beats for an ID it has outstanding"
    assumeProp s!"env_s{k}_b_outstanding" (imp (ib (s ++ "bvalid") &&& (iv 9 (s ++ "bid") === wid)) (bvRedOr wrDn.val))
      s!"Slave {k} only returns B for an ID it has outstanding"
    rdDns := rdDns ++ [rdDn]
    wrDns := wrDns ++ [wrDn]
    xArs := xArs ++ [xAr]
    xAws := xAws ++ [xAw]
  let upAr ← wire "spec_up_ar" (sel2 wm fun m => mArHs m &&& (iv 8 s!"m{m}_axi_arid" === wtag))
  let upAw ← wire "spec_up_aw" (sel2 wm fun m => mWrHs m &&& (iv 8 s!"m{m}_axi_awid" === wtag))
  let upR  ← wire "spec_up_r" (sel2 wm fun m =>
    ob s!"m{m}_axi_rvalid" &&& ib s!"m{m}_axi_rready" &&& ob s!"m{m}_axi_rlast" &&& (ov 8 s!"m{m}_axi_rid" === wtag))
  let upB  ← wire "spec_up_b" (sel2 wm fun m =>
    ob s!"m{m}_axi_bvalid" &&& ib s!"m{m}_axi_bready" &&& (ov 8 s!"m{m}_axi_bid" === wtag))
  let rdUp ← reg (ty := .bv 4) "spec_rd_up" 0#4
  let wrUp ← reg (ty := .bv 4) "spec_wr_up" 0#4
  alwaysRule "spec_xbar_count_up" do
    assign rdUp (counterNext rdUp.val upAr upR)
    assign wrUp (counterNext wrUp.val upAw upB)
  assumeProp "env_master_rd_bounded" (imp (sel2 wm fun m => ib s!"m{m}_axi_arvalid" &&& (iv 8 s!"m{m}_axi_arid" === wtag))
      (rdUp.val =/= lit 4 15)) "At most 15 outstanding reads per ID"
  assumeProp "env_master_wr_bounded" (imp (sel2 wm fun m => ib s!"m{m}_axi_awvalid" &&& (iv 8 s!"m{m}_axi_awid" === wtag))
      (wrUp.val =/= lit 4 15)) "At most 15 outstanding writes per ID"
  match rdDns, wrDns, xArs, xAws with
  | [r0, r1], [w0, w1], [xa0, xa1], [xw0, xw1] =>
    assertProp "xbar_rd_conserved" (w6 rdUp.val === w6 r0.val + w6 r1.val + b2v 6 xa0 + b2v 6 xa1)
      "Reads issued for the ID = reads owed by both slaves + those in the AR registers (none lost or duplicated)"
    assertProp "xbar_wr_conserved" (w6 wrUp.val === w6 w0.val + w6 w1.val + b2v 6 xw0 + b2v 6 xw1)
      "Writes issued for the ID = writes owed by both slaves + those in the AW registers"
    coverProp "cover_xbar_both_slaves_outstanding" (bvRedOr r0.val &&& bvRedOr r1.val)
      "The same ID has reads outstanding at both slaves"
  | _, _, _, _ => pure ()
  assertProp "xbar_r_only_when_outstanding" (imp (sel2 wm fun m =>
      ob s!"m{m}_axi_rvalid" &&& (ov 8 s!"m{m}_axi_rid" === wtag)) (bvRedOr rdUp.val))
    "A master never sees an R beat for an ID it has no read outstanding on"
  assertProp "xbar_b_only_when_outstanding" (imp (sel2 wm fun m =>
      ob s!"m{m}_axi_bvalid" &&& (ov 8 s!"m{m}_axi_bid" === wtag)) (bvRedOr wrUp.val))
    "A master never sees a B for an ID it has no write outstanding on"
  coverProp "cover_xbar_rd_roundtrip" upR "A read for the watched ID completes back at its master"
  coverProp "cover_xbar_wr_roundtrip" upB "A write for the watched ID completes back at its master"
  coverProp "cover_xbar_same_id_both_slaves_respond"
    (ib "s0_axi_rvalid" &&& ib "s1_axi_rvalid" &&& (iv 9 "s0_axi_rid" === wid) &&& (iv 9 "s1_axi_rid" === wid))
    "Both slaves answer the watched ID in the same cycle (response arbitration)"
  coverProp "cover_xbar_s0_ar_stall" (ib "s0_prev_ar_h" &&& ob "s0_axi_arvalid") "Slave 0 AR held under backpressure"
  coverProp "cover_xbar_s1_aw_stall" (ib "s1_prev_aw_h" &&& ob "s1_axi_awvalid") "Slave 1 AW held under backpressure"
  coverProp "cover_xbar_s0_w_stall" (ib "s0_prev_w_h" &&& ob "s0_axi_wvalid") "Slave 0 W held under backpressure"

def crossbarHarness (dut : HModule := LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2 "AXI4Crossbar2x2" 32) :
    HModule :=
  attachMonitor dut (crossbarMonitor 32) "_Func"

/-- Mutant: the crossbar before response arbitration. Slave 1's RREADY ignores a simultaneous
    slave-0 response to the same master, so slave 1's beat handshakes and is dropped. -/
def crossbarNoRespArbMutant : HModule :=
  let dut := LambdaHDL.Protocols.AXI4Crossbar.axi4Crossbar2x2 "AXI4Crossbar2x2" 32
  crossbarHarness { dut with outputs := dut.outputs.map fun o =>
    if o.name == "s1_axi_rready" then
      { o with ty := .bit, expr := .mux (bvBit (iv 9 "s1_axi_rid") 8) (ib "m1_axi_rready") (ib "m0_axi_rready") }
    else o }

/-! ## AXISWidthUp32to64: output beat = concatenation of input beats -/

def widthUpMonitor : HModule := buildModule "AXISWidthUpSpec" do
  let sData := iv 32 "s_axis_tdata"
  let sKeep := iv 4 "s_axis_tkeep"
  let sLast := ib "s_axis_tlast"
  let inHs  ← wire "spec_in_hs"  (ib "s_axis_tvalid" &&& ob "s_axis_tready")
  let outHs ← wire "spec_out_hs" (ob "m_axis_tvalid" &&& ib "m_axis_tready")
  let loPend ← reg (ty := .bit) "spec_lo_pend" false
  let loData ← reg (ty := .bv 32) "spec_lo_data" 0#32
  let loKeep ← reg (ty := .bv 4) "spec_lo_keep" 0#4
  let outV ← reg (ty := .bit) "spec_out_v" false
  let outD ← reg (ty := .bv 64) "spec_out_d" 0#64
  let outK ← reg (ty := .bv 8) "spec_out_k" 0#8
  let outL ← reg (ty := .bit) "spec_out_l" false
  let outPair ← reg (ty := .bit) "spec_out_pair" false
  let produce ← wire "spec_produce" (inHs &&& (loPend.val ||| sLast))
  let capture := inHs &&& ~~~loPend.val &&& ~~~sLast
  let prodD : HExpr (.bv 64) := .mux loPend.val (HExpr.bvCat sData loData.val) (HExpr.bvZext sData 64)
  let prodK : HExpr (.bv 8) := .mux loPend.val (HExpr.bvCat sKeep loKeep.val) (HExpr.bvZext sKeep 8)
  alwaysRule "spec_widthup_step" do
    assign loPend (capture ||| (loPend.val &&& ~~~produce))
    assign loData (.mux capture sData loData.val)
    assign loKeep (.mux capture sKeep loKeep.val)
    assign outV (produce ||| (outV.val &&& ~~~outHs))
    assign outD (.mux produce prodD outD.val)
    assign outK (.mux produce prodK outK.val)
    assign outL (.mux produce sLast outL.val)
    assign outPair (.mux produce loPend.val outPair.val)
  assertProp "widthup_no_dropped_beat" (~~~(produce &&& outV.val &&& ~~~outHs))
    "A completed 64-bit beat was accepted while the previous one was still undelivered"
  assertProp "widthup_valid_matches" (beq (ob "m_axis_tvalid") outV.val)
    "TVALID differs from the reference (beat appeared or vanished)"
  assertProp "widthup_beat_is_concat" (imp outV.val ((ov 64 "m_axis_tdata" === outD.val) &&&
      (ov 8 "m_axis_tkeep" === outK.val) &&& beq (ob "m_axis_tlast") outL.val))
    "Output beat is not {second input beat, first input beat} (or zext of an odd last beat)"
  assertProp "inv_widthup_lo" (beq (ib "has_lo_r") loPend.val &&&
      imp loPend.val ((iv 32 "lo_data_r" === loData.val) &&& (iv 4 "lo_keep_r" === loKeep.val)))
    "The held low half tracks the reference"
  coverProp "cover_widthup_pair_delivered" (outHs &&& outPair.val &&& ~~~(HExpr.bvSlice outD.val 0 32 === HExpr.bvSlice outD.val 32 32))
    "A packed pair of distinct beats is delivered"
  coverProp "cover_widthup_odd_flush" (outHs &&& ~~~outPair.val) "An odd-length packet's last beat is flushed alone"
  coverProp "cover_widthup_back_to_back" (produce &&& outHs) "A new beat completes in the cycle the previous one drains"
  coverProp "cover_widthup_stall" (ib "prev_hold" &&& ob "m_axis_tvalid") "Output held under backpressure"

def widthUpHarness (dut : HModule := LambdaHDL.Protocols.AXIS.axisWidthUp32to64) : HModule :=
  attachMonitor dut widthUpMonitor "_Func"

/-- Mutant: the packer puts the first beat in the high half. -/
def widthUpSwapMutant : HModule :=
  let dut := LambdaHDL.Protocols.AXIS.axisWidthUp32to64
  widthUpHarness { dut with rules := dut.rules.map fun r =>
    if r.name == "rule_emit_pair" then
      { r with updates := r.updates.map fun u => match u with
        | .setReg "out_d_r" _ _ => .setReg "out_d_r" (.bv 64) (HExpr.bvCat (iv 32 "lo_data_r") (iv 32 "s_axis_tdata"))
        | u => u }
    else r }

/-! ## SplitToAXI4Bridge: request / channel correspondence -/

def bridgeMonitor : HModule := buildModule "SplitToAXI4BridgeSpec" do
  let reqAcc := ib "req_valid" &&& ob "req_ready"
  let burst := ib "req_burst"
  let mask := iv 4 "req_wmask"
  -- Independent formulations: byte address = word address * 4; strobe byte j = mask bit j/4
  let addrSpec : HExpr (.bv 32) := HExpr.bvZext (iv 16 "req_addr") 32 * lit 32 4
  let strbSpec : HExpr (.bv 16) := (List.range 4).foldl (fun acc i =>
    acc ||| .mux (bvBit mask i) (lit 16 (0xF <<< (4 * i))) (lit 16 0)) (lit 16 0)
  let dataSpec : HExpr (.bv 128) :=
    HExpr.bvCat (HExpr.bvCat (iv 32 "req_wdata3") (iv 32 "req_wdata2")) (HExpr.bvCat (iv 32 "req_wdata1") (iv 32 "req_wdata0"))
  let lenSpec : HExpr (.bv 8) := .mux burst (lit 8 3) (lit 8 0)
  let arPend ← reg (ty := .bit) "spec_ar_pend" false
  let arAddr ← reg (ty := .bv 32) "spec_ar_addr" 0#32
  let arId   ← reg (ty := .bv 8) "spec_ar_id" 0#8
  let arLen  ← reg (ty := .bv 8) "spec_ar_len" 0#8
  let awPend ← reg (ty := .bit) "spec_aw_pend" false
  let awAddr ← reg (ty := .bv 32) "spec_aw_addr" 0#32
  let awId   ← reg (ty := .bv 8) "spec_aw_id" 0#8
  let awLen  ← reg (ty := .bv 8) "spec_aw_len" 0#8
  let wPend  ← reg (ty := .bit) "spec_w_pend" false
  let wData  ← reg (ty := .bv 128) "spec_w_data" 0#128
  let wStrb  ← reg (ty := .bv 16) "spec_w_strb" 0#16
  let wLast  ← reg (ty := .bit) "spec_w_last" false
  let wRem   ← reg (ty := .bv 2) "spec_w_rem" 0#2
  let wBurst ← reg (ty := .bit) "spec_w_burst" false
  let rdAcc ← wire "spec_rd_acc" (reqAcc &&& ~~~ib "req_we")
  let wrHead ← wire "spec_wr_head" (reqAcc &&& ib "req_we" &&& (wRem.val === lit 2 0))
  let wrBeat ← wire "spec_wr_beat" (reqAcc &&& ib "req_we" &&& (wRem.val =/= lit 2 0))
  let wrAcc := wrHead ||| wrBeat
  let arHs := ob "m_axi_arvalid" &&& ib "m_axi_arready"
  let awHs := ob "m_axi_awvalid" &&& ib "m_axi_awready"
  let wHs ← wire "spec_w_hs" (ob "m_axi_wvalid" &&& ib "m_axi_wready")
  alwaysRule "spec_bridge_step" do
    assign arPend (rdAcc ||| (arPend.val &&& ~~~arHs))
    assign arAddr (.mux rdAcc addrSpec arAddr.val)
    assign arId   (.mux rdAcc (iv 8 "req_tag") arId.val)
    assign arLen  (.mux rdAcc lenSpec arLen.val)
    assign awPend (wrHead ||| (awPend.val &&& ~~~awHs))
    assign awAddr (.mux wrHead addrSpec awAddr.val)
    assign awId   (.mux wrHead (iv 8 "req_tag") awId.val)
    assign awLen  (.mux wrHead lenSpec awLen.val)
    assign wPend  (wrAcc ||| (wPend.val &&& ~~~wHs))
    assign wData  (.mux wrAcc dataSpec wData.val)
    assign wStrb  (.mux wrAcc strbSpec wStrb.val)
    assign wLast  (.mux wrHead (~~~burst) (.mux wrBeat (wRem.val === lit 2 1) wLast.val))
    assign wRem   (.mux wrHead (.mux burst (lit 2 3) (lit 2 0)) (.mux wrBeat (wRem.val - lit 2 1) wRem.val))
    assign wBurst (.mux wrHead burst wBurst.val)
  assertProp "bridge_ar_matches_request" (beq (ob "m_axi_arvalid") arPend.val &&&
      imp arPend.val ((ov 32 "m_axi_araddr" === arAddr.val) &&& (ov 8 "m_axi_arid" === arId.val) &&&
        (ov 8 "m_axi_arlen" === arLen.val)))
    "AR channel differs from the accepted read request (address = 4 * req_addr, ID = tag)"
  assertProp "bridge_aw_matches_request" (beq (ob "m_axi_awvalid") awPend.val &&&
      imp awPend.val ((ov 32 "m_axi_awaddr" === awAddr.val) &&& (ov 8 "m_axi_awid" === awId.val) &&&
        (ov 8 "m_axi_awlen" === awLen.val)))
    "AW channel differs from the accepted write request"
  assertProp "bridge_w_matches_request" (beq (ob "m_axi_wvalid") wPend.val &&&
      imp wPend.val ((ov 128 "m_axi_wdata" === wData.val) &&& (ov 16 "m_axi_wstrb" === wStrb.val) &&&
        beq (ob "m_axi_wlast") wLast.val))
    "W beat differs from the accepted request beat (data, byte strobes or WLAST on beat 4 of a burst)"
  assertProp "inv_bridge_w_rem" (iv 2 "w_beat_rem_r" === wRem.val)
    "Remaining burst beats track the reference"
  coverProp "cover_bridge_burst_write_done" (wHs &&& ob "m_axi_wlast" &&& wBurst.val)
    "The last W beat of a 4-beat burst is delivered"
  coverProp "cover_bridge_burst_read_issued" (arHs &&& (ov 8 "m_axi_arlen" === lit 8 3))
    "A 4-beat read burst is issued"
  coverProp "cover_bridge_aw_before_w" (wPend.val &&& ~~~awPend.val &&& ~~~wBurst.val)
    "AW handshakes before its W beat"
  coverProp "cover_bridge_ar_stall" (ib "prev_ar_hold" &&& ob "m_axi_arvalid") "AR held under backpressure"
  coverProp "cover_bridge_aw_stall" (ib "prev_aw_hold" &&& ob "m_axi_awvalid") "AW held under backpressure"
  coverProp "cover_bridge_w_stall" (ib "prev_w_hold" &&& ob "m_axi_wvalid") "W held under backpressure"

def bridgeHarness (dut : HModule := LambdaHDL.Protocols.AXI4.splitToAXI4Bridge) : HModule :=
  attachMonitor dut bridgeMonitor "_Func"

/-- Mutant: WLAST is raised one beat early in a write burst. -/
def bridgeEarlyWLastMutant : HModule :=
  let dut := LambdaHDL.Protocols.AXI4.splitToAXI4Bridge
  bridgeHarness { dut with rules := dut.rules.map fun r =>
    if r.name == "rule_wr_burst_beat" then
      { r with updates := r.updates.map fun u => match u with
        | .setReg "w_last_r" _ _ => .setReg "w_last_r" .bit (iv 2 "w_beat_rem_r" === lit 2 2)
        | u => u }
    else r }

/-- Mutant: the CSR block drops writes to its second RW register. -/
def csrLostWriteMutant : HModule :=
  let dut := LambdaHDL.Protocols.AXI4Lite.gpuAXI4LiteCSR
  csrHarness { dut with rules := dut.rules.filter (·.name != "rule_csr_wr_grid_dim") }

end LambdaHDL.Examples.AXIFunctional
