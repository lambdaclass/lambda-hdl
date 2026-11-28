import LambdaHDL.Core.Refinement
import LambdaHDL.Protocols.Cache
import LambdaHDL.Backend.SMT2

namespace LambdaHDL.Examples.CacheRefinement

open LambdaHDL HExpr Builder

inductive Request where
  | load (address : BitVec 16)
  | store (address : BitVec 16) (data : BitVec 32)
  deriving BEq, Repr

abbrev Memory := BitVec 16 → BitVec 32

/-- Architectural memory ignores cache hits, misses and waiting cycles. -/
def memoryStep : Refinement.Step Memory Request (BitVec 32)
  | memory, .load addr => (memory, [memory addr])
  | memory, .store addr data => (Refinement.write memory addr data, [data])

private def requestInputs : Request → HEnv
  | .load addr => HEnv.empty |>.setBit "cpu_req_valid" true |>.setBV "cpu_req_addr" addr
  | .store addr data => HEnv.empty |>.setBit "cpu_req_valid" true |>.setBit "cpu_req_we" true
      |>.setBV "cpu_req_addr" addr |>.setBV "cpu_req_wdata" data

private def backingRequest (out : HEnv) : Option Request := do
  guard (out.lookup .bit "mem_req_valid")
  let addr := out.lookup (.bv 16) "mem_req_addr"
  return if out.lookup .bit "mem_req_we" then
    .store addr (out.lookup (.bv 32) "mem_req_wdata")
  else .load addr

/-- The backing model commits only requests actually acknowledged at the cache port. -/
private def memoryCycle (memory : Memory) (input : HEnv) (ack : Bool)
    (request : Option Request) : Memory × HEnv :=
  match request with
  | some request =>
    if ack then
      match request with
      | .load addr => (memory, input |>.setBit "mem_resp_valid" true |>.setBV "mem_resp_data" (memory addr))
      | .store addr data => (Refinement.write memory addr data, input.setBit "mem_resp_valid" true)
    else (memory, input)
  | none => (memory, input)

/-- Replay a store, a hit, a conflicting refill, and a reload with delayed acknowledgements.
    Compare transaction responses with the architectural memory and return RTL replay vectors. -/
def evictionRegression (design : HDesign) : Except String (List (HEnv × HEnv)) := do
  let a := 0x0103#16
  let b := 0x0203#16
  let stored := 0xDEAD0103#32
  let initial : Memory := fun addr => if addr == b then 0xCAFE0203#32 else 0#32
  let idle := (none, false)
  let wait := (none, true)
  let tick (request : Request) := (some request, false)
  let schedule : List (Option Request × Bool) := [
    tick (.store a stored), idle, idle, idle, wait, idle,
    tick (.load a), idle, idle,
    tick (.load b), idle, idle, wait, idle,
    tick (.load a), idle, idle, wait, idle,
    tick (.load a), idle, idle]
  let mut state := initDesignState design
  let mut backing := initial
  let mut vectors : Array (HEnv × HEnv) := #[]
  let mut committed : Array Request := #[]
  let mut responses : Array (BitVec 32) := #[]
  for ((cpu, ack), cycle) in schedule.zipIdx do
    let input := cpu.map requestInputs |>.getD HEnv.empty
    let (_, beforeAck) := stepDesign design state input
    let memReq := backingRequest beforeAck
    let (nextBacking, input) := memoryCycle backing input ack memReq
    let (next, out) := stepDesign design state input
    if backingRequest out != memReq then
      throw s!"cache changed the backing request on acknowledgement at cycle {cycle}"
    if cpu.isSome && !out.lookup .bit "cpu_req_ready" then
      throw s!"cache did not accept the CPU request at cycle {cycle}"
    if ack then
      for request in memReq do
        committed := committed.push request
    if out.lookup .bit "cpu_resp_valid" then
      responses := responses.push (out.lookup (.bv 32) "cpu_resp_data")
    vectors := vectors.push (input, out)
    state := next
    backing := nextBacking
  let expected := (Refinement.run memoryStep initial (schedule.filterMap (·.1))).2
  if responses.toList != expected then
    throw s!"cache responses differ from architectural memory: {repr responses} versus {repr expected}"
  if committed.toList != [.store a stored, .load b, .load a] then
    throw s!"cache committed unexpected backing requests: {repr committed}"
  return vectors.toList

/-- A symbolic watch address represents any word in backing memory. The external memory
    starts with an arbitrary word there, returns its current value for an acknowledged
    load, and changes it only on an acknowledged store. -/
def proofHarness (dut : HModule) : HModule × List Backend.SMT2.MemoryProbe := Id.run do
  let monitor := Builder.buildModule "CacheMemoryContract" do
    let watched ← inputBV "spec_addr" 16
    let initial ← inputBV "spec_initial_word" 32
    let seen ← reg (ty := .bit) "spec_seen" false
    let previousAddr ← reg (ty := .bv 16) "spec_prev_addr" 0#16
    let previousInitial ← reg (ty := .bv 32) "spec_prev_initial" 0#32
    let hasWritten ← reg (ty := .bit) "spec_has_written" false
    let written ← reg (ty := .bv 32) "spec_written" 0#32
    let expected ← wire "spec_expected_word" (.mux hasWritten.val written.val initial)
    let pending ← reg (ty := .bit) "spec_pending" false
    let pendingAddr ← reg (ty := .bv 16) "spec_pending_addr" 0#16
    let pendingWe ← reg (ty := .bit) "spec_pending_we" false
    let pendingData ← reg (ty := .bv 32) "spec_pending_data" 0#32
    let committed ← reg (ty := .bit) "spec_committed" false
    let ready := HExpr.ref .bit "observe_cpu_req_ready"
    let response := HExpr.ref .bit "observe_cpu_resp_valid"
    let responseData := HExpr.ref (.bv 32) "observe_cpu_resp_data"
    let memReq := HExpr.ref .bit "observe_mem_req_valid"
    let memAddr := HExpr.ref (.bv 16) "observe_mem_req_addr"
    let memWe := HExpr.ref .bit "observe_mem_req_we"
    let memData := HExpr.ref (.bv 32) "observe_mem_req_wdata"
    let ack := HExpr.ref .bit "mem_resp_valid"
    let data := HExpr.ref (.bv 32) "mem_resp_data"
    let accept := ready &&& HExpr.ref .bit "cpu_req_valid"
    let memCommit := memReq &&& ack &&& memWe
    let watchedCommit := memCommit &&& (memAddr === watched)
    let watchedLoad := memReq &&& ack &&& ~~~memWe &&& (memAddr === watched)
    let watchedValid := HExpr.vecIdx (by omega) (.ref (.vec 16 .bit) "valid_bits_r") (HExpr.bvSlice watched 0 4)
    let matchingLine := watchedValid &&& (HExpr.ref (.bv 12) "spec_cached_tag" === HExpr.bvSlice watched 4 12)
    let cachedWord := HExpr.ref (.bv 32) "spec_cached_word"
    let memAddressMatches := memAddr === pendingAddr.val
    assumeProp "watch_fixed"
      (~~~seen.val ||| ((watched === previousAddr.val) &&& (initial === previousInitial.val)))
      "The symbolic address and initial word are constant across the trace"
    assumeProp "memory_read_correct" (~~~watchedLoad ||| (data === expected))
      "Backing memory returns its current word when a read commits"
    alwaysRule "spec_sample" do
      assign seen (.litBit true)
      assign previousAddr watched
      assign previousInitial initial
    whenRule "spec_accept" accept do
      assign pending (.litBit true)
      assign pendingAddr (.ref (.bv 16) "cpu_req_addr")
      assign pendingWe (.ref .bit "cpu_req_we")
      assign pendingData (.ref (.bv 32) "cpu_req_wdata")
    whenRule "spec_response" response do
      assign pending (.litBit false)
      assign committed (.litBit false)
    whenRule "spec_store_commit" memCommit do
      assign committed (.litBit true)
    whenRule "spec_watch_store" watchedCommit do
      assign hasWritten (.litBit true)
      assign written memData
    assertProp "pending_matches_controller" (~~~(.bXor pending.val (~~~ready)))
      "The controller has exactly one outstanding CPU request when busy"
    assertProp "latched_request_matches" (~~~pending.val |||
      (memAddressMatches &&& ~~~(.bXor memWe pendingWe.val) &&& (memData === pendingData.val)))
      "The cache preserves the accepted request through waiting cycles"
    assertProp "memory_request_matches" (~~~memReq ||| (pending.val &&& ~~~committed.val))
      "A backing-memory request belongs to the outstanding transaction and cannot repeat a write"
    assertProp "store_commit_precedes_response"
      (~~~(.bXor committed.val (response &&& pendingWe.val)))
      "A store responds exactly after its backing write commits"
    assertProp "resident_matches_backing" (~~~matchingLine ||| (cachedWord === expected))
      "A resident word agrees with backing memory"
    assertProp "lookup_reads_resident_line"
      (~~~(HExpr.ref .bit "in_lookup" &&& (memAddr === watched)) |||
        ((HExpr.ref (.bv 12) "tag_ram_rdata" === HExpr.ref (.bv 12) "spec_cached_tag") &&&
         (HExpr.ref (.bv 32) "data_ram_rdata" === cachedWord)))
      "The synchronous lookup reads the accepted address"
    assertProp "response_matches_memory"
      (~~~(response &&& (memAddr === watched)) ||| (responseData === expected))
      "Every completed access returns the current architectural word"
  let observed := dut.outputs.map fun out =>
    ({ name := "observe_" ++ out.name, ty := out.ty, expr := out.expr, domain := out.domain } : WireDecl)
  let watched := HExpr.bvSlice (.ref (.bv 16) "spec_addr") 0 4
  return ({ dut with
      inputs := dut.inputs ++ monitor.inputs
      regs := dut.regs ++ monitor.regs
      wires := (dut.wires.append observed).append monitor.wires
      rules := dut.rules ++ monitor.rules
      asserts := dut.asserts ++ monitor.asserts
      assumes := dut.assumes ++ monitor.assumes },
    [{ name := "spec_cached_tag", memory := "tag_ram", addressWidth := 4, address := watched },
     { name := "spec_cached_word", memory := "data_ram", addressWidth := 4, address := watched }])

end LambdaHDL.Examples.CacheRefinement
