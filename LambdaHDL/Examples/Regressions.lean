import LambdaHDL.Core.Type
import LambdaHDL.Core.Expr
import LambdaHDL.Core.Module
import LambdaHDL.Core.Check
import LambdaHDL.Backend.FIRRTL
import LambdaHDL.Backend.Verilog
import LambdaHDL.Backend.CppSim
import LambdaHDL.Backend.SMT2

/-!
# Backend Bug Regression Suite (`LambdaHDL.Examples.Regressions`)

Small designs, each pinned to one previously-observed backend/checker bug. `runRegressions`
(called by `lambda-hdl-gen`) writes, under `gen/regress/`:

* `<D>.sv`, `<D>.fir`, `Sim_<D>.hpp` and self-checking testbenches `tb_<D>.sv` / `tb_<D>.cpp`
  whose expected values come from Lean `runDesign` (the reference semantics);
* SMT-LIB2 differential / safety obligations with their expected `z3` verdict;
* list files consumed by `make regress` (`sv.list`, `fir.list`, `cpp.list`, `unsat.list`, `sat.list`).

Static-checker rejections, SMT2 emitter refusals and the undefined-symbol self-check are asserted
directly in Lean: generation throws (nonzero exit) if any of them regresses, and on success
writes `gen/regress/rejects.ok` which `make regress` requires.
-/

namespace LambdaHDL.Regress

open LambdaHDL

private abbrev bvRef (w : Nat) (n : String) : HExpr (.bv w) := HExpr.bvRef w n
private abbrev bitRef (n : String) : HExpr .bit := HExpr.bitRef n

/-- Write an SMT-LIB2 obligation, failing generation LOUDLY (nonzero exit) if the emitter refused
    the module (`; ERROR` fail-closed script) or the script references an undefined symbol. -/
def writeSMT2 (path : System.FilePath) (script : String) : IO Unit := do
  if script.startsWith "; ERROR" then
    throw <| IO.userError s!"[lambda-hdl-gen] SMT2 emitter refused {path}: {(script.splitOn "\n").headD ""}"
  if let some sym := LambdaHDL.Backend.SMT2.checkScriptSymbols script then
    throw <| IO.userError s!"[lambda-hdl-gen] SMT2 self-check FAILED for {path}: undefined symbol '{sym}'"
  IO.FS.writeFile path script

private def lit (w n : Nat) : HExpr (.bv w) := .litBV (BitVec.ofNat w n)
private def inBV (n : String) (w : Nat) : PortDecl := { name := n, ty := .bv w }
private def inBit (n : String) : PortDecl := { name := n, ty := .bit }

/-! ## Simulation regressions (Lean vs Verilator direct SV / firtool SV / CppSim / z3) -/

/-- Fix 1: non-power-of-2 dynamic index (`vecIdx` and `setVecElem`) with a carrying index
    `a + b`: SystemVerilog must truncate to `idxW` bits BEFORE `% n`. -/
def regNonPow2Idx : HModule :=
  let ix : HExpr (.bv 2) := .bvAdd (bvRef 2 "a") (bvRef 2 "b")
  let v : HExpr (.vec 3 (.bv 8)) := .ref (.vec 3 (.bv 8)) "v"
  { name := "RegNonPow2Idx", inputs := [inBV "a" 2, inBV "b" 2]
    regs := [{ name := "v", ty := .vec 3 (.bv 8), init := fun i => BitVec.ofNat 8 (10 * (i.val + 1)) }]
    rules := [{ name := "wr", guard := .litBit true,
                updates := [.setVecElem "v" 3 2 (by decide) (.bv 8) ix
                  (.bvAdd (.bvZext (.bvCat (bvRef 2 "a") (bvRef 2 "b")) 8) (lit 8 0x40))] }]
    outputs := [{ name := "o", ty := .bv 8, expr := .vecIdx (by decide) v ix },
                { name := "o0", ty := .bv 8, expr := .vecGet v ⟨0, by decide⟩ },
                { name := "o1", ty := .bv 8, expr := .vecGet v ⟨1, by decide⟩ },
                { name := "o2", ty := .bv 8, expr := .vecGet v ⟨2, by decide⟩ }] }

/-- Fix 7: 1-bit `bvSlice` / `bvSext` (and 1-bit narrowing) must not part-select a scalar temp. -/
def regSlice1 : HModule :=
  { name := "RegSlice1", inputs := [inBV "x" 1, inBV "y" 4]
    outputs := [{ name := "o", ty := .bv 1, expr := .bvSlice (.bvXor (bvRef 1 "x") (lit 1 1)) 0 1 },
                { name := "o2", ty := .bv 4, expr := .bvSext (.bvAnd (bvRef 1 "x") (lit 1 1)) 4 },
                { name := "o3", ty := .bv 1, expr := .bvSlice (.bvAdd (bvRef 4 "y") (lit 4 1)) 3 1 },
                { name := "o4", ty := .bv 3, expr := .bvSlice (.bvOr (bvRef 1 "x") (lit 1 0)) 0 3 }] }

/-- Fix 2: `combLUT -> wire -> combLUT -> wire -> combLUT` chain (Lean saw a stale 0 address,
    CppSim read the previous-eval value, SMT2 referenced an undefined symbol). -/
def regCombLUTChain : HModule :=
  { name := "RegCombLUTChain", inputs := [inBV "a" 2]
    wires := [{ name := "w", ty := .bv 2, expr := bvRef 2 "m1_rdata" },
              { name := "w2", ty := .bv 2, expr := .bvSlice (bvRef 8 "m2_rdata") 0 2 }]
    mems := [
      { name := "m3", kind := .combLUT, addrWidth := 2, dataWidth := 8, rAddr := bvRef 2 "w2",
        wEn := .litBit false, wAddr := lit 2 0, wData := lit 8 0, initData := #[0xA0, 0xA1, 0xA2, 0xA3] },
      { name := "m2", kind := .combLUT, addrWidth := 2, dataWidth := 8, rAddr := bvRef 2 "w",
        wEn := .litBit false, wAddr := lit 2 0, wData := lit 8 0, initData := #[100, 101, 102, 103] },
      { name := "m1", kind := .combLUT, addrWidth := 2, dataWidth := 2, rAddr := bvRef 2 "a",
        wEn := .litBit false, wAddr := lit 2 0, wData := lit 2 0, initData := #[1, 2, 3, 0] } ]
    asserts := [{ name := "m2_nonzero", cond := .bNot (.bvEq (bvRef 8 "m2_rdata") (lit 8 0)), msg := "m2 never reads 0" }]
    outputs := [{ name := "o", ty := .bv 8, expr := bvRef 8 "m2_rdata" },
                { name := "o3", ty := .bv 8, expr := bvRef 8 "m3_rdata" }] }

/-- Chain child: `o = i op acc` combinationally, `acc <= acc + i` (state per instance). -/
private def chainChild (name : String) (f : HExpr (.bv 8) → HExpr (.bv 8) → HExpr (.bv 8)) : HModule :=
  { name, inputs := [inBV "i" 8]
    regs := [{ name := "acc", ty := .bv 8, init := BitVec.ofNat 8 1 }]
    rules := [{ name := "accum", guard := .litBit true,
                updates := [.setReg "acc" (.bv 8) (.bvAdd (bvRef 8 "acc") (bvRef 8 "i"))] }]
    outputs := [{ name := "o", ty := .bv 8, expr := f (bvRef 8 "i") (bvRef 8 "acc") }] }

def regChainA : HModule := chainChild "RegChainA" fun i acc => .bvAdd i acc
def regChainB : HModule := chainChild "RegChainB" fun i acc => .bvAdd (.bvMul i (lit 8 3)) acc
def regChainC : HModule := chainChild "RegChainC" fun i acc => .bvXor i acc

/-- Coordinator item (a) / fix 2: 2-level combinational submodule chain `A -> w1 -> B -> w2 -> C`
    with NO register boundary; instances are declared in REVERSE order on purpose. -/
def regSubChainTop : HModule :=
  let sub (inst modName : String) (inExpr : HExpr (.bv 8)) : SubModInst :=
    { instName := inst, moduleName := modName, inWires := [{ portName := "i", ty := .bv 8, expr := inExpr }],
      outPorts := [{ name := "o", ty := .bv 8 }] }
  { name := "RegSubChain", inputs := [inBV "x" 8]
    wires := [{ name := "w1", ty := .bv 8, expr := .bvAdd (bvRef 8 "u_a_o") (lit 8 1) },
              { name := "w2", ty := .bv 8, expr := .bvXor (bvRef 8 "u_b_o") (bvRef 8 "x") }]
    submods := [sub "u_c" "RegChainC" (bvRef 8 "w2"),
                sub "u_b" "RegChainB" (bvRef 8 "w1"),
                sub "u_a" "RegChainA" (bvRef 8 "x")]
    outputs := [{ name := "y", ty := .bv 8, expr := bvRef 8 "u_c_o" },
                { name := "y1", ty := .bv 8, expr := bvRef 8 "w1" }] }

def regSubChainDesign : HDesign :=
  { top := "RegSubChain", modules := [regChainA, regChainB, regChainC, regSubChainTop] }

/-- Child whose `out1` depends only on `in1` and `out2` only on `in2` (both combinational). -/
def regReentrantChild : HModule :=
  { name := "RegReentrantChild", inputs := [inBV "in1" 8, inBV "in2" 8]
    outputs := [{ name := "out1", ty := .bv 8, expr := .bvAdd (bvRef 8 "in1") (lit 8 1) },
                { name := "out2", ty := .bv 8, expr := .bvMul (bvRef 8 "in2") (lit 8 2) }] }

/-- Fix 2: port-level submodule re-entry `u.out1 -> u.in2` is NOT a combinational cycle and
    must be accepted by `Check` and simulated identically everywhere. -/
def regReentrantTop : HModule :=
  { name := "RegReentrant", inputs := [inBV "x" 8]
    submods := [{ instName := "u", moduleName := "RegReentrantChild",
                  inWires := [{ portName := "in1", ty := .bv 8, expr := bvRef 8 "x" },
                              { portName := "in2", ty := .bv 8, expr := bvRef 8 "u_out1" }],
                  outPorts := [{ name := "out1", ty := .bv 8 }, { name := "out2", ty := .bv 8 }] }]
    outputs := [{ name := "y", ty := .bv 8, expr := bvRef 8 "u_out2" }] }

def regReentrantDesign : HDesign :=
  { top := "RegReentrant", modules := [regReentrantChild, regReentrantTop] }

/-- Fix 3: active-low reset + assertion. The testbench drives `a = 0` while `rst_n = 0`, so a
    FIRRTL assert enabled by `not(rst_n)` (the old bug) fires during reset. -/
def regActiveLowAssert : HModule :=
  { name := "RegActiveLowAssert", domain := { rstName := "rst_n", resetActiveHigh := false }
    inputs := [inBit "a"]
    regs := [{ name := "r", ty := .bit, init := false }]
    rules := [{ name := "u", guard := .litBit true, updates := [.setReg "r" .bit (bitRef "a")] }]
    asserts := [{ name := "a_high", cond := bitRef "a", msg := "a must be high out of reset" }]
    outputs := [{ name := "o", ty := .bit, expr := bitRef "r" }] }

/-- Fix 8: non-power-of-2 vector (n = 5) indexed by a NARROW (2-bit < clog2 5) index in FIRRTL. -/
def regFirNarrowIdx : HModule :=
  let v : HExpr (.vec 5 (.bv 8)) := .ref (.vec 5 (.bv 8)) "v"
  { name := "RegFirNarrowIdx", inputs := [inBV "a" 2]
    regs := [{ name := "v", ty := .vec 5 (.bv 8), init := fun i => BitVec.ofNat 8 (i.val + 7) }]
    rules := [{ name := "wr", guard := .litBit true,
                updates := [.setVecElem "v" 5 2 (by decide) (.bv 8) (bvRef 2 "a")
                  (.bvAdd (.vecIdx (by decide) v (bvRef 2 "a")) (lit 8 16))] }]
    outputs := [{ name := "o", ty := .bv 8, expr := .vecIdx (by decide) v (bvRef 2 "a") },
                { name := "o4", ty := .bv 8, expr := .vecGet v ⟨4, by decide⟩ }] }

/-- A simulation regression: design + per-cycle scalar input values. -/
structure SimReg where
  design   : HDesign
  inputs   : List (List Nat)          -- per cycle, one value per top input (declaration order)
  fir      : Bool := true             -- also run the CIRCT firtool SystemVerilog flow
  smtFlat  : Bool := false            -- emit flat `emitTraceEquivCheck` (+ BMC/CHC if asserts)
  smtHier  : Bool := false            -- emit hierarchical `emitDesignTraceEquivCheck`
  smtSafety : Bool := false           -- asserts are invariants: BMC/k-ind unsat, CHC sat
  alsoHeaders : List HDesign := []    -- child designs whose own Sim_<child>.hpp is included too

private def single (m : HModule) : HDesign := { top := m.name, modules := [m] }

def simRegs : List SimReg := [
  { design := single regNonPow2Idx, smtFlat := true,
    inputs := [[3, 3], [2, 3], [1, 1], [3, 2], [0, 3], [3, 3], [2, 2], [1, 2], [0, 0]] },
  { design := single regSlice1, smtFlat := true,
    inputs := [[0, 0], [1, 7], [0, 15], [1, 8], [1, 0]] },
  { design := single regCombLUTChain, smtFlat := true, smtSafety := true,
    inputs := [[0], [1], [2], [3], [1], [0]] },
  { design := regSubChainDesign, smtHier := true,
    alsoHeaders := [single regChainA, single regChainC],
    inputs := [[5], [17], [200], [3], [0], [255], [42]] },
  { design := regReentrantDesign,
    alsoHeaders := [single regReentrantChild],
    inputs := [[0], [9], [127], [255]] },
  { design := single regActiveLowAssert, smtFlat := true,
    inputs := [[1], [1], [1], [1]] },
  { design := single regFirNarrowIdx, smtFlat := true,
    inputs := [[0], [1], [2], [3], [3], [0], [2]] }
]

private def mkEnv (m : HModule) (vals : List Nat) : HEnv :=
  (m.inputs.zip vals).foldl (fun e (p, v) =>
    match p.ty with
    | .bit => e.setBit p.name (v != 0)
    | .bv w => e.setBV (w := w) p.name (BitVec.ofNat w v)
    | .vec _ _ => e) HEnv.empty

private def fmtSV : (t : HType) → t.denote → String
  | .bit, b => if b then "1'b1" else "1'b0"
  | .bv w, v => s!"{max w 1}'d{v.toNat}"
  | .vec _ _, _ => "'0"

private def fmtCpp : (t : HType) → t.denote → String
  | .bit, b => if b then "true" else "false"
  | .bv _, v => s!"{v.toNat}ULL"
  | .vec _ _, _ => "{}"

private def svDecl (nm : String) : HType → String
  | .bv w => if w <= 1 then s!"  logic {nm};" else s!"  logic [{w - 1}:0] {nm};"
  | _ => s!"  logic {nm};"

/-- Self-checking SystemVerilog testbench (Verilator `--binary --timing`) with Lean expectations. -/
def svTestbench (m : HModule) (ins outs : List HEnv) : String := Id.run do
  let dom := m.domain
  let rstOn := if dom.resetActiveHigh then "1'b1" else "1'b0"
  let rstOff := if dom.resetActiveHigh then "1'b0" else "1'b1"
  let mut l : Array String := #["`timescale 1ns/1ps", s!"module tb_{m.name};",
    s!"  logic {dom.clkName} = 1'b0;", s!"  logic {dom.rstName} = {rstOn};"]
  for p in m.inputs do l := l.push (svDecl p.name p.ty)
  for o in m.outputs do l := l.push (svDecl o.name o.ty)
  let conns := [s!".{dom.clkName}({dom.clkName})", s!".{dom.rstName}({dom.rstName})"] ++
    (m.inputs.map fun p => s!".{p.name}({p.name})") ++ (m.outputs.map fun o => s!".{o.name}({o.name})")
  l := l.push s!"  {m.name} dut ({String.intercalate ", " conns});"
  l := l.push "  initial begin"
  for p in m.inputs do l := l.push s!"    {p.name} = '0;"
  -- one reset edge with all inputs low, then release reset
  l := l.push s!"    #1 {dom.clkName} = 1'b1; #1 {dom.clkName} = 1'b0;"
  l := l.push s!"    {dom.rstName} = {rstOff};"
  for (i, (inp, out)) in (List.range ins.length).zip (ins.zip outs) do
    for p in m.inputs do l := l.push s!"    {p.name} = {fmtSV p.ty (inp.lookup p.ty p.name)};"
    l := l.push "    #1;"
    for o in m.outputs do
      let e := fmtSV o.ty (out.lookup o.ty o.name)
      l := l.push s!"    if ({o.name} !== {e}) begin $display(\"[REGRESS FAIL] {m.name} cycle {i}: {o.name}=%0d expected {e}\", {o.name}); $fatal(1); end"
    l := l.push s!"    {dom.clkName} = 1'b1; #1; {dom.clkName} = 1'b0;"
  l := l.push s!"    $display(\"[REGRESS PASS] {m.name}: {ins.length} cycles match Lean\");"
  l := l.push "    $finish;"
  l := l.push "  end"
  l := l.push "endmodule"
  return String.intercalate "\n" l.toList ++ "\n"

/-- Self-checking C++ testbench for the CppSim header (compiled with `-Wall -Wextra -Werror`). -/
def cppTestbench (m : HModule) (headers : List String) (ins outs : List HEnv) : String := Id.run do
  let mut l : Array String := #["#include <cstdio>"]
  for h in headers do l := l.push s!"#include \"{h}\""
  l := l.push "int main() {"
  l := l.push s!"  Sim_{m.name} s;"
  l := l.push "  s.reset();"
  for (i, (inp, out)) in (List.range ins.length).zip (ins.zip outs) do
    for p in m.inputs do l := l.push s!"  s.{p.name} = {fmtCpp p.ty (inp.lookup p.ty p.name)};"
    l := l.push "  s.eval();"
    for o in m.outputs do
      let e := fmtCpp o.ty (out.lookup o.ty o.name)
      l := l.push s!"  if (s.{o.name} != {e}) \{ std::fprintf(stderr, \"[REGRESS FAIL] {m.name} cpp cycle {i}: {o.name}=%llu expected %s\\n\", (unsigned long long)s.{o.name}, \"{e}\"); return 1; }"
    l := l.push "  s.tick();"
  l := l.push s!"  std::printf(\"[REGRESS PASS] {m.name} CppSim: {ins.length} cycles match Lean\\n\");"
  l := l.push "  return 0;"
  l := l.push "}"
  return String.intercalate "\n" l.toList ++ "\n"

/-! ## Static-checker rejections (fixes 2, 4, 5, 6) -/

private def passChild : HModule :=
  { name := "RejPassChild", inputs := [inBV "i" 4],
    outputs := [{ name := "o", ty := .bv 4, expr := bvRef 4 "i" }] }

private def withChild (top : String) (child : HModule) (childPorts : List PortDecl) : HDesign :=
  { top, modules := [child,
      { name := top, inputs := [inBV "x" 4]
        submods := [{ instName := "u", moduleName := child.name,
                      inWires := child.inputs.map fun p => { portName := p.name, ty := p.ty, expr := .ref p.ty "x" },
                      outPorts := childPorts }]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "x" }] }] }

def rejections : List (String × HDesign × String) := [
  ("SV keyword as input port (`expect`, found by difftest)", single
      { name := "RejKwInput", inputs := [inBV "expect" 4]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "expect" }] },
    "input port 'expect' is a SystemVerilog keyword"),
  ("SV keyword as output port", single
      { name := "RejKwOutput", inputs := [inBV "x" 4]
        outputs := [{ name := "output", ty := .bv 4, expr := bvRef 4 "x" }] },
    "output port 'output' is a SystemVerilog keyword"),
  ("SV keyword as memory", single
      { name := "RejKwMem", inputs := [inBV "a" 2]
        mems := [{ name := "table", kind := .combLUT, addrWidth := 2, dataWidth := 2, rAddr := bvRef 2 "a",
                   wEn := .litBit false, wAddr := lit 2 0, wData := lit 2 0, initData := #[1, 2, 3, 0] }]
        outputs := [{ name := "o", ty := .bv 2, expr := bvRef 2 "table_rdata" }] },
    "memory 'table' is a SystemVerilog keyword"),
  ("SV keyword as submodule instance", { top := "RejKwInst", modules := [passChild,
      { name := "RejKwInst", inputs := [inBV "x" 4]
        submods := [{ instName := "class", moduleName := "RejPassChild",
                      inWires := [{ portName := "i", ty := .bv 4, expr := bvRef 4 "x" }],
                      outPorts := [{ name := "o", ty := .bv 4 }] }]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "class_o" }] }] },
    "submodule instance 'class' is a SystemVerilog keyword"),
  ("SV keyword as clock name", single
      { name := "RejKwClock", domain := { clkName := "edge" }, inputs := [inBV "x" 4]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "x" }] },
    "clock 'edge' is a SystemVerilog keyword"),
  ("SV keyword as module name", single
      { name := "module", inputs := [inBV "x" 4]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "x" }] },
    "module 'module' is a SystemVerilog keyword"),
  ("comb cycle through submodule", { top := "RejSubCycle", modules := [passChild,
      { name := "RejSubCycle", inputs := [inBV "x" 4]
        submods := [{ instName := "u", moduleName := "RejPassChild",
                      inWires := [{ portName := "i", ty := .bv 4, expr := .bvAdd (bvRef 4 "u_o") (bvRef 4 "x") }],
                      outPorts := [{ name := "o", ty := .bv 4 }] }]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "u_o" }] }] },
    "Combinational cycle"),
  ("comb cycle through two submodules", { top := "RejSubCycle2", modules := [passChild,
      { name := "RejSubCycle2", inputs := [inBV "x" 4]
        wires := [{ name := "w", ty := .bv 4, expr := .bvXor (bvRef 4 "u2_o") (bvRef 4 "x") }]
        submods := [{ instName := "u1", moduleName := "RejPassChild",
                      inWires := [{ portName := "i", ty := .bv 4, expr := bvRef 4 "w" }],
                      outPorts := [{ name := "o", ty := .bv 4 }] },
                    { instName := "u2", moduleName := "RejPassChild",
                      inWires := [{ portName := "i", ty := .bv 4, expr := bvRef 4 "u1_o" }],
                      outPorts := [{ name := "o", ty := .bv 4 }] }]
        outputs := [{ name := "y", ty := .bv 4, expr := bvRef 4 "u1_o" }] }] },
    "Combinational cycle"),
  ("combLUT -> wire -> same combLUT cycle", single
      { name := "RejLUTCycle", inputs := [inBV "a" 2]
        wires := [{ name := "w", ty := .bv 2, expr := .bvXor (bvRef 2 "m_rdata") (bvRef 2 "a") }]
        mems := [{ name := "m", kind := .combLUT, addrWidth := 2, dataWidth := 2, rAddr := bvRef 2 "w",
                   wEn := .litBit false, wAddr := lit 2 0, wData := lit 2 0, initData := #[1, 2, 3, 0] }]
        outputs := [{ name := "o", ty := .bv 2, expr := bvRef 2 "m_rdata" }] },
    "Combinational cycle"),
  ("writable RAM with initData", single
      { name := "RejWritableInit", inputs := [inBV "a" 2, inBit "we"]
        mems := [{ name := "m", kind := .syncBRAM, addrWidth := 2, dataWidth := 8, rAddr := bvRef 2 "a",
                   wEn := bitRef "we", wAddr := bvRef 2 "a", wData := lit 8 0, initData := #[5, 6, 7, 8] }]
        outputs := [{ name := "o", ty := .bv 8, expr := bvRef 8 "m_rdata" }] },
    "initData is only allowed"),
  ("zero-width concat operand", single
      { name := "RejZeroCat", inputs := [inBV "x" 4]
        outputs := [{ name := "o", ty := .bv 4, expr := .bvCat (bvRef 4 "x") (.litBV (0 : BitVec 0)) }] },
    "Zero-width"),
  ("zero-width input port", single
      { name := "RejZeroPort", inputs := [inBV "z" 0, inBV "x" 4]
        outputs := [{ name := "o", ty := .bv 4, expr := bvRef 4 "x" }] },
    "Zero-width"),
  ("child reset polarity differs", withChild "RejPolarity"
      { passChild with name := "RejPolChild", domain := { resetActiveHigh := false } } [{ name := "o", ty := .bv 4 }],
    "reset polarity"),
  ("child clock name differs", withChild "RejClkName"
      { passChild with name := "RejClkChild", domain := { clkName := "clk" } } [{ name := "o", ty := .bv 4 }],
    "clock/reset ports"),
  ("child reset name differs", withChild "RejRstName"
      { passChild with name := "RejRstChild", domain := { rstName := "rst" } } [{ name := "o", ty := .bv 4 }],
    "clock/reset ports"),
  ("child with extra clock domain", withChild "RejExtraDom"
      { passChild with name := "RejDomChild", extraDomains := [ClockDomain.mkNamed "aux" "aux_clk" "aux_rst"] }
      [{ name := "o", ty := .bv 4 }],
    "extra clock domains"),
  ("blackbox clock names differ across parents", { top := "RejBBTop", modules := [
      { name := "RejBBOther", domain := { clkName := "clk2" }, inputs := [inBit "a"]
        blackboxes := [{ instName := "bb", moduleName := "VendorBox", inWires := [{ portName := "d", ty := .bit, expr := bitRef "a" }],
                         outPorts := [] }]
        outputs := [{ name := "y", ty := .bit, expr := bitRef "a" }] },
      { name := "RejBBTop", inputs := [inBit "a"]
        blackboxes := [{ instName := "bb", moduleName := "VendorBox", inWires := [{ portName := "d", ty := .bit, expr := bitRef "a" }],
                         outPorts := [] }]
        outputs := [{ name := "y", ty := .bit, expr := bitRef "a" }] }] },
    "Blackbox")
]

/-! ## SMT2 emitter refusals (fix 9) -/

private def bbMod : HModule :=
  { name := "RefuseBB", inputs := [inBit "a"]
    blackboxes := [{ instName := "bb", moduleName := "VendorBox", inWires := [{ portName := "d", ty := .bit, expr := bitRef "a" }],
                     outPorts := [] }]
    asserts := [{ name := "t", cond := .litBit true, msg := "trivial" }]
    outputs := [{ name := "y", ty := .bit, expr := bitRef "a" }] }

private def dualDomMod : HModule :=
  { name := "RefuseDual", inputs := [inBit "a"], extraDomains := [ClockDomain.mkNamed "aux" "aux_clk" "aux_rst"]
    asserts := [{ name := "t", cond := .litBit true, msg := "trivial" }]
    outputs := [{ name := "y", ty := .bit, expr := bitRef "a" }] }

private def subMod : HModule :=
  { regSubChainTop with asserts := [{ name := "t", cond := .litBit true, msg := "trivial" }] }

open Backend.SMT2 in
/-- `(label, script)` pairs that MUST be fail-closed refusals. -/
def refusals : List (String × String) := [
  ("emitBMC submods", emitBMC subMod 4), ("emitKInductionStep submods", emitKInductionStep subMod 1),
  ("emitCoverBMC submods", emitCoverBMC subMod "c" 4),
  ("emitTraceEquivCheck submods", emitTraceEquivCheck subMod [HEnv.empty] [HEnv.empty]),
  ("emitBMCWithModel submods", emitBMCWithModel subMod 4),
  ("emitBMC blackbox", emitBMC bbMod 4), ("emitKInductionStep blackbox", emitKInductionStep bbMod 1),
  ("emitBMC extraDomains", emitBMC dualDomMod 4), ("emitKInductionStep extraDomains", emitKInductionStep dualDomMod 1),
  ("emitCHC submods", emitCHC subMod),
  -- port-level re-entry through ONE instance cannot be scheduled at instance granularity:
  ("emitDesignBMC instance re-entry", emitDesignBMC
      { regReentrantDesign with modules := [regReentrantChild,
          { regReentrantTop with asserts := [{ name := "t", cond := .litBit true, msg := "trivial" }] }] } 2)
]

/-! ## Blackbox parameters & CDC timing constraints -/

/-- Two instances of the SAME blackbox primitive with DIFFERENT parameters: FIRRTL must emit two
    `extmodule`s (shared `defname`) so firtool instantiates each with its own `WIDTH`. -/
def regBBParams : HModule :=
  let bb (inst w : String) : BlackBoxInst :=
    { instName := inst, moduleName := "VendorDly", params := [("WIDTH", w)],
      inWires := [{ portName := "d", ty := .bit, expr := bitRef "a" }], outPorts := [{ name := "q", ty := .bit }] }
  { name := "RegBBParams", inputs := [inBit "a"], blackboxes := [bb "u_a" "4", bb "u_b" "8"]
    outputs := [{ name := "y", ty := .bit, expr := .bXor (bitRef "u_a_q") (bitRef "u_b_q") }] }

/-- 2-FF synchronizer whose stage names do NOT follow a `_s1`/`_s2` convention: the false path
    must target only the FIRST stage (`meta`, captured from domain `src`), never `stable`. -/
def regCDCStages : HModule :=
  { name := "RegCDCStages", extraDomains := [ClockDomain.mkNamed "src" "src_clk" "src_rst"]
    inputs := [{ name := "x", ty := .bit, domain := "src" }]
    regs := [{ name := "src_r", ty := .bit, init := false, domain := "src" },
             { name := "meta", ty := .bit, init := false, cdcSync := true },
             { name := "stable", ty := .bit, init := false, cdcSync := true }]
    rules := [{ name := "cap_src", guard := .litBit true, domain := "src",
                updates := [.setReg "src_r" .bit (bitRef "x")] },
              { name := "sync", guard := .litBit true, cdcAllowed := true,
                updates := [.setReg "meta" .bit (bitRef "src_r"), .setReg "stable" .bit (bitRef "meta")] }]
    outputs := [{ name := "y", ty := .bit, expr := bitRef "stable" }] }

private def countSub (s needle : String) : Nat := (s.splitOn needle).length - 1

/-- Lean-side checks for blackbox parameter sets and CDC constraints; returns report lines. -/
def checkBBAndConstraints (rd : System.FilePath) : IO (Array String) := do
  let mut ok : Array String := #[]
  let bbD : HDesign := { top := regBBParams.name, modules := [regBBParams] }
  match Check.checkDesign bbD with
  | .error e => throw <| IO.userError s!"[regress] RegBBParams rejected: {e}"
  | .ok () => pure ()
  let fir := Backend.FIRRTL.emitDesign bbD
  if countSub fir "defname = VendorDly" != 2 || countSub fir "parameter WIDTH = 4" != 1 ||
     countSub fir "parameter WIDTH = 8" != 1 then
    throw <| IO.userError "[regress] FIRRTL did not emit one extmodule per blackbox parameter set"
  IO.FS.writeFile (rd / "RegBBParams.fir") fir
  IO.FS.writeFile (rd / "RegBBParams.sv") (Backend.Verilog.emitDesign bbD)
  ok := ok.push "[BBPARAM OK] RegBBParams: 2 extmodules (WIDTH=4, WIDTH=8), defname VendorDly"
  match Check.checkModule regCDCStages with
  | .error e => throw <| IO.userError s!"[regress] RegCDCStages rejected: {e}"
  | .ok () => pure ()
  let xdc := Backend.Verilog.emitXDCConstraints regCDCStages
  let sdc := Backend.Verilog.emitSDCConstraints regCDCStages
  for (nm, txt) in [("XDC", xdc), ("SDC", sdc)] do
    let fps := (txt.splitOn "\n").filter (·.startsWith "set_false_path")
    if fps.any (fun l => countSub l "stable" > 0) then
      throw <| IO.userError s!"[regress] {nm}: false path on second synchronizer stage 'stable' (stage1->stage2 untimed)"
    if !fps.any (fun l => countSub l "meta_reg" > 0) then
      throw <| IO.userError s!"[regress] {nm}: missing false path into first synchronizer stage 'meta'"
  if countSub xdc "ASYNC_REG TRUE" != 2 then
    throw <| IO.userError "[regress] XDC: ASYNC_REG must be set on both synchronizer stages"
  IO.FS.writeFile (rd / "RegCDCStages.xdc") xdc
  IO.FS.writeFile (rd / "RegCDCStages.sdc") sdc
  ok := ok.push "[CDC-CONSTRAINT OK] RegCDCStages: false path only into first stage, ASYNC_REG on both"
  return ok

/-- Run all regressions: write artifacts under `outDir/regress` and assert Lean-side checks. -/
def runRegressions (outDir : System.FilePath) : IO Unit := do
  let rd := outDir / "regress"
  IO.FS.createDirAll rd
  let mut svList : Array String := #[]
  let mut firList : Array String := #[]
  let mut cppList : Array String := #[]
  let mut unsatList : Array String := #[]
  let mut satList : Array String := #[]
  for r in simRegs do
    let d := r.design
    match Check.checkDesign d with
    | .error e => throw <| IO.userError s!"[regress] {d.top} unexpectedly rejected: {e}"
    | .ok () => pure ()
    let some top := d.findModule d.top | throw <| IO.userError s!"[regress] {d.top}: no top"
    let ins := r.inputs.map (mkEnv top)
    let outs := runDesign d ins
    IO.FS.writeFile (rd / s!"{d.top}.sv") (Backend.Verilog.emitDesign d)
    IO.FS.writeFile (rd / s!"{d.top}.fir") (Backend.FIRRTL.emitDesign d)
    IO.FS.writeFile (rd / s!"Sim_{d.top}.hpp") (Backend.CppSim.emitDesign d)
    for h in r.alsoHeaders do
      IO.FS.writeFile (rd / s!"Sim_{h.top}.hpp") (Backend.CppSim.emitDesign h)
    IO.FS.writeFile (rd / s!"tb_{d.top}.sv") (svTestbench top ins outs)
    -- child headers FIRST, then the parent (both orders exercise the per-module include guards)
    let hdrs := r.alsoHeaders.map (fun h => s!"Sim_{h.top}.hpp") ++ [s!"Sim_{d.top}.hpp"] ++
      r.alsoHeaders.map (fun h => s!"Sim_{h.top}.hpp")
    IO.FS.writeFile (rd / s!"tb_{d.top}.cpp") (cppTestbench top hdrs ins outs)
    svList := svList.push d.top
    cppList := cppList.push d.top
    if r.fir then firList := firList.push d.top
    if r.smtFlat then
      writeSMT2 (rd / s!"{d.top}_trace.smt2") (Backend.SMT2.emitTraceEquivCheck top ins outs)
      unsatList := unsatList.push s!"{d.top}_trace"
      if r.smtSafety then
        writeSMT2 (rd / s!"{d.top}_bmc.smt2") (Backend.SMT2.emitBMC top 4)
        writeSMT2 (rd / s!"{d.top}_kind.smt2") (Backend.SMT2.emitKInductionStep top 1)
        writeSMT2 (rd / s!"{d.top}_chc.smt2") (Backend.SMT2.emitCHC top)
        unsatList := unsatList.push s!"{d.top}_bmc" |>.push s!"{d.top}_kind"
        satList := satList.push s!"{d.top}_chc"
    if r.smtHier then
      writeSMT2 (rd / s!"{d.top}_hier_trace.smt2") (Backend.SMT2.emitDesignTraceEquivCheck d ins outs)
      unsatList := unsatList.push s!"{d.top}_hier_trace"
  -- Static checker must reject each bad design with the expected diagnostic
  let mut okLines : Array String := #[]
  for (label, d, needle) in rejections do
    match Check.checkDesign d with
    | .ok () => throw <| IO.userError s!"[regress] Check FAILED to reject: {label} ({d.top})"
    | .error e =>
      if (e.splitOn needle).length < 2 then
        throw <| IO.userError s!"[regress] Check rejected {label} with unexpected diagnostic: {e}"
      okLines := okLines.push s!"[REJECT OK] {label}: {e}"
  -- SMT2 emitters must refuse unsupported modules (fail-closed) and `writeSMT2` must throw
  for (label, script) in refusals do
    if !script.startsWith "; ERROR" then
      throw <| IO.userError s!"[regress] SMT2 emitter did NOT refuse: {label}"
    let threw ← (try writeSMT2 (rd / "refused_should_not_exist.smt2") script; pure false catch _ => pure true)
    if !threw then throw <| IO.userError s!"[regress] writeSMT2 accepted a refused script: {label}"
    okLines := okLines.push s!"[REFUSE OK] {label}"
  -- Undefined-symbol self-check must catch dangling references
  match Backend.SMT2.checkScriptSymbols "(set-logic QF_ABV)\n(declare-const a Bool)\n(assert (and a dangling_t0))\n(check-sat)\n" with
  | some "dangling_t0" => okLines := okLines.push "[SELFCHECK OK] undefined symbol detected"
  | other => throw <| IO.userError s!"[regress] SMT2 self-check missed an undefined symbol (got {repr other})"
  if !(Backend.SMT2.guardScript "(set-logic QF_ABV)\n(assert x)\n(check-sat)\n").startsWith "; ERROR" then
    throw <| IO.userError "[regress] guardScript did not fail closed"
  okLines := okLines ++ (← checkBBAndConstraints rd)
  -- Positive control: port-level submodule re-entry is accepted (only TRUE cycles rejected)
  okLines := okLines.push "[ACCEPT OK] RegReentrant (port-level re-entry is not a cycle)"
  let wr (f : String) (xs : Array String) := IO.FS.writeFile (rd / f) (String.intercalate "\n" xs.toList ++ "\n")
  wr "sv.list" svList; wr "fir.list" firList; wr "cpp.list" cppList
  wr "unsat.list" unsatList; wr "sat.list" satList
  wr "rejects.ok" okLines
  IO.println s!"[lambda-hdl-gen] Regressions: {simRegs.length} sim designs, {rejections.length} rejections, {refusals.length} SMT2 refusals"

end LambdaHDL.Regress
