import LambdaHDL.Core.Check
import LambdaHDL.Backend.Verilog

/-!
# Tests for the SystemVerilog keyword check (`Check.checkNoKeywordNames`)

Keywords are rejected as module, port, clock/reset, memory and instance names (more cases in
`Examples/Regressions.lean`, run by `make regress`) and escaped by the SV emitter as wire and
register names (the directed difftest case `DirKeywordInternals` checks all backends).
-/

namespace LambdaHDL.Tests.Keywords

open LambdaHDL LambdaHDL.Check LambdaHDL.Keywords

private def accepted (m : HModule) : Bool :=
  match checkModule m with
  | .ok _ => true
  | .error _ => false

private def rejectedWith (m : HModule) (needle : String) : Bool :=
  match checkModule m with
  | .ok _ => false
  | .error e => (e.splitOn needle).length ≥ 2

#guard svKeywords.length = 248
#guard svKeywords.eraseDups.length = svKeywords.length
#guard ["expect", "logic", "wire", "reg", "input", "output", "module", "always_ff", "edge",
  "begin", "end", "assign", "class", "interface", "bit", "int", "string", "type"].all isSVKeyword
-- Keywords are case-sensitive; prefixes, suffixes and look-alikes are fine.
#guard !(["expected", "Logic", "WIRE", "wire_0", "input_valid", "out", "endx", "clk", "rst",
  "data", "valid", "ready", "acc", "sh", "ph", "tx"].any isSVKeyword)

private def portModule (inName outName : String) : HModule :=
  { name := "KwTest", inputs := [{ name := inName, ty := .bv 4 }],
    outputs := [{ name := outName, ty := .bv 4, expr := .ref (.bv 4) inName }] }

#guard accepted (portModule "expected" "result")
#guard accepted (portModule "Logic" "wire_0")
#guard rejectedWith (portModule "expect" "result") "input port 'expect' is a SystemVerilog keyword"
#guard rejectedWith (portModule "x" "assign") "output port 'assign' is a SystemVerilog keyword"
#guard rejectedWith { portModule "x" "y" with domain := { rstName := "reg" } }
  "reset 'reg' is a SystemVerilog keyword"

/-- Internal wires and registers named after keywords are accepted and escaped in SV. -/
private def internalKw : HModule :=
  { name := "KwInternal", inputs := [{ name := "x", ty := .bv 4 }],
    wires := [{ name := "expect", ty := .bv 4, expr := .ref (.bv 4) "x" }],
    outputs := [{ name := "y", ty := .bv 4, expr := .ref (.bv 4) "expect" }] }

#guard accepted internalKw
#guard Backend.Verilog.svIdent "expect" = "_sv_expect"
#guard Backend.Verilog.svIdent "buf" = "_sv_buf"
#guard Backend.Verilog.svIdent "expected" = "expected"

end LambdaHDL.Tests.Keywords
