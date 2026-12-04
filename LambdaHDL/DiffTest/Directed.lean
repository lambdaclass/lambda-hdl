import LambdaHDL

/-!
# Directed single-bug regression cases (`LambdaHDL.DiffTest.Directed`)

Each module isolates exactly one construct (named in its docstring) so that a failure, or a
fix, maps to a single emitter/semantics bug in `scripts/difftest_xfail.txt`.
-/

namespace LambdaHDL.DiffTest.Directed

open LambdaHDL

private def bv (w : Nat) (n : String) : HExpr (.bv w) := .ref (.bv w) n
private def bit (n : String) : HExpr .bit := .ref .bit n

/-- Dynamic index into a non-power-of-two `Vec 3` by a *narrow arithmetic* index `a + b`
    (2-bit wrap-around): Verilog `((a + b) % 3)` is evaluated at 32 bits. -/
def dirVecIdxMod : HModule :=
  { name := "DirVecIdxMod"
    inputs := [{ name := "v", ty := .vec 3 (.bv 8) }, { name := "a", ty := .bv 2 }, { name := "b", ty := .bv 2 }]
    outputs := [{ name := "y", ty := .bv 8,
                  expr := .vecIdx (by decide) (.ref (.vec 3 (.bv 8)) "v") (.bvAdd (bv 2 "a") (bv 2 "b")) }] }

/-- Dynamic index into a non-power-of-two `Vec 5` by a 2-bit index (narrower than clog2 5):
    FIRRTL `bits(rem(i, UInt<3>(5)), 2, 0)` on a 2-bit `rem` result. -/
def dirNarrowIdx : HModule :=
  { name := "DirNarrowIdx"
    inputs := [{ name := "v", ty := .vec 5 (.bv 8) }, { name := "i", ty := .bv 2 }]
    outputs := [{ name := "y", ty := .bv 8, expr := .vecIdx (by decide) (.ref (.vec 5 (.bv 8)) "v") (bv 2 "i") }] }

/-- `HAssert` in an active-low-reset module (FIRRTL assert enable = `not(rst_n)`). -/
def dirAssertLowRst : HModule :=
  { name := "DirAssertLowRst"
    domain := { rstName := "rst_n", resetActiveHigh := false }
    inputs := [{ name := "x", ty := .bv 4 }]
    regs := [{ name := "cnt", ty := .bv 4, init := 0#4 }]
    rules := [{ name := "inc", guard := .litBit true,
                updates := [.setReg "cnt" (.bv 4) (.bvAdd (bv 4 "cnt") (.litBV 1#4))] }]
    outputs := [{ name := "y", ty := .bv 4, expr := bv 4 "cnt" }]
    asserts := [{ name := "cnt_small", cond := .bvUlt (bv 4 "cnt") (.litBV 5#4), msg := "cnt < 5" }] }

/-- Writable `syncBRAM` WITHOUT `initData` (writable-RAM `initData` is now rejected by `Check`;
    see `rejected`): the registered read latch must be cleared by reset, so cycle 0 reads 0. -/
def dirRamInit : HModule :=
  { name := "DirRamInit"
    inputs := [{ name := "ra", ty := .bv 2 }, { name := "we", ty := .bit }, { name := "wa", ty := .bv 2 },
               { name := "wd", ty := .bv 8 }]
    mems := [{ name := "m", kind := .syncBRAM, addrWidth := 2, dataWidth := 8, rAddr := bv 2 "ra",
               wEn := bit "we", wAddr := bv 2 "wa", wData := bv 8 "wd" }]
    outputs := [{ name := "rd", ty := .bv 8, expr := bv 8 "m_rdata" }] }

/-- Writable `combLUT` with `initData` (FIRRTL drops it) — now rejected by `Check`. -/
def dirLutInit : HModule :=
  { name := "DirLutInit"
    inputs := [{ name := "ra", ty := .bv 2 }, { name := "we", ty := .bit }, { name := "wa", ty := .bv 2 },
               { name := "wd", ty := .bv 8 }]
    mems := [{ name := "m", kind := .combLUT, addrWidth := 2, dataWidth := 8, rAddr := bv 2 "ra",
               wEn := bit "we", wAddr := bv 2 "wa", wData := bv 8 "wd", initData := #[0x11, 0x22, 0x33, 0x44] }]
    outputs := [{ name := "rd", ty := .bv 8, expr := bv 8 "m_rdata" }] }

/-- `bvCat` with a zero-width low operand (`bv 0` is emitted as 1 bit). -/
def dirZeroCat : HModule :=
  { name := "DirZeroCat"
    inputs := [{ name := "x", ty := .bv 8 }, { name := "z", ty := .bv 4 }]
    outputs := [{ name := "y", ty := .bv 8,
                  expr := HExpr.bvCat (w1 := 8) (w2 := 0) (bv 8 "x") (HExpr.bvSlice (bv 4 "z") 1 0) }] }

/-- `bvSlice`/`bvSext` of a 1-bit source (Verilog temp declared `logic t;` then `t[0:0]`). -/
def dirW1Ext : HModule :=
  { name := "DirW1Ext"
    inputs := [{ name := "x", ty := .bv 1 }]
    outputs := [{ name := "s", ty := .bv 1, expr := .bvSlice (bv 1 "x") 0 1 },
                { name := "e", ty := .bv 4, expr := .bvSext (bv 1 "x") 4 }] }

/-- Two `combLUT` ROMs where the second's address is a wire of the first's read data:
    `stepModule` evaluates combLUT addresses against first-pass (stale) wires. -/
def dirCombChain : HModule :=
  { name := "DirCombChain"
    inputs := [{ name := "a", ty := .bv 2 }]
    wires := [{ name := "a2", ty := .bv 2, expr := .bvSlice (bv 8 "m0_rdata") 0 2 }]
    mems := [{ name := "m0", kind := .combLUT, addrWidth := 2, dataWidth := 8, rAddr := bv 2 "a",
               wEn := .litBit false, wAddr := .litBV 0#2, wData := .litBV 0#8, initData := #[1, 2, 3, 0] },
             { name := "m1", kind := .combLUT, addrWidth := 2, dataWidth := 8, rAddr := bv 2 "a2",
               wEn := .litBit false, wAddr := .litBV 0#2, wData := .litBV 0#8,
               initData := #[0xA0, 0xA1, 0xA2, 0xA3] }]
    outputs := [{ name := "y", ty := .bv 8, expr := bv 8 "m1_rdata" }] }

/-- Byte-masked memory with `dataWidth = 8` (1-bit strobe temp indexed `[0]` in Verilog). -/
def dirStrb8 : HModule :=
  { name := "DirStrb8"
    inputs := [{ name := "ra", ty := .bv 2 }, { name := "we", ty := .bit }, { name := "wa", ty := .bv 2 },
               { name := "wd", ty := .bv 8 }, { name := "ws", ty := .bv 1 }]
    mems := [{ name := "m", kind := .syncBRAM, addrWidth := 2, dataWidth := 8, rAddr := bv 2 "ra",
               wEn := bit "we", wAddr := bv 2 "wa", wData := bv 8 "wd", wStrb := some (bv 1 "ws") }]
    outputs := [{ name := "rd", ty := .bv 8, expr := bv 8 "m_rdata" }] }

/-- Logical/arithmetic right shift by a constant amount ≥ 2^31 (firtool folds `dshr` by a
    constant into `shr` with a 32-bit amount and rejects it). -/
def dirHugeShr : HModule :=
  { name := "DirHugeShr"
    inputs := [{ name := "x", ty := .bv 16 }]
    outputs := [{ name := "y", ty := .bv 16, expr := .bvShr (bv 16 "x") (.litBV (BitVec.ofNat 40 (2 ^ 35))) },
                { name := "z", ty := .bv 16, expr := .bvAshr (bv 16 "x") (.litBV (BitVec.ofNat 40 (2 ^ 35))) }] }

/-- A plain writable `combLUT` (CppSim's `tick()` emits unused `_raddr_`/`_ren_` locals). -/
def dirLut : HModule :=
  { name := "DirLut"
    inputs := [{ name := "ra", ty := .bv 2 }, { name := "we", ty := .bit }, { name := "wa", ty := .bv 2 },
               { name := "wd", ty := .bv 8 }]
    mems := [{ name := "m", kind := .combLUT, addrWidth := 2, dataWidth := 8, rAddr := bv 2 "ra",
               wEn := bit "we", wAddr := bv 2 "wa", wData := bv 8 "wd" }]
    outputs := [{ name := "rd", ty := .bv 8, expr := bv 8 "m_rdata" }] }

/-- Writable `syncBRAM` with `initData` — rejected by `Check` (FIRRTL cannot express it). -/
def dirRamInitData : HModule :=
  { dirRamInit with
    name := "DirRamInitData"
    mems := dirRamInit.mems.map (fun (md : MemDecl) => { md with initData := #[0x11, 0x22, 0x33, 0x44] }) }

/-- Wires and registers named after SystemVerilog keywords (`expect`, `logic`, `buf`, `table`):
    the direct SV emitter escapes them (`_sv_expect`, …) and firtool renames them; every backend
    must still match the Lean trace. (Keyword *port* names are rejected by the checker.) -/
def dirKeywordInternals : HModule :=
  { name := "DirKeywordInternals"
    inputs := [{ name := "x", ty := .bv 8 }, { name := "en", ty := .bit }]
    wires := [{ name := "expect", ty := .bv 8, expr := .bvXor (bv 8 "x") (bv 8 "logic") },
              { name := "table", ty := .bit, expr := .bAnd (bit "en") (bit "buf") }]
    regs := [{ name := "logic", ty := .bv 8, init := 0#8 }, { name := "buf", ty := .bit, init := false }]
    rules := [{ name := "upd", guard := bit "en",
                updates := [.setReg "logic" (.bv 8) (.bvAdd (bv 8 "expect") (.litBV 1#8)),
                            .setReg "buf" .bit (.bNot (bit "buf"))] }]
    outputs := [{ name := "y", ty := .bv 8, expr := bv 8 "expect" },
                { name := "t", ty := .bit, expr := bit "table" }] }

def cases : List HDesign :=
  [dirVecIdxMod, dirNarrowIdx, dirAssertLowRst, dirRamInit, dirW1Ext,
   dirCombChain, dirStrb8, dirHugeShr, dirLut, dirKeywordInternals].map fun m => { top := m.name, modules := [m] }

/-- Directed designs that `Check.checkDesign` MUST reject (constructs no backend can emit
    portably); `lambda-hdl-difftest` fails if any of them is accepted. -/
def rejected : List HDesign :=
  [dirLutInit, dirRamInitData, dirZeroCat].map fun m => { top := m.name, modules := [m] }

end LambdaHDL.DiffTest.Directed
