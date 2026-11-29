/-!
# LambdaHDL Hardware Type Universe (`LambdaHDL.Core.Type`)

Clean-sheet, deeply-embedded hardware types in Lean 4:
- `bit`: single-bit Boolean signal (`Bool`)
- `bv w`: `w`-bit unsigned/signed bitvector (`BitVec w`)
- `vec n el`: first-class fixed-size hardware vector (`Fin n → el.denote`)
- Explicit `MemKind` (`syncBRAM` for true FPGA Block RAM vs. `combLUT` for distributed LUTRAM)
- Explicit `ClockDomain` configuration (clock name + reset polarity)
- Typed `ReadyValidSpec` stream specification
-/

namespace LambdaHDL

/-- Deeply-embedded hardware type universe. -/
inductive HType where
  | bit : HType
  | bv (w : Nat) : HType
  | vec (n : Nat) (elem : HType) : HType
  deriving Repr, DecidableEq, Inhabited, Hashable

namespace HType

/-- Exact Lean mathematical denotation of every hardware type. -/
@[reducible] def denote : HType → Type
  | .bit       => Bool
  | .bv w      => BitVec w
  | .vec n el  => Fin n → el.denote

/-- Canonical reset / zero value for every hardware type. -/
def zero : (t : HType) → t.denote
  | .bit       => false
  | .bv w      => BitVec.ofNat w 0
  | .vec _ el  => fun _ => el.zero

/-- Total bit width of a hardware type. -/
def width : HType → Nat
  | .bit       => 1
  | .bv w      => w
  | .vec n el  => n * el.width

/-- FIRRTL 4.x type syntax. -/
def toFirrtl : HType → String
  | .bit       => "UInt<1>"
  | .bv w      => s!"UInt<{max w 1}>"
  | .vec n el  => s!"{el.toFirrtl}[{n}]"

/-- SystemVerilog scalar/packed base type. -/
def toSVScalar : HType → String
  | .bit       => "logic"
  | .bv w      => if w <= 1 then "logic" else s!"logic [{w - 1}:0]"
  | .vec _ el  => el.toSVScalar

end HType

/-- Explicit clock/reset domain descriptor (prevents cross-domain confusion). -/
structure ClockDomain where
  name            : String := "sys"
  clkName         : String := "clock"
  rstName         : String := "reset"
  resetActiveHigh : Bool   := true
  deriving Repr, DecidableEq, Inhabited

/-- Default synchronous active-high reset domain (`clock`, `reset`). -/
def ClockDomain.default : ClockDomain := {}

/-- Named clock/reset domain with custom clock and reset port names (for true multi-clock modules). -/
def ClockDomain.mkNamed (name clkName rstName : String) (resetActiveHigh : Bool := true) : ClockDomain :=
  { name, clkName, rstName, resetActiveHigh }

/-- Explicit memory classification in the type system:
    - `syncBRAM`: 1-cycle synchronous read -> infers true FPGA `RAMB18E1`/`RAMB36E1` Block RAM!
    - `combLUT`: 0-cycle combinational read -> distributed LUTRAM / small register files. -/
inductive MemKind where
  | syncBRAM
  | combLUT
  deriving Repr, DecidableEq, Inhabited

/-- Typed `ReadyValid` stream channel helper. -/
structure ReadyValidSpec where
  name     : String
  dataType : HType
  deriving Repr, DecidableEq

end LambdaHDL
