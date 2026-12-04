import LambdaHDL.Protocols.Streaming
import LambdaHDL.Core.Check

/-!
# Instances of the verified streaming components (`LambdaHDL.Examples.StreamingExamples`)

* `manchesterTx8`: the serializer at 8 bits (a byte of a 10BASE-T frame) and its theorem.
* `sum16Checker`: an additive 16-bit checksum over bytes. `mixChecker`: a multiply-XOR hash.
  Each comes with its `StepImpl` proof (both are `rfl`) and the instantiated `foldChecker_acc`.
* `#guard` simulations through the executable `stepModule`, and `Check.checkModule` acceptance
  (so the backends accept the modules). Both designs are also in the difftest corpus.
-/

namespace LambdaHDL.Examples.StreamingExamples

open LambdaHDL LambdaHDL.Streaming

/-! ## Manchester serializer -/

def manchesterTx8 : HModule := manchesterTx 8

/-- A byte loaded on cycle `t` is sent as 16 Manchester half-bits on cycles `t + 1 … t + 16`. -/
theorem manchesterTx8_emits (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (ins : Nat → HEnv) (t : Nat) (hload : (ins t).bits "load" = true)
    (hidle : ∀ k, k < 16 → (ins (t + 1 + k)).bits "load" = false) (k : Nat) (hk : k < 16) :
    some ((outN fuel lookupMod manchesterTx8 ins st (t + 1 + k)).bits "tx") =
      (manchester (bitsLSB ((ins t).bvs 8 "word")))[k]? :=
  manchesterTx_emits 8 fuel lookupMod st ins t hload hidle k hk

/-- Load `x` on cycle 0, then idle. -/
def txInputs (x : BitVec 8) (k : Nat) : HEnv :=
  (HEnv.empty.setBit "load" (k == 0)).setBV "word" x

/-- Simulated `tx` on cycles `1 … n`. -/
def simulateTx (x : BitVec 8) (n : Nat) : List Bool :=
  (List.range n).map fun k =>
    (outN 1 (fun _ => none) manchesterTx8 (txInputs x) (initModState 1 (fun _ => none) manchesterTx8)
      (k + 1)).bits "tx"

#guard simulateTx 0xA5#8 16 = manchester (bitsLSB 0xA5#8)
#guard simulateTx 0x00#8 16 = manchester (bitsLSB 0x00#8)
#guard simulateTx 0xFF#8 16 = manchester (bitsLSB 0xFF#8)
#guard manchester (bitsLSB 0x01#8) =
  [false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false]

/-! ## Fold checkers -/

/-- Additive 16-bit checksum over bytes. -/
def sum16 (a : BitVec 16) (d : BitVec 8) : BitVec 16 := a + d.setWidth 16
def sum16E (a : HExpr (.bv 16)) (d : HExpr (.bv 8)) : HExpr (.bv 16) := .bvAdd a (.bvZext d 16)

theorem sum16_impl : StepImpl sum16E sum16 := fun _ _ _ => rfl

def sum16Checker : HModule := foldChecker 8 16 0#16 sum16E

/-- Multiply-XOR hash (FNV-style) over bytes. -/
def mix (a : BitVec 16) (d : BitVec 8) : BitVec 16 := (a ^^^ d.setWidth 16) * 0x0193#16
def mixE (a : HExpr (.bv 16)) (d : HExpr (.bv 8)) : HExpr (.bv 16) :=
  .bvMul (.bvXor a (.bvZext d 16)) (.litBV 0x0193#16)

theorem mix_impl : StepImpl mixE mix := fun _ _ _ => rfl

def mixChecker : HModule := foldChecker 8 16 0x811C#16 mixE

/-- After `clear`, the checksum output is `List.foldl sum16 0` over the bytes fed since. -/
theorem sum16Checker_correct (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (ins : Nat → HEnv) (t n : Nat) (hclear : (ins t).bits "clear" = true)
    (hrun : ∀ k, k < n → (ins (t + 1 + k)).bits "clear" = false) :
    (outN fuel lookupMod sum16Checker ins st (t + 1 + n)).bvs 16 "acc_out" =
      (fedWords 8 (fun k => ins (t + 1 + k)) n).foldl sum16 0#16 :=
  (foldChecker_acc 8 16 0#16 sum16E sum16 sum16_impl fuel lookupMod st ins t n hclear hrun).1

theorem mixChecker_correct (fuel : Nat) (lookupMod : String → Option HModule) (st : ModState)
    (ins : Nat → HEnv) (t n : Nat) (hclear : (ins t).bits "clear" = true)
    (hrun : ∀ k, k < n → (ins (t + 1 + k)).bits "clear" = false) :
    (outN fuel lookupMod mixChecker ins st (t + 1 + n)).bits "ok" =
      ((fedWords 8 (fun k => ins (t + 1 + k)) n).foldl mix 0x811C#16 ==
        (ins (t + 1 + n)).bvs 16 "expected") :=
  (foldChecker_acc 8 16 0x811C#16 mixE mix mix_impl fuel lookupMod st ins t n hclear hrun).2

/-- Feed `bytes` one per cycle (with a bubble after every third byte) after a clear on cycle 0. -/
def feedInputs (bytes : List (BitVec 8)) (expect : BitVec 16) (k : Nat) : HEnv :=
  let slot := k - 1
  let bubble := k ≠ 0 && slot % 4 == 3
  let idx := slot - slot / 4
  let valid := k ≠ 0 && !bubble && idx < bytes.length
  (((HEnv.empty.setBit "clear" (k == 0)).setBit "valid" valid).setBV "word"
    (bytes.getD idx 0#8)).setBV "expected" expect

def simulateFold (m : HModule) (bytes : List (BitVec 8)) (expect : BitVec 16) (n : Nat) : HEnv :=
  outN 1 (fun _ => none) m (feedInputs bytes expect) (initModState 1 (fun _ => none) m) n

def demoBytes : List (BitVec 8) := [0x12#8, 0x34#8, 0x56#8, 0x78#8, 0x9A#8, 0xBC#8, 0xDE#8]

#guard (simulateFold sum16Checker demoBytes 0#16 20).bvs 16 "acc_out" = demoBytes.foldl sum16 0#16
#guard (simulateFold mixChecker demoBytes 0#16 20).bvs 16 "acc_out" = demoBytes.foldl mix 0x811C#16
#guard (simulateFold mixChecker demoBytes (demoBytes.foldl mix 0x811C#16) 20).bits "ok" = true
#guard (simulateFold mixChecker demoBytes 0x1234#16 20).bits "ok" = false

/-! ## The modules pass the static checker -/

def accepted (m : HModule) : Bool :=
  match Check.checkModule m with
  | .ok _ => true
  | .error _ => false

#guard accepted manchesterTx8
#guard accepted sum16Checker
#guard accepted mixChecker

end LambdaHDL.Examples.StreamingExamples
