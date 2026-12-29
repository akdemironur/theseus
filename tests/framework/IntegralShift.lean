import Proof
import ShiftOrder
import Theseus.Interface.Execution

namespace ShiftTest
open Theseus Theseus.Logic Theseus.Logic.Source Theseus.Framework.Integral

-- Division truncates toward zero. A signed right shift rounds down.
theorem rightNegative : integerOp .int ">>" (-3) 1 = .ok (.num (-2)) :=
  Width.shiftRight .i32 (by unfold Width.Representable Fits; decide) (by decide) (by decide)
example : integerOp .long ">>" (-9223372036854775808) 63 = .ok (.num (-1)) :=
  Width.shiftRight .i64 (by unfold Width.Representable; decide) (by decide) (by decide)
example : integerOp .uint ">>" 4294967295 31 = .ok (.num 1) :=
  Width.shiftRight .u32 (by unfold Width.Representable; decide) (by decide) (by decide)
example : integerOp .ulong ">>" 18446744073709551615 0 = .ok (.num 18446744073709551615) :=
  Width.shiftRight .u64 (by unfold Width.Representable; decide) (by decide) (by decide)
theorem rightRejectTruncation : integerOp .long ">>" (-9) 2 ≠ .ok (.num (-2)) := by
  intro h
  have bounds := (Width.shiftRight_exact .i64 (x := -9) (n := 2)
    (by unfold Width.Representable; decide) (by decide) (by decide)).mp h
  have : ¬ ((-2 : Int) * 2 ^ (2 : Nat) ≤ -9) := by decide
  exact this bounds.1

-- C++20 left shift wraps even for signed inputs. Ordinary addition
-- and multiplication still need their own arithmetic overflow checks.
theorem leftSigned : integerOp .int "<<" 1 31 = .ok (.num (-2147483648)) :=
  Width.shiftLeft .i32 (by decide) (by decide)
example : integerOp .long "<<" (-2) 63 = .ok (.num 0) :=
  Width.shiftLeft .i64 (by decide) (by decide)
example : integerOp .uint "<<" 3 31 = .ok (.num 2147483648) :=
  Width.shiftLeft .u32 (by decide) (by decide)
example : integerOp .ulong "<<" 1 63 = .ok (.num 9223372036854775808) :=
  Width.shiftLeft .u64 (by decide) (by decide)
theorem leftRejectOutOfRange : integerOp .int "<<" 1 31 ≠ .ok (.num 2147483648) := by
  intro h
  have bounds := (Width.shiftLeft_exact .i32 (x := 1) (n := 31)
    (by decide) (by decide)).mp h
  have : Fits 2147483648 := bounds.1
  unfold Fits at this
  omega

-- Neither direction masks the count. Check the sign boundary and the
-- first invalid count at both widths.
example (x : Int) : integerOp .int ">>" x (-1) = .error (.ub "invalid shift count") :=
  Width.shiftInvalid .i32 (.inr rfl) (.inl (by decide))
example (x : Int) : integerOp .uint "<<" x 32 = .error (.ub "invalid shift count") :=
  Width.shiftInvalid .u32 (.inl rfl) (.inr (by decide))
example (x : Int) : integerOp .long ">>" x 64 = .error (.ub "invalid shift count") :=
  Width.shiftInvalid .i64 (.inr rfl) (.inr (by decide))
example (x : Int) : integerOp .ulong "<<" x (-1) = .error (.ub "invalid shift count") :=
  Width.shiftInvalid .u64 (.inl rfl) (.inl (by decide))

private def input : Info := ⟨.int, .prvalue, "input"⟩
private def count : Info := ⟨.long, .prvalue, "count"⟩

-- In a mixed-width shift the left operand controls the width.
theorem mixedWidth (p : Program) (Γ : Context) :
    Reads p Γ (.binary input "<<" (.lit input 1) (.lit count 31)) (-2147483648) :=
  Reads.shl .i32 (x := 1) (n := 31) rfl (Reads.lit rfl) (Reads.lit rfl) (by decide) (by decide)
theorem invalidCount (p : Program) (m : Memory) (k : Code) (vs : Stack) :
    To p (.live (.eval (.binary input ">>" (.lit input 1) (.lit count 32)) :: k) vs m)
      (.final (.fault (.ub "input: invalid shift count"))) :=
  Eval.shiftInvalid (i := input) (op := ">>") .i32 rfl (.inr rfl) (x := 1) (n := 32)
    Eval.lit Eval.lit (.inr (by decide)) k vs

-- The two imported updates would respectively yield 8 and 0 if the
-- count were read too early. Require all modeled executions to agree.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem ordered :
    Rounding.Returns calls "_Z2upi" 2 16 ∧ Rounding.Returns calls "_Z4downi" 2 1 := by
  constructor <;> apply To.sound <;>
    apply Interface.closes_sound (arity := 1) (fuel := 64) <;> decide +kernel

theorem rejectEarlyCounts :
    ¬ Rounding.Returns calls "_Z2upi" 2 8 ∧ ¬ Rounding.Returns calls "_Z4downi" 2 0 := by
  exact ⟨fun wrong => (by decide : 16 ≠ 8) (ordered.1.unique wrong),
         fun wrong => (by decide : 1 ≠ 0) (ordered.2.unique wrong)⟩

theorem rounding : Rounding.Claim Rounding.program := Rounding.result
theorem rejectOriginal : ¬ Rounding.Returns Rounding.program Rounding.original 33023
    (Rounding.nearest 33023) :=
  ((Rounding.exactFailures _).mpr ⟨0,rfl⟩).2
theorem correctedFirst : Rounding.Returns Rounding.program Rounding.fixed 33023 130 :=
  Rounding.correctedExact 33023 (by decide)

#print axioms Width.shiftLeft_exact
#print axioms Width.shiftRight_exact
#print axioms Eval.shiftInvalid
#print axioms Eval.shiftOrdered
#print axioms ordered
#print axioms Rounding.result

end ShiftTest
