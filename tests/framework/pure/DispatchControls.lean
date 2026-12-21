import Theseus.Framework.DispatchMode

/-! Each failing attempt runs on a real proposition. No recovery lemma
is installed globally and no unsuccessful branch supplies evidence. -/
namespace Theseus.Tests.DispatchControls
open Framework.Dispatch Framework.Integral Logic Logic.Indexed

theorem isolated (x : Nat) (given : x < 10) : x < 10 ∧ x+1 ≤ 10 := by
  constructor
  · fail_if_success cpp_pure []
    guard_target = x < 10
    cpp_pure [given]
  · guard_target = x+1 ≤ 10
    cpp_pure [given]

theorem ambient (x : Nat) : x ≤ x + 1 := Nat.le_succ _

theorem noGlobal (x : Nat) : x ≤ x + 1 := by
  fail_if_success cpp_pure [ambient]
  cpp_pure []

abbrev wrong : HAdd Nat Nat Nat := ⟨fun x _ => x⟩

theorem changedOperator (x : Nat) : @HAdd.hAdd Nat Nat Nat wrong x 1 = x := by
  fail_if_success cpp_pure []
  rfl

theorem noEffects (m : Memory) (v : Value) : m.load v = m.load v := by
  fail_if_success cpp_pure []
  rfl

theorem omittedIndex (cells : Std.TreeMap Nat Value) (i j : Nat) (v d : Value)
    (ne : i ≠ j) : (cells.insert i v).getD j d = cells.getD j d := by
  fail_if_success cpp_pure []
  cpp_pure [ne]

theorem wrongIndex (cells : Std.TreeMap Nat Value) (i : Nat) (one : Value) :
    (cells.insert i one).getD i (.num 0) = one := by
  fail_if_success have : (cells.insert i one).getD i (.num 0) = cells.getD i (.num 0) := by cpp_pure []
  cpp_pure []

theorem capacity (h : Nat) : integerOp .int "%" h 0 =
    .error (.ub "division or remainder by zero") := by
  fail_if_success have : ((h+1)%0 + h)%0 = (h+(h+1))%0 := by cpp_pure []
  rfl

theorem wrongWrap : (2+5)%3 ≠ if 2+5 < 3 then 2+5 else 2+5-3 := by
  fail_if_success have : (2+5)%3 = if 2+5 < 3 then 2+5 else 2+5-3 := by cpp_pure []
  decide

theorem falseBound : ¬Fits 2147483648 := by
  fail_if_success have : Fits 2147483648 := by cpp_pure []
  unfold Fits
  decide

theorem wrongSignedCast :
    Width.i32.image (Width.u64.result (Width.u64.image 2147483647 -
      Width.u64.image (-1))) ≠ 2147483647 - (-1) := by
  fail_if_success have : Width.i32.image (Width.u64.result (Width.u64.image 2147483647 -
      Width.u64.image (-1))) = 2147483647 - (-1) := by cpp_pure []
  decide

theorem overflow : ¬Fits ((65536 : Int)*65537/2) := by
  fail_if_success have : Fits ((65536 : Int)*65537/2) := by cpp_pure []
  unfold Fits
  decide

theorem cycled : ¬ ordered [.linear,.product,.linear] := by unfold ordered; decide

theorem oversized (x : Nat) :
    x+x+x+x+x+x+x+x+x+x+x+x = x+x+x+x+x+x+x+x+x+x+x+x := by
  fail_if_success cpp_pure []
  rfl

end Theseus.Tests.DispatchControls
