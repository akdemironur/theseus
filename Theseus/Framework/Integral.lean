import Theseus.Logic.Scalar

/-! Interpret the modeled integer ABI using mathematical integers.
The range used for an arithmetic operation is separate from the
conversion on its result. -/
namespace Theseus.Framework.Integral

inductive Width where
  | i32
  | u32
  | i64
  | u64

def Width.type : Width → Ty
  | .i32 => .int
  | .u32 => .uint
  | .i64 => .long
  | .u64 => .ulong

def Width.image : Width → Int → Int
  | .i32, x => (x + 2147483648) % 4294967296 - 2147483648
  | .u32, x => x % 4294967296
  | .i64, x => (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808
  | .u64, x => x % 18446744073709551616

def Width.Representable : Width → Int → Prop
  | .i32, x => Logic.Fits x
  | .u32, x => 0 ≤ x ∧ x < 4294967296
  | .i64, x => -9223372036854775808 ≤ x ∧ x < 9223372036854775808
  | .u64, x => 0 ≤ x ∧ x < 18446744073709551616

def Width.Safe : Width → Int → Prop
  | .i32, x => Logic.Fits x
  | .i64, x => -9223372036854775808 ≤ x ∧ x < 9223372036854775808
  | _, _ => True

def Width.result : Width → Int → Int
  | .u32, x => x % 4294967296
  | .u64, x => x % 18446744073709551616
  | _, x => x

theorem Width.inRange (w : Width) (x : Int) : w.Representable (w.image x) := by
  cases w <;> simp only [Representable,image,Logic.Fits] <;> omega

theorem Width.id_iff (w : Width) {x : Int} : w.image x = x ↔ w.Representable x := by
  cases w <;> simp only [Representable,image,Logic.Fits] <;> constructor <;> intro <;> omega

theorem Width.conversion (w : Width) (x : Int) :
    convert w.type x = .num (w.image x) := by
  cases w with
  | u32 | u64 => rfl
  | i32 =>
    change (if decide (x % 4294967296 ≥ 2147483648) = true then
      Value.num (x % 4294967296 - 4294967296) else .num (x % 4294967296)) =
        Value.num ((x + 2147483648) % 4294967296 - 2147483648)
    simp only [decide_eq_true_eq]
    split <;> congr 1 <;> omega
  | i64 =>
    change (if decide (x % 18446744073709551616 ≥ 9223372036854775808) = true then
      Value.num (x % 18446744073709551616 - 18446744073709551616) else
      .num (x % 18446744073709551616)) =
      Value.num ((x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808)
    simp only [decide_eq_true_eq]
    split <;> congr 1 <;> omega

theorem Width.arithmetic_ok (w : Width) {x : Int} (range : w.Safe x) :
    arithmetic w.type x = .ok (.num (w.result x)) := by
  cases w with
  | u32 | u64 => rfl
  | i32 => exact Logic.arithmetic_int range
  | i64 =>
    have fit : Width.Representable .i64 x := range
    have lower : ¬x < -9223372036854775808 := Int.not_lt.mpr range.1
    have upper : ¬x ≥ 9223372036854775808 := Int.not_le.mpr range.2
    change (if (decide (x < -9223372036854775808) ||
                decide (x ≥ 9223372036854775808)) = true then
      Except.error (Fault.ub "signed integer overflow") else
      Except.ok (convert Width.i64.type x)) = _
    simp only [lower,upper,decide_false,Bool.or_self,Bool.false_eq_true,↓reduceIte,
      Width.conversion,(Width.id_iff .i64).mpr fit]
    rfl

theorem Width.overflow (w : Width) {x : Int} (outside : ¬w.Safe x) :
    arithmetic w.type x = .error (.ub "signed integer overflow") := by
  have bad : (w.type.signed &&
      (decide (x < -(w.type.modulus / 2)) || decide (x ≥ w.type.modulus / 2))) = true := by
    cases w with
    | u32 | u64 => exact False.elim (outside trivial)
    | i32 =>
      change (decide (x < -2147483648) || decide (x ≥ 2147483648)) = true
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      simp only [Safe,Logic.Fits] at outside
      omega
    | i64 =>
      change (decide (x < -9223372036854775808) || decide (x ≥ 9223372036854775808)) = true
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      simp only [Safe] at outside
      omega
  simp [arithmetic,bad]

def Width.modulus : Width → Int
  | .i32 | .u32 => 4294967296
  | .i64 | .u64 => 18446744073709551616

theorem Width.modeled (w : Width) : w.modulus = w.type.modulus := by
  cases w <;> rfl

/-- Distinguish the range of the claimed result from the congruence
required of every successful integral conversion. -/
theorem Width.exact (w : Width) {x y : Int} :
    w.image x = y ↔ w.Representable y ∧ x % w.modulus = y % w.modulus := by
  cases w <;> simp only [image,Representable,modulus,Logic.Fits] <;>
    constructor <;> intro <;> omega

theorem Width.prove (w : Width) {x y : Int}
    (range : w.Representable y) (congruent : x % w.modulus = y % w.modulus) :
    w.image x = y :=
  (w.exact).mpr ⟨range,congruent⟩

theorem Width.integralCast {p : Program} {i : Info} {e : Expr} {m out : Memory}
    {n : Int} (w : Width) (target : i.ty = w.type)
    (expr : Logic.Eval p e m (.num n) out) :
    Logic.Eval p (.cast i "IntegralCast" e) m (.num (w.image n)) out := by
  refine expr.cast (by decide) ?_
  rw [target]
  change Except.ok (convert w.type n) = _
  rw [conversion]

theorem Width.unchanged {p : Program} {i : Info} {e : Expr} {m out : Memory}
    {n : Int} (w : Width) (target : i.ty = w.type)
    (expr : Logic.Eval p e m (.num n) out) (range : w.Representable n) :
    Logic.Eval p (.cast i "IntegralCast" e) m (.num n) out := by
  have converted := integralCast w target expr
  rw [(id_iff w).mpr range] at converted
  exact converted

theorem toBool {p : Program} {i : Info} {e : Expr} {m out : Memory} {n : Int}
    (expr : Logic.Eval p e m (.num n) out) :
    Logic.Eval p (.cast i "IntegralToBoolean" e) m (.num (if n = 0 then 0 else 1)) out := by
  refine expr.cast (by decide) ?_
  change Except.ok (boolean (n != 0)) = _
  by_cases h : n = 0 <;> simp [boolean,h]

end Theseus.Framework.Integral
