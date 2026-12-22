import Spec

open Theseus Theseus.Logic Theseus.Framework
namespace App

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- The Boolean expression computes remainders. The claim counts days. -/
private def rule (y : Int) : Bool :=
  (!(y % 4 != 0)) && ((y % 100 != 0) || (!(y % 400 != 0)))

private theorem arithmetic (y : Int) : rule y = leap y := by
  apply Bool.eq_iff_iff.mpr
  simp [rule, leap]
  unfold D
  have century : y % 100 = 0 → y % 4 = 0 := fun h =>
    Int.emod_eq_zero_of_dvd (Int.dvd_trans (by decide : (4 : Int) ∣ 100)
      (Int.dvd_of_emod_eq_zero h))
  have cycle : y % 400 = 0 → y % 100 = 0 := fun h =>
    Int.emod_eq_zero_of_dvd (Int.dvd_trans (by decide : (100 : Int) ∣ 400)
      (Int.dvd_of_emod_eq_zero h))
  omega

section Rules
variable {p : Program} {m : Memory} {i : Info} {l r : Expr} {a b : Bool}

private theorem negate (ev : Eval p l m (boolean a) m) :
    Eval p (.unary i "!" false l) m (boolean (!a)) m := by
  intro k vs
  refine To.step (u := .live (.eval l :: .unary i "!" false :: k) vs m) rfl rfl ?_
  refine (ev _ _).trans ?_
  cases a <;> exact Segment.one rfl rfl

private theorem andThen
    (plan : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary i "&&" l r) :: k) vs m) =
      [.live (.eval l :: .choose i [.eval r] [.push (.num 0)] :: k) vs m])
    (le : Eval p l m (boolean a) m) (re : Eval p r m (boolean b) m) :
    Eval p (.binary i "&&" l r) m (boolean (a && b)) m := by
  intro k vs
  refine To.step (plan k vs) rfl ((le _ _).trans ?_)
  cases a
  · refine To.step (u := .live (.push (.num 0) :: k) vs m) rfl rfl ?_
    exact Segment.one rfl rfl
  · exact To.step (u := .live (.eval r :: k) vs m) rfl rfl (re k vs)

private theorem orElse
    (plan : ∀ k vs, CoreLife.outgoing p (.live (.eval (.binary i "||" l r) :: k) vs m) =
      [.live (.eval l :: .choose i [.push (.num 1)] [.eval r] :: k) vs m])
    (le : Eval p l m (boolean a) m) (re : Eval p r m (boolean b) m) :
    Eval p (.binary i "||" l r) m (boolean (a || b)) m := by
  intro k vs
  refine To.step (plan k vs) rfl ((le _ _).trans ?_)
  cases a
  · exact To.step (u := .live (.eval r :: k) vs m) rfl rfl (re k vs)
  · refine To.step (u := .live (.push (.num 1) :: k) vs m) rfl rfl ?_
    exact Segment.one rfl rfl

private theorem remInt {y d : Int} (pos : 0 ≤ y) (safe : Fits (y / d)) (nz : d ≠ 0) :
    binaryOp m .int "%" (.num y) (.num d) = .ok (m, .num (y % d)) := by
  have fit := arithmetic_int safe
  have notZero : (d == 0) = false := by simp [nz]
  simp [binaryOp,isAssign,binaryValue,integerOp,notZero,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Int.tdiv_eq_ediv_of_nonneg pos,Int.tmod_eq_emod_of_nonneg pos,fit]
end Rules

theorem checked : Provider program target := by
  refine Unary.implement (ret := .bool) rfl rfl (by decide) ?_
  intro y _ valid m addr param read
  obtain ⟨lo, hi⟩ := valid
  rw [← arithmetic]
  unfold rule
  refine andThen (fun _ _ => rfl) (negate ?_) (orElse (fun _ _ => rfl) ?_ (negate ?_))
  · refine Eval.cast (v := .num (y % 4)) ?_ (by decide) rfl
    refine Eval.binary (x := y) (y := 4) ?_ ?_ rfl rfl rfl ?_
    · exact Eval.cast (Eval.var param) (by decide) read
    · exact Eval.lit (n := 4)
    · exact remInt (by omega) (by unfold Fits; omega) (by decide)
  · refine Eval.cast (v := .num (y % 100)) ?_ (by decide) rfl
    refine Eval.binary (x := y) (y := 100) ?_ ?_ rfl rfl rfl ?_
    · exact Eval.cast (Eval.var param) (by decide) read
    · exact Eval.lit (n := 100)
    · exact remInt (by omega) (by unfold Fits; omega) (by decide)
  · refine Eval.cast (v := .num (y % 400)) ?_ (by decide) rfl
    refine Eval.binary (x := y) (y := 400) ?_ ?_ rfl rfl rfl ?_
    · exact Eval.cast (Eval.var param) (by decide) read
    · exact Eval.lit (n := 400)
    · exact remInt (by omega) (by unfold Fits; omega) (by decide)

/-- Two concrete invocations, with room in a fresh runtime memory. -/
theorem illustrate (i : Info) (k : Code) (vs : Stack) :
    (∃ m, Unary.Preserves {} m 1 ∧
      To program (.live (.invoke i target [0] :: k) (.num 1900 :: vs) {})
        (.live k (boolean false :: vs) m)) ∧
    (∃ m, Unary.Preserves {} m 1 ∧
      To program (.live (.invoke i target [0] :: k) (.num 2000 :: vs) {})
        (.live k (boolean true :: vs) m)) :=
  ⟨checked 1900 (by unfold Fits; decide) (by decide) {} rfl (by decide) (by decide) i k vs,
   checked 2000 (by unfold Fits; decide) (by decide) {} rfl (by decide) (by decide) i k vs⟩

end App
