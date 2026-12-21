import Theseus.Framework.ScalarCall
import FirstProgram

/-! The pointer is second, and two independent scalars surround the
    range. Signed addition is only specified when its result fits. -/
namespace First
open Theseus Framework Framework.Buffer.Scalar Logic

structure Params where
  fallback : Int
  delta : Int

def selected := cpp_select% (definition program "_Z10first_plusiPKiii")

def layout : Layout Params := layoutOf selected fun a n x =>
  [.int x.fallback, .ptr a, .int n, .int x.delta]

def answer (xs : List Int) (x : Params) : Int := xs.headD x.fallback + x.delta

def allowed (xs : List Int) (x : Params) : Prop :=
  xs.length ≤ 2147483647 ∧ Fits (answer xs x)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem correct : Contract program "_Z10first_plusiPKiii" layout allowed (fun _ => 5) answer := by
  cpp_scalar_enter selected
  intro c x valid room
  obtain ⟨size,safe⟩ := valid
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_if (0 < c.xs.length)
  all_goals
    first
    | have empty : c.xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [answer,empty] at safe ⊢ <;> assumption
    | have pos : 0 < c.xs.length := by omega
      have head : c.xs.headD x.fallback = c.xs[0] := by
        simp [List.head?_eq_getElem?,List.getElem?_eq_getElem pos]
      simp only [answer,head] at safe ⊢ <;> assumption

#print axioms correct
end First
