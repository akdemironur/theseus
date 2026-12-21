import Theseus.Framework.ScalarCall
import Program

namespace Demo.CountEqual
open Theseus Framework Framework.Buffer.Scalar Logic

def selected := cpp_select% (definition program "_Z11count_equalPKiii")

def layout : Layout Int := layoutOf selected fun a size key =>
  [.ptr a, .int size, .int key]

def allowed (xs : List Int) (_ : Int) : Prop := xs.length ≤ 2147483647

abbrev spec :=
  Contract program "_Z11count_equalPKiii" layout allowed (fun _ => 5)
    (fun xs key => xs.count key)

def countLoop (key : Int) (xs : List Int) : Loop Nat where
  valid i := i ≤ xs.length
  slots _ := 5
  locals i := [(xs.take i).count key, i, key, xs.length]
  rank i := xs.length - i

theorem advanceCount (xs : List Int) (key : Int) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).count key =
      (xs.take i).count key + if xs[i] = key then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.count_append]
  simp [List.count_cons]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem correct : spec := by
  cpp_scalar_enter selected
  intro c key valid room
  unfold allowed at valid
  have bound : c.xs.count key ≤ c.xs.length := List.count_le_length
  have arity : (layout c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (countLoop key c.xs) 0
  all_goals simp only [countLoop]
  · exact Nat.zero_le _
  · intro i inside
    cpp_scalar_run
  · intro i inside progress
    have lt : i < c.xs.length := by omega
    have small : (c.xs.take i).count key ≤ i :=
      Nat.le_trans List.count_le_length (by rw [List.length_take]; omega)
    have hit : c.xs[i]? = some c.xs[i] := List.getElem?_eq_getElem lt
    cpp_scalar_run
    cpp_scalar_if (c.xs[i] = key)
    case positive | negative =>
      refine ⟨i+1, by omega, by omega, ?_, rfl⟩
      rw [advanceCount _ _ lt]
      split <;> first | contradiction | rfl
  · intro i inside done
    have eq : i = c.xs.length := by omega
    cpp_scalar_run
    rw [eq,List.take_length]

#print axioms correct
end Demo.CountEqual
