import Spec
import Theseus.SDK
import Theseus.Framework.Inspect

namespace App
open Theseus Theseus.Framework Theseus.Framework.Buffer

private theorem before_answer {xs : List Int} {key : Int} (sorted : xs.Pairwise (· ≤ ·))
    {i : Nat} (ok : i < xs.length) : xs[i] < key ↔ i < objective xs key := by
  unfold objective
  constructor
  · intro below
    apply List.lt_findIdx_of_not ok
    intro j le
    have earlier : xs[j] ≤ xs[i] := by
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact Int.le_refl _
      · exact List.pairwise_iff_getElem.mp sorted j i (by omega) ok lt
    simpa using Int.lt_of_le_of_lt earlier below
  · intro lt
    simpa using List.not_of_lt_findIdx lt

private def searchFn : Definition program := cpp_select% (Framework.definition program symbol)

private def searchArgs : Scalar.Layout Int :=
  Scalar.layoutOf searchFn (fun data n key => [.ptr data, .int n, .int key])

private structure Window where
  lo : Nat
  hi : Nat
  mid : Int

private def window (xs : List Int) (key : Int) : Scalar.Loop Window where
  valid w := w.lo ≤ objective xs key ∧ objective xs key ≤ w.hi ∧ w.hi ≤ xs.length
  locals w := [w.mid, w.hi, w.lo]
  slots _ := privateSlots
  rank w := w.hi - w.lo

private theorem search_correct :
    Scalar.Contract program symbol searchArgs allowed (fun _ => privateSlots)
      (fun xs key => objective xs key) := by
  cpp_scalar_enter searchFn
  intro c key valid room
  have bounded := valid.1
  have found : objective c.xs key ≤ c.xs.length := List.findIdx_le_length
  unfold privateSlots at room
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (window c.xs key) (Window.mk 0 c.xs.length 0)
  · exact ⟨Nat.zero_le _, found, Nat.le_refl _⟩
  · rfl
  · rfl
  · intro w _
    cpp_scalar_run
  · intro w within positive
    cpp_inspect -- @6 before
  · intro w within done
    cpp_inspect -- @12 before

theorem result : Claim program := by
  cpp_inspect

end App
