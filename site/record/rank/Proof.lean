import Spec
import Theseus.SDK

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

private structure Scan where
  i : Nat
  count : Nat
  value : Int

private def scan (xs : List Int) (key : Int) : Scalar.Loop Scan where
  valid w := w.i ≤ xs.length ∧ w.count = min w.i (objective xs key)
  locals w := [w.value, w.count, w.i]
  slots _ := privateSlots
  rank w := xs.length - w.i

private theorem search_correct :
    Scalar.Contract program symbol searchArgs allowed (fun _ => privateSlots)
      (fun xs key => objective xs key) := by
  cpp_scalar_enter searchFn
  intro c key valid room
  have bounded := valid.1
  have found : objective c.xs key ≤ c.xs.length := List.findIdx_le_length
  unfold privateSlots at room
  have argc : (searchArgs c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (scan c.xs key) (Scan.mk 0 0 0)
  · exact ⟨Nat.zero_le _, by simp⟩
  · intro w _
    cpp_scalar_run
    change (w.i : Int) < c.xs.length ↔ 0 < c.xs.length - w.i
    omega
  · intro w within positive
    rcases within with ⟨limit, count⟩
    change 0 < c.xs.length - w.i at positive
    have validIndex : w.i < c.xs.length := by omega
    have cut := before_answer (key := key) valid.2 validIndex
    have read := List.getElem?_eq_getElem validIndex
    cpp_scalar_run
    cpp_scalar_if (w.i < objective c.xs key)
    case positive smaller =>
      exact ⟨⟨w.i + 1, w.count + 1, c.xs[w.i]⟩,
        by simp only [scan]; omega, by simp only [scan]; omega, rfl, rfl⟩
    case negative atOrAfter =>
      exact ⟨⟨w.i + 1, w.count, c.xs[w.i]⟩,
        by simp only [scan]; omega, by simp only [scan]; omega, rfl, rfl⟩
  · intro w within done
    rcases within with ⟨limit, count⟩
    change c.xs.length - w.i = 0 at done
    cpp_scalar_run

theorem result : Claim program := by
  refine ⟨⟨[], 0, Nat.zero_le _, .nil⟩, ?_, ?_⟩
  · intro xs key _
    refine ⟨Scalar.Witness.caller xs, Scalar.Witness.base,
      [.num key, .num xs.length, .ptr Scalar.Witness.base],
      rfl, ?_, Scalar.Witness.live xs, ?_, rfl⟩
    · exact (by decide : 1 < 2)
    · exact (by decide : 2 + 6 ≤ 2^31)
  · intro m a xs key i k vs order stack valid ready
    rcases ready with ⟨runtime, within, data, room, args⟩
    let view : Scalar.View := ⟨m, a, xs, runtime, within, by
      intro j x h
      obtain ⟨b, nz, cell, bound, ty, phase, val, shape⟩ := data j x h
      exact ⟨b, b.generation, ⟨nz, cell, bound, ty, rfl, phase, val, trivial, runtime⟩, shape⟩⟩
    obtain ⟨fits, out, frame, path⟩ := search_correct view key valid room i k vs order stack args
    refine ⟨fits.1, fits.2, out, ⟨rfl, frame.scopes, fun j h => (frame.same j h).symm⟩,
      ⟨frame.size, ?_⟩, ?_⟩
    · intro j first last
      simpa using frame.cover j first last
    · exact path.sound

end App
