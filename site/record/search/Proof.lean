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

private theorem half_fits {n : Int} (lo : 0 ≤ n) (hi : n ≤ 2147483647) :
    integerOp .int "/" n 2 = .ok (.num (n / 2)) := by
  change (arithmetic .int (n.tdiv 2) >>= fun q => pure q : Checked Value) = _
  rw [Int.tdiv_eq_ediv_of_nonneg lo, Logic.arithmetic_int (by unfold Logic.Fits; omega)]
  rfl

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
  have argc : (searchArgs c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (window c.xs key) (Window.mk 0 c.xs.length 0)
  · exact ⟨Nat.zero_le _, found, Nat.le_refl _⟩
  · intro w _
    cpp_scalar_run
    change (w.lo : Int) < w.hi ↔ 0 < w.hi - w.lo
    omega
  · intro w within positive
    rcases within with ⟨lower, upper, endBound⟩
    change 0 < w.hi - w.lo at positive
    let mid := w.lo + (w.hi - w.lo) / 2
    have left : w.lo ≤ mid := by unfold mid; omega
    have right : mid < w.hi := by unfold mid; omega
    have validIndex : mid < c.xs.length := by omega
    have half := half_fits (n := (w.hi : Int) - w.lo) (by omega) (by omega)
    have exactMid : (w.lo : Int) + ((w.hi : Int) - w.lo) / 2 = mid := by
      unfold mid
      omega
    have cut := before_answer (key := key) valid.2 validIndex
    cpp_scalar_run
    rw [exactMid]
    have read := List.getElem?_eq_getElem validIndex
    cpp_scalar_if (mid < objective c.xs key)
    case positive smaller =>
      refine ⟨⟨mid + 1, w.hi, mid⟩, ⟨smaller, upper, endBound⟩, ?_, ?_, rfl⟩
      · change w.hi - (mid + 1) < w.hi - w.lo
        omega
      · rfl
    case negative onRight =>
      have progress : objective c.xs key ≤ mid ∧ mid - w.lo < w.hi - w.lo := by omega
      exact ⟨⟨w.lo, mid, mid⟩, ⟨lower, progress.1, Nat.le_of_lt validIndex⟩,
        progress.2, rfl, rfl⟩
  · intro w within done
    rcases within with ⟨lower, upper, _⟩
    change w.hi - w.lo = 0 at done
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
