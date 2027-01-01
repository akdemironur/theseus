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

private theorem within_size {x y : Int} {P : Prop} [Decidable P] {t : Ty}
    (eq : x ≤ y ↔ P) :
    integerOp t "<=" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (decide (x ≤ y))) = _
  simp [eq]

private def searchFn : Definition program := cpp_select% (Framework.definition program symbol)

private def searchArgs : Scalar.Layout Int :=
  Scalar.layoutOf searchFn (fun data n key => [.ptr data, .int n, .int key])

private structure Stride where
  base : Nat
  step : Nat
  probe : Int

-- A successful jump closes the distance to the answer. A rejected jump
-- decreases step. When the last unit jump fails, base is the answer.
private def stride (xs : List Int) (key : Int) : Scalar.Loop Stride where
  valid w := w.base ≤ objective xs key ∧ w.step ≤ xs.length ∧
    (w.step = 0 → w.base = objective xs key)
  locals w := [w.probe, w.step, w.base]
  slots _ := privateSlots
  rank w := w.step + (objective xs key - w.base)

set_option maxHeartbeats 4000000 in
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
  cpp_scalar_loop (stride c.xs key) (Stride.mk 0 c.xs.length 0)
  · exact ⟨Nat.zero_le _, Nat.le_refl _, by dsimp; omega⟩
  · intro w inv
    rcases inv with ⟨lower, size, final⟩
    cpp_scalar_run
    case t => exact .bool
    change (w.step : Int) > 0 ↔ 0 < w.step + (objective c.xs key - w.base)
    omega
  · intro w inv positive
    rcases inv with ⟨lower, size, final⟩
    change 0 < w.step + (objective c.xs key - w.base) at positive
    have advancing : 0 < w.step := by omega
    have half := half_fits (n := w.step) (by omega) (by omega)
    have exactHalf : (w.step : Int) / 2 = ↑(w.step / 2) := by omega
    cpp_scalar_run
    cpp_scalar_if (w.base + w.step ≤ c.xs.length)
    case guard => apply within_size; omega
    case positive within =>
      let probe := w.base + w.step - 1
      have inside : probe < c.xs.length := by unfold probe; omega
      have exactProbe : (w.base : Int) + w.step - 1 = probe := by unfold probe; omega
      have cut := before_answer (key := key) valid.2 inside
      have read := List.getElem?_eq_getElem inside
      rw [exactProbe]
      cpp_scalar_if (probe < objective c.xs key)
      case positive below =>
        refine ⟨⟨w.base + w.step, w.step, probe⟩, ?_, ?_, ?_, rfl⟩
        · simp only [stride]; unfold probe at below; omega
        · simp only [stride]; unfold probe at below; omega
        · rw [← Int.natCast_add]; rfl
      case negative high =>
        refine ⟨⟨w.base, w.step / 2, probe⟩, ?_, ?_, ?_, rfl⟩
        · simp only [stride]; unfold probe at high; omega
        · simp only [stride]; omega
        · rw [exactHalf]; rfl
    case negative beyond =>
      refine ⟨⟨w.base, w.step / 2, w.probe⟩, ?_, ?_, ?_, rfl⟩
      · simp only [stride]; omega
      · simp only [stride]; omega
      · rw [exactHalf]; rfl
  · intro w inv done
    rcases inv with ⟨lower, size, final⟩
    change w.step + (objective c.xs key - w.base) = 0 at done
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
