import Spec
import Theseus.Framework.Inspect
import Theseus.Framework.ScalarCall
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

def selected := cpp_select% (definition program symbol)
def layout : Layout Int := layoutOf selected fun a n key => [.ptr a, .int n, .int key]

theorem partition (key : Int) (xs : List Int) (sorted : xs.Pairwise (· ≤ ·))
    (i : Nat) (inside : i < xs.length) :
    xs[i] < key ↔ i < objective xs key := by
  unfold objective
  rw [List.lt_findIdx_iff]
  constructor
  · intro small
    refine ⟨inside, ?_⟩
    intro j h
    have le : xs[j] ≤ xs[i] := by
      rcases Nat.eq_or_lt_of_le h with rfl | lt
      · exact Int.le_refl _
      · exact List.pairwise_iff_getElem.mp sorted j i (by omega) inside lt
    simp only [decide_eq_false_iff_not]
    omega
  · rintro ⟨_, h⟩
    have miss := h i (Nat.le_refl _)
    simp only [decide_eq_false_iff_not] at miss
    omega

structure Window where
  lo : Nat
  hi : Nat
  mid : Nat

def searchLoop (key : Int) (xs : List Int) : Loop Window where
  valid w := w.lo ≤ objective xs key ∧ objective xs key ≤ w.hi ∧ w.hi ≤ xs.length
  slots _ := 6
  locals w := [w.mid, w.hi, w.lo, key, xs.length]
  rank w := w.hi - w.lo

theorem half {lo hi : Nat} (ordered : lo ≤ hi) (fits : hi ≤ 2147483647) :
    integerOp .int "/" (↑hi - ↑lo) 2 = .ok (.num ↑((hi-lo)/2)) := by
  have eq : (↑hi - ↑lo : Int).tdiv 2 = ↑((hi-lo)/2) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv, Int.ofNat_sub ordered]
    rfl
  have safe : Fits (↑((hi-lo)/2 : Nat) : Int) := by unfold Fits; omega
  simp only [integerOp, show ((2:Int) == 0) = false by rfl, Bool.false_eq_true,
    ite_false, eq, arithmetic_int safe]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem search : Contract program symbol layout allowed (fun _ => 6)
    (fun xs key => objective xs key) := by
  cpp_scalar_enter selected
  intro c key valid room
  obtain ⟨fits,sorted⟩ := valid
  have bound : objective c.xs key ≤ c.xs.length := List.findIdx_le_length
  have arity : (layout c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (searchLoop key c.xs) ⟨0, c.xs.length, 0⟩
  all_goals simp only [searchLoop]
  · exact ⟨Nat.zero_le _,bound,Nat.le_refl _⟩
  · intro w valid
    cpp_scalar_run
  · intro w valid progress
    let m := w.lo + (w.hi - w.lo)/2
    have left : w.lo ≤ m := by unfold m; omega
    have right : m < w.hi := by unfold m; omega
    have inside : m < c.xs.length := by omega
    cpp_inspect -- @7 before
    have pos := partition key c.xs sorted m inside
    have hit : c.xs[m]? = some c.xs[m] := List.getElem?_eq_getElem inside
    repeat' first | apply half | cpp_scalar_step
    cpp_scalar_if (c.xs[m] < key)
    case positive =>
      cpp_inspect -- @8 before
      exact ⟨⟨m+1,w.hi,m⟩, by dsimp; omega, by dsimp; omega, rfl,rfl⟩
    case negative =>
      cpp_inspect -- @10 before
      exact ⟨⟨w.lo,m,m⟩, by dsimp; omega, by dsimp; omega, rfl,rfl⟩
  · intro w valid done
    cpp_scalar_run

theorem ready (xs : List Int) (key : Int) :
    callReady (Witness.caller xs) Witness.base xs key [0, 1, 2]
      (arguments Witness.base xs key).reverse [] :=
  ⟨rfl, by change 1 < 2; decide, Witness.live xs,
    by change 2 + privateSlots ≤ 2^31; decide, rfl⟩

theorem result : Claim program := by
  refine ⟨⟨[2,7,7], 7, by unfold allowed; decide⟩, fun xs key _ => ⟨_, _, _, ready xs key⟩, ?_⟩
  intro m a xs key i k vs order stack valid premises
  obtain ⟨runtime, within, live, room, gathered⟩ := premises
  let view : View := ⟨m, a, xs, runtime, within, by
    intro j x h
    obtain ⟨b, nz, present, bound, ty, phase, stored, scalar⟩ := live j x h
    exact ⟨b, b.generation,
      ⟨nz, present, bound, ty, rfl, phase, stored, trivial, runtime⟩, scalar⟩⟩
  obtain ⟨fits, out, frame, run⟩ := search view key valid room i k vs order stack gathered
  exact ⟨fits.1, fits.2, out,
    ⟨rfl, frame.visible.scopes, fun j h => (frame.same j h).symm⟩,
    ⟨frame.size, frame.visible.retired⟩, run.sound⟩

example : objective [] 7 = 0 ∧ objective [2,7,7] 7 = 1 ∧
    objective [2,7,7] 8 = 3 ∧ objective [2,7,9] 8 = 2 := by decide

end App
