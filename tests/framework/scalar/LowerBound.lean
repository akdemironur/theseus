import Theseus.Framework.ScalarCall
import Program

namespace Demo.LowerBound
open Theseus Framework Framework.Buffer.Scalar Logic

/-- The specification scans from the left, independently of binary search. -/
def answer (key : Int) (xs : List Int) : Nat :=
  xs.findIdx (fun x => decide (key ≤ x))

theorem partition (key : Int) (xs : List Int) (sorted : xs.Pairwise (· ≤ ·))
    (i : Nat) (inside : i < xs.length) :
    xs[i] < key ↔ i < answer key xs := by
  unfold answer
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

def selected := cpp_select% (definition program "_Z11lower_boundPKiii")

def layout : Layout Int := layoutOf selected fun a size key =>
  [.ptr a, .int size, .int key]

def allowed (xs : List Int) (_ : Int) : Prop :=
  xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)

abbrev spec :=
  Contract program "_Z11lower_boundPKiii" layout allowed (fun _ => 6)
    (fun xs key => answer key xs)

structure Window where
  lo : Nat
  hi : Nat
  mid : Nat

def searchLoop (key : Int) (xs : List Int) : Loop Window where
  valid w := w.lo ≤ answer key xs ∧ answer key xs ≤ w.hi ∧ w.hi ≤ xs.length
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

theorem correct : spec := by
  cpp_scalar_enter selected
  intro c key valid room
  obtain ⟨fits,sorted⟩ := valid
  have bound : answer key c.xs ≤ c.xs.length := List.findIdx_le_length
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
    have pos := partition key c.xs sorted m inside
    have hit : c.xs[m]? = some c.xs[m] := List.getElem?_eq_getElem inside
    repeat' first | apply half | cpp_scalar_step
    cpp_scalar_if (c.xs[m] < key)
    case positive =>
      exact ⟨⟨m+1,w.hi,m⟩, by dsimp; omega, by dsimp; omega, rfl,rfl⟩
    case negative =>
      exact ⟨⟨w.lo,m,m⟩, by dsimp; omega, by dsimp; omega, rfl,rfl⟩
  · intro w valid done
    cpp_scalar_run

#print axioms correct
end Demo.LowerBound
