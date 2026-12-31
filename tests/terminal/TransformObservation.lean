import Theseus.Framework.TransformBoundary

/-! What can a caller learn from separate observations of the same final
    buffer? These results characterize output relations, independently of
    the search budget and of whether any machine call terminates. -/
namespace Theseus.Terminal.TransformObservation
open Framework.Buffer.Mutable

variable {p : Int → Bool} {xs ys : List Int} {n : Nat}

def agrees (obs : Observations) (ys : List Int) (result : Option Nat) : Prop :=
  obs.boundary = result ∧ ∀ j, j < ys.length → cell ys j ∈ obs.values j

theorem deterministic {r : Option Nat} (len : ys.length = xs.length) :
    agrees (Observations.exactCells xs r) ys r ↔ ys = xs := by
  constructor
  · intro h
    apply cell_ext len
    intro j hj
    have hx : j < xs.length := by rwa [← len]
    simpa only [Observations.exactCells, cell_eq hx, Option.toList_some, List.mem_singleton]
      using h.2 j hj
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro j hj
    simp only [Observations.exactCells, cell_eq hj, Option.toList_some, List.mem_singleton]

theorem compact (len : ys.length = xs.length) :
    agrees (Observations.keyed xs p true) ys (some n) ↔ matchesCompact p xs ys n = true := by
  constructor
  · intro h
    have count : (xs.filter p).length = n := Option.some.inj h.1
    subst n
    have bound := List.length_filter_le p xs
    have out : ys = xs.filter p ++ xs.drop (xs.filter p).length :=
      (deterministic (by rw [List.length_append, List.length_drop, len]; omega)).mp h
    rw [matchesCompact, decide_eq_true_eq]
    exact ⟨len, bound, by rw [out, List.take_left], by rw [out, List.drop_left]⟩
  · intro ok
    obtain ⟨_,bound,kept,tail⟩ := compact_iff.mp ok
    have count := compact_boundary len bound kept
    subst n
    have out := compact_output len bound kept tail
    exact (deterministic (congrArg List.length out)).mpr out

/-- For unordered partitions the exact missing condition is multiplicity. -/
theorem partition :
    matchesSplit p xs ys n = true ↔
      agrees (Observations.keyed xs p false) ys (some n) ∧ ∀ x, ys.count x = xs.count x := by
  constructor
  · intro ok
    obtain ⟨len,bound,perm,parts⟩ := split_iff.mp ok
    have count := split_boundary bound perm parts
    refine ⟨⟨congrArg some count.symm, ?_⟩, List.perm_iff_count.mp perm⟩
    intro j hj
    have mem := split_cell bound perm parts (j := j) (by rwa [← len])
    by_cases h : j < (xs.filter p).length <;> simpa [Observations.keyed,h] using mem
  · rintro ⟨⟨count,positions⟩,counts⟩
    have perm := List.perm_iff_count.mpr counts
    have eq : (xs.filter p).length = n := Option.some.inj count
    subst n
    refine split_iff.mpr ⟨perm.length_eq, List.length_filter_le p xs, perm, ?_⟩
    intro j hj
    constructor
    · intro left
      have h := positions j hj
      simp [Observations.keyed, left] at h
      exact h.2
    · intro right
      have h := positions j hj
      simp [Observations.keyed, Nat.not_lt.mpr right] at h
      exact h.2

/-- Only count the distinct *input* values. The position checks already
    exclude every value that was absent from the input. -/
theorem finite_counts :
    matchesSplit p xs ys n = true ↔
      agrees (Observations.keyed xs p false) ys (some n) ∧
      xs.eraseDups.all (fun x => ys.count x == xs.count x) = true := by
  rw [partition, List.all_eq_true]
  refine and_congr_right fun h => ⟨fun eq x _ => by simp [eq x], ?_⟩
  intro counts x
  by_cases present : x ∈ xs
  · exact eq_of_beq (counts x (List.mem_eraseDups.mpr present))
  have absent : x ∉ ys := by
    intro mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    have atPos := h.2 j hj
    by_cases left : j < (xs.filter p).length <;>
      simp [Observations.keyed, left, cell, List.getElem?_eq_getElem hj] at atPos <;>
      exact present atPos.1
  rw [List.count_eq_zero_of_not_mem absent, List.count_eq_zero_of_not_mem present]

/-- Each of the two reports of zero is possible on its own: [0,1] and
    [1,0] are both legal. No single legal output can satisfy both. -/
example :
    agrees (Observations.keyed [0,1] (fun x => decide (x < 2)) false) [0,0] (some 2) ∧
    matchesSplit (fun x => decide (x < 2)) [0,1] [0,0] 2 = false := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  intro j hj
  have : j = 0 ∨ j = 1 := by simp at hj; omega
  rcases this with rfl | rfl <;> decide

end Theseus.Terminal.TransformObservation
