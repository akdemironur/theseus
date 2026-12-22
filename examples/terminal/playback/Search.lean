import Evidence

namespace App
open Theseus Framework Framework.Buffer.Scalar Logic

/-- At the lookup, sortedness converts a local comparison to a prefix fact. -/
theorem partition (xs : List Int) (key : Int) (sorted : xs.Pairwise (· ≤ ·))
    (mid : Nat) (inside : mid < xs.length) :
    xs[mid] < key ↔ mid < answer xs key := by
  unfold answer
  rw [List.lt_findIdx_iff]
  constructor
  · intro small
    refine ⟨inside, ?_⟩
    intro j h
    have le : xs[j] ≤ xs[mid] := by
      rcases Nat.eq_or_lt_of_le h with rfl | lt
      · exact Int.le_refl _
      · exact List.pairwise_iff_getElem.mp sorted j mid (by omega) inside lt
    simp only [decide_eq_false_iff_not]
    omega
  · rintro ⟨_, h⟩
    have miss := h mid (Nat.le_refl _)
    simp only [decide_eq_false_iff_not] at miss
    omega

abbrev Window := Nat × Nat × Nat

def search (xs : List Int) (key : Int) : Loop Window where
  valid w := w.1 ≤ answer xs key ∧ answer xs key ≤ w.2.1 ∧ w.2.1 ≤ xs.length
  slots _ := 6
  locals w := [w.2.2,w.2.1,w.1,key,xs.length]
  rank w := w.2.1 - w.1

theorem half {lo hi : Nat} (ordered : lo ≤ hi) (fits : hi ≤ 2147483647) :
    integerOp .int "/" (↑hi - ↑lo) 2 = .ok (.num ↑((hi-lo)/2)) := by
  have eq : (↑hi - ↑lo : Int).tdiv 2 = ↑((hi-lo)/2) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv, Int.ofNat_sub ordered]
    rfl
  have safe : Fits (↑((hi-lo)/2 : Nat) : Int) := by unfold Fits; omega
  simp only [integerOp, show ((2:Int) == 0) = false by rfl, Bool.false_eq_true,
    ite_false,eq,arithmetic_int safe]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem provider : Contract program symbol layout allowed (fun _ => 6)
    (fun xs key => answer xs key) := by
  cpp_scalar_enter selected
  intro c key valid room
  obtain ⟨fits,sorted,_⟩ := valid
  have bound : answer c.xs key ≤ c.xs.length := List.findIdx_le_length
  have arity : (layout c.base c.xs.length key).length = 3 := rfl
  cpp_scalar_body
  cpp_scalar_run
  cpp_scalar_loop (search c.xs key) (0,c.xs.length,0)
  all_goals simp only [search]
  · exact ⟨Nat.zero_le _,bound,Nat.le_refl _⟩
  · intro w valid
    cpp_scalar_run
  · intro w valid progress
    let mid := w.1 + (w.2.1 - w.1)/2
    have left : w.1 ≤ mid := by unfold mid; omega
    have right : mid < w.2.1 := by unfold mid; omega
    have inside : mid < c.xs.length := by omega
    have pos := partition c.xs key sorted mid inside
    have hit : c.xs[mid]? = some c.xs[mid] := List.getElem?_eq_getElem inside
    repeat' first | apply half | cpp_scalar_step
    cpp_scalar_if (c.xs[mid] < key)
    case positive =>
      exact ⟨(mid+1,w.2.1,mid),by dsimp; omega,by dsimp; omega,rfl,rfl⟩
    case negative =>
      exact ⟨(w.1,mid,mid),by dsimp; omega,by dsimp; omega,rfl,rfl⟩
  · intro w valid done
    cpp_scalar_run

/-- A conditional caller can use the full law before a proof is available. -/
theorem caller (law : Query program first) :
    ∀ m, observed program 1 2 m → m = 1 := by
  intro m run
  apply Classical.byContradiction
  intro ne
  exact mismatch Audit.contractGap.1 run (post := first) ne law

end App
