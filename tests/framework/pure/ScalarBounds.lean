import Theseus.Framework.Pure

/-! Prove the signed range of an intermediate addition after a source step.
The three integer coordinates are the old value x, the full increment k
and the increment d used by this expression. Neither the concrete input
nor an observed result occurs in the certificates. -/
namespace Theseus.Tests.ScalarBounds
open Logic Framework.Pure

/-- The rows express the initial lower bound, the final upper bound,
nonnegativity of the intermediate increment and its upper bound. -/
def rows : List Affine :=
  [⟨1,0,0,2147483648⟩, ⟨-1,-1,0,2147483647⟩, ⟨0,0,1,0⟩, ⟨0,1,-1,0⟩]

def lower : Affine := ⟨1,0,1,2147483648⟩
def upper : Affine := ⟨-1,0,-1,2147483647⟩
def lowerProof : Linear := .add (.cite 0) (.cite 2)
def upperProof : Linear := .add (.cite 1) (.cite 3)

variable {x k d : Int}

private theorem lowerIff (n : Int) : 0 ≤ n + 2147483648 ↔ -2147483648 ≤ n := by
  exact Int.sub_nonneg (a := n) (b := -2147483648)

private theorem upperIff (n : Int) : 0 ≤ -n + 2147483647 ↔ n ≤ 2147483647 := by
  rw [Int.add_comm,← Int.sub_eq_add_neg,Int.sub_nonneg]

theorem premises (hx : Fits x) (room : x + k ≤ 2147483647)
    (nonneg : 0 ≤ d) (within : d ≤ k) : Valid ⟨x,k,d⟩ rows := by
  simp only [Valid,rows,List.forall_mem_cons,Affine.Holds,
    Affine.eval,Int.one_mul,Int.neg_one_mul,Int.zero_mul,Int.add_zero,Int.zero_add,← Int.neg_add]
  exact ⟨(lowerIff x).mpr hx.1,(upperIff (x+k)).mpr room,nonneg,Int.sub_nonneg.mpr within,
    List.forall_mem_nil _⟩

theorem denote (lo : Affine.Holds ⟨x,k,d⟩ lower) (hi : Affine.Holds ⟨x,k,d⟩ upper) :
    Fits (x + d) := by
  simp only [Affine.Holds,Affine.eval,lower,upper,Int.one_mul,Int.neg_one_mul,Int.zero_mul,
    Int.add_zero,← Int.neg_add] at lo hi
  exact ⟨(lowerIff (x+d)).mp lo,(upperIff (x+d)).mp hi⟩

theorem fits (hx : Fits x) (room : x + k ≤ 2147483647) (nonneg : 0 ≤ d) (within : d ≤ k) :
    Fits (x + d) := by
  have ctx := premises hx room nonneg within
  exact denote (Linear.replay (t := lowerProof) ctx (by decide))
    (Linear.replay (t := upperProof) ctx (by decide))

/- A countermodel rules out every certificate for each deleted premise,
including a replacement trace with correctly renumbered citations. -/
private theorem reject {v : Env} {Γ : List Affine} {goal : Affine}
    (ctx : Valid v Γ) (bad : ¬Affine.Holds v goal) (t : Linear) :
    Linear.check Γ goal t = false :=
  Bool.eq_false_iff.mpr fun ok => bad (Linear.replay ctx ok)

theorem missingLower (t : Linear) : Linear.check (rows.eraseIdx 0) lower t = false := by
  apply reject (v := ⟨-2147483649,1,0⟩)
  · simp [Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem missingUpper (t : Linear) : Linear.check (rows.eraseIdx 1) upper t = false := by
  apply reject (v := ⟨2147483647,1,1⟩)
  · simp [Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem missingNonneg (t : Linear) : Linear.check (rows.eraseIdx 2) lower t = false := by
  apply reject (v := ⟨-2147483648,1,-1⟩)
  · simp [Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

theorem missingWithin (t : Linear) : Linear.check (rows.eraseIdx 3) upper t = false := by
  apply reject (v := ⟨2147483646,1,2⟩)
  · simp [Valid,rows,Affine.Holds,Affine.eval]
  · unfold Affine.Holds
    decide

#print axioms fits
#print axioms missingLower
#print axioms missingUpper
#print axioms missingNonneg
#print axioms missingWithin

end Theseus.Tests.ScalarBounds
