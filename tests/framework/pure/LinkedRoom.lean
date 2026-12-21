import Theseus.Framework.Pure

/-! Use x occupied slots, y reserved slots and z slots still required after
a declaration. The budget is inclusive, but allocating one slot requires
strict room. Signed coefficients refer only to casts of natural counts. -/
namespace Theseus.Tests.LinkedRoom
open Framework.Pure

def rows : List Affine :=
  [⟨-1,-1,0,2147483648⟩, ⟨0,1,-1,-1⟩, ⟨0,0,1,0⟩]
def keep : Affine := ⟨-1,0,-1,2147483647⟩
def available : Affine := ⟨-1,0,0,2147483647⟩
def carry : Linear := .add (.cite 0) (.cite 1)
def allocate : Linear := .add carry (.cite 2)

variable {x y z : Nat}

private theorem remaining (n cap : Nat) :
    0 ≤ -(n : Int) + (cap : Int) ↔ n ≤ cap := by
  rw [Int.add_comm,← Int.sub_eq_add_neg,Int.sub_nonneg,Int.ofNat_le]

theorem context (budget : x + y ≤ 2^31) (paid : z + 1 ≤ y) :
    Valid ⟨x,y,z⟩ rows := by
  intro f mem
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · simp only [Affine.Holds,Affine.eval,Int.neg_one_mul,Int.zero_mul,Int.add_zero,
      ← Int.neg_add,← Int.natCast_add]
    exact (remaining (x+y) (2^31)).mpr budget
  · simp only [Affine.Holds,Affine.eval,Int.zero_mul,Int.zero_add,Int.one_mul,
      Int.neg_one_mul]
    rw [Int.add_assoc,← Int.neg_add,Int.add_comm (y : Int)]
    exact (remaining (z+1) y).mpr paid
  · simp [Affine.Holds,Affine.eval]

theorem localSlot (free : Affine.Holds ⟨x,y,z⟩ available) : x < 2^31 := by
  simp only [Affine.Holds,Affine.eval,available,Int.neg_one_mul,Int.zero_mul,Int.add_zero] at free
  exact Nat.succ_le_succ ((remaining x 2147483647).mp free)

theorem nextBudget (after : Affine.Holds ⟨x,y,z⟩ keep) : x + 1 + z ≤ 2^31 := by
  simp only [Affine.Holds,Affine.eval,keep,Int.neg_one_mul,Int.zero_mul,Int.add_zero,
    ← Int.neg_add,← Int.natCast_add] at after
  rw [Nat.add_right_comm]
  exact Nat.succ_le_succ ((remaining (x+z) 2147483647).mp after)

theorem debit (budget : x + y ≤ 2^31) (paid : z + 1 ≤ y) :
    x < 2^31 ∧ x + 1 + z ≤ 2^31 := by
  have h := context budget paid
  exact ⟨localSlot (Linear.replay (t := allocate) h (by decide)),
    nextBudget (Linear.replay (t := carry) h (by decide))⟩

#print axioms debit

end Theseus.Tests.LinkedRoom
