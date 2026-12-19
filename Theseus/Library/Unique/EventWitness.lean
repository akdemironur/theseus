import Theseus.Library.Dynamic.EventWitness

/-! Validate disposal order without fixing any physical block number.
Only the execution witness layer uses the bounded recorder. -/
namespace Theseus.Library.Unique.Events
open AllocationTrace

variable {p : Program} {fuel : Nat} {result : Int}

def moved : List Event → Bool
  | [.acquire ⟨a,false,1⟩,.release x,.boundary []] => decide (x = ⟨a,false,1⟩)
  | _ => false

theorem moved_witness (done : run p fuel (initial p) = some (.normal result))
    (tested : moved (record p fuel (initial p)) = true) : ∃ a, Projection p .all (initial p)
    [.acquire ⟨a,false,1⟩,.release ⟨a,false,1⟩,.boundary []] (.final (.normal result)) := by
  have sound := record_sound (mode := .all) done
  unfold moved at tested
  split at tested
  · rename_i a x eq
    obtain rfl := of_decide_eq_true tested
    rw [eq] at sound
    exact ⟨a,sound⟩
  · contradiction

def order : List Event → Bool
  | [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release x,.acquire ⟨c,false,1⟩,
      .release y,.release z,.boundary []] =>
    decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x = ⟨a,false,1⟩ ∧ y = ⟨c,false,1⟩ ∧ z = ⟨b,false,1⟩)
  | _ => false

/-- Assignment replaces the first object, explicit reset disposes the
third and unwinding destroys the released and readopted second object. -/
theorem order_witness (done : run p fuel (initial p) = some (.normal result))
    (tested : order (record p fuel (initial p)) = true) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Projection p .all (initial p)
      [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release ⟨a,false,1⟩,.acquire ⟨c,false,1⟩,
       .release ⟨c,false,1⟩,.release ⟨b,false,1⟩,.boundary []] (.final (.normal result)) := by
  have sound := record_sound (mode := .all) done
  unfold order at tested
  split at tested
  · rename_i a b x c y z eq
    obtain ⟨ab,ac,bc,rfl,rfl,rfl⟩ := of_decide_eq_true tested
    rw [eq] at sound
    exact ⟨a,b,c,ab,ac,bc,sound⟩
  · contradiction

end Theseus.Library.Unique.Events
