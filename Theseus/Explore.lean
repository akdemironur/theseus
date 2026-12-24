import Theseus.Successors
import Theseus.Traversal

namespace Theseus

def explore (p : Program) (nodes fuel arity : Nat) : Exploration :=
  traverse (successors p arity) nodes fuel (initial p)

theorem explore_sound (h : o ∈ (explore p nodes fuel arity).outcomes) : OutcomeOf p o :=
  traverse_sound (successors_sound p arity) h

theorem explore_complete (hc : (explore p nodes fuel arity).complete = true) (h : OutcomeOf p o) :
    o ∈ (explore p nodes fuel arity).outcomes := by
  obtain ⟨t, hr, hf⟩ := h
  exact traverse_complete (successors_complete p arity) hc hr hf

theorem explore_iff (hc : (explore p nodes fuel arity).complete = true) :
    o ∈ (explore p nodes fuel arity).outcomes ↔ OutcomeOf p o :=
  ⟨explore_sound, explore_complete hc⟩

end Theseus
