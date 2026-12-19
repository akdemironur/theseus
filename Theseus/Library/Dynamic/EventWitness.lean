import Theseus.Library.Dynamic.Events
import Theseus.Run

/-! Independent finite witnesses. An execution with exhausted fuel or no
outcome does not supply a projection of a completed run. -/
namespace Theseus.AllocationTrace

/-- Collect the same observations as the CLI's fixed trace. -/
def record (p : Program) : Nat → State → List Event
  | _, .final _ => []
  | 0, .live .. => []
  | n+1, s => match step p s with
    | some (_, t) => observe s t ++ record p n t
    | none => []

variable {p : Program} {fuel : Nat} {s : State} {o : Outcome} {mode : Policy}

theorem record_sound (h : run p fuel s = some o) :
    Projection p mode s (record p fuel s) (.final o) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | final => cases h; exact .refl
    | live => contradiction
  | succ n ih =>
    cases s with
    | final => cases h; exact .refl
    | live =>
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, t⟩, hs, ht⟩ := h
      simp only [record, hs]
      exact .cons (step_sound hs) (ih ht)

/-- A single dynamic array is acquired and released. No dynamic
allocation remains at the last live state. The block number is immaterial. -/
def oneArray (n : Nat) : List Event → Bool
  | [.acquire a, .release b, .boundary []] =>
    decide (a = b ∧ a.array = true ∧ a.extent = n)
  | _ => false

theorem array_witness {n : Nat} (h : run p fuel s = some o)
    (events : oneArray n (record p fuel s) = true) :
    ∃ j, Projection p mode s
      [.acquire ⟨j,true,n⟩, .release ⟨j,true,n⟩, .boundary []] (.final o) := by
  have sound := record_sound (mode := mode) h
  unfold oneArray at events
  split at events
  · rename_i a b word
    rcases a with ⟨j,arr,k⟩
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true events
    exact ⟨j, word ▸ sound⟩
  · contradiction

end Theseus.AllocationTrace
