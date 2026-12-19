import Theseus.Library.Dynamic.EventWitness

/-! The expected schedule refers to allocations by acquisition order.
An address is fresh on acquisition and can be released once. The
terminal state has an empty live inventory. -/
namespace Theseus.AllocationTrace

inductive Action where
  | acquire (array : Bool) (extent : Nat)
  | release (ordinal : Nat)
  deriving DecidableEq, Repr

abbrev Schedule := List Action

inductive Matches : List Token → List Nat → Schedule → List Event → Prop where
  | done : Matches seen [] [] [.boundary []]
  | acquire : t.block ≠ 0 → t.block ∉ seen.map Token.block →
      Matches (seen ++ [t]) (seen.length :: live) rest events →
      Matches seen live (.acquire t.array t.extent :: rest) (.acquire t :: events)
  | release : j ∈ live → seen[j]? = some t →
      Matches seen (live.erase j) rest events →
      Matches seen live (.release j :: rest) (.release t :: events)

def conforms (seen : List Token) (live : List Nat) : Schedule → List Event → Bool
  | [], [.boundary []] => live.isEmpty
  | .acquire array n :: xs, .acquire t :: ts =>
    decide (t.block ≠ 0 ∧ t.block ∉ seen.map Token.block ∧ t.array = array ∧ t.extent = n) &&
      conforms (seen ++ [t]) (seen.length :: live) xs ts
  | .release j :: xs, .release t :: ts =>
    decide (j ∈ live ∧ seen[j]? = some t) && conforms seen (live.erase j) xs ts
  | _,_ => false

theorem conforms_iff {seen : List Token} {live : List Nat} {xs : Schedule} {ts : List Event} :
    conforms seen live xs ts = true ↔ Matches seen live xs ts := by
  constructor
  · intro h
    fun_induction conforms seen live xs ts
    · simp at h
      subst_vars
      exact .done
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨nz,fresh,rfl,rfl⟩,yes⟩ := h
      exact .acquire nz fresh (by solve_by_elim)
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rename_i ih
      exact .release h.1.1 h.1.2 (ih h.2)
    · contradiction
  · intro h
    induction h with
    | done => rfl
    | acquire nz fresh _ ih => simp [conforms,nz,fresh,ih]
    | release live current _ ih => simp [conforms,live,current,ih]

theorem inventory_sound {p : Program} {s : State} {o : Outcome} {fuel : Nat} {xs : Schedule}
    (run : Theseus.run p fuel s = some o) (checked : conforms [] [] xs (record p fuel s) = true) :
    ∃ events, Projection p .all s events (.final o) ∧ Matches [] [] xs events :=
  ⟨_,record_sound run,conforms_iff.mp checked⟩

end Theseus.AllocationTrace
