import Theseus.Examples

/-! Isolated reachability helper, factored from the private first-fork
argument in Logic.Witnesses. No client or provider is available here. -/
namespace Theseus.Applications.Reach

/-- Follow single successors to the first fork, choose one edge there,
then use the ordinary interpreter for the rest of the witness. -/
def viaFork (p : Program) (index : Nat) : Nat → State → Option Outcome
  | 0, _ => none
  | n + 1, s =>
    match (successors p 3 s).1 with
    | [t] => viaFork p index n t
    | ts => ts[index]?.bind (run p n)

theorem viaFork_sound {p : Program} {index n : Nat} {s : State} {o : Outcome}
    (h : viaFork p index n s = some o) : ∃ t, Reaches p .all s t ∧ Final t o := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [viaFork] at h
    split at h
    · rename_i t ht
      obtain ⟨u, hu, fin⟩ := ih h
      exact ⟨_, .cons (successors_sound p 3 s t (by rw [ht]; exact .head _)) hu, fin⟩
    · obtain ⟨t, ht, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, fin⟩ := run_sound (mode := .all) tail
      exact ⟨_, .cons (successors_sound p 3 s t (List.mem_of_getElem? ht)) hu, fin⟩

end Theseus.Applications.Reach
