import Theseus.Library.Mini.HistoryResults

open Theseus Theseus.Logic Theseus.Library.Mini

example : NormalResult historyProgram 19 := History.clientNormal
example : OutcomeOf historyProgram (.normal 19) := History.witness
example : ¬VerifiedMain historyProgram (· = 12) (fun _ => False) := History.reject_previous

-- Rejecting a request larger than the limit still allows later growth.
example : History.output
    [⟨"a","",.reserve false 7 ""⟩,⟨"b","",.reserve true (limit + 1) ""⟩,
     ⟨"c","",.reserve true 12 ""⟩,⟨"d","",.clear⟩] = 12 := rfl

-- No number of clears shrinks a pre-existing table.
example {xs : List History.Line} (only : ∀ x ∈ xs, x.action = .clear) (cap : Nat) :
    xs.foldl History.update cap = cap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := only x List.mem_cons_self
    rw [List.foldl_cons,show History.update cap x = cap by simp [History.update,head]]
    exact ih (fun y h => only y (List.mem_cons_of_mem _ h))
