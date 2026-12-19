import Theseus.Library.IntList.Results
open Theseus Theseus.Logic Theseus.Library.IntList

example : Spec program concrete := implementation linked
example : Caller.Complete program 42 := complete
example : NormalResult program 42 := safe
example : OutcomeOf program (.normal 42) := (exact_result _).mpr rfl
example : ¬ OutcomeOf program (.normal 1) := fun h => by cases only h
example : ¬ OutcomeOf program (.normal 2) := fun h => by cases only h
example : ¬ VerifiedMain program (· = 20) (fun _ => False) := reject_unreversed
example : ¬ VerifiedMain program (· = 9) (fun _ => False) := reject_foreign_head
