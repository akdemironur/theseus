import Theseus.Library.Unique.Results
open Theseus Theseus.Logic Theseus.Library.Unique

example : Spec programA concrete := implementation linkA
example : Spec programB concrete := implementation linkB

example : NormalResult programA 42 := safeA
example : OutcomeOf programA (.normal 42) := (exactA _).mpr rfl
example : ¬ OutcomeOf programA (.normal 1) := fun h => by cases onlyA h
example : ¬ VerifiedMain programA (· = 1) (fun _ => False) := reject_owning_source

example : Caller.Complete programB 20 := completeB
example : NormalResult programB 20 := safeB
example : OutcomeOf programB (.normal 20) := (exactB _).mpr rfl
example : ¬ OutcomeOf programB (.normal 22) := fun h => by cases onlyB h
example : ¬ VerifiedMain programB (· = 10) (fun _ => False) := reject_old_destination
