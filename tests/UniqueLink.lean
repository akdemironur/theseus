import Theseus.Library.Unique.Results
open Theseus Theseus.Logic Theseus.Library.Unique

example : Spec programA concrete := implementation linkA
example : Spec programB concrete := implementation linkB

example : NormalResult programA 42 := safeA
example : OutcomeOf programA (.normal 42) := (exactA _).mpr rfl
example : ¬ OutcomeOf programA (.normal 1) := fun h => by cases onlyA h
example : ¬ VerifiedMain programA (· = 1) (fun _ => False) := reject_owning_source
