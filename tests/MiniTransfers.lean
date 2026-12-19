import Theseus.Library.Mini.AssignRules
import Theseus.Library.Mini.MoveRules
import Theseus.Library.Mini.Links

open Theseus.Library.Mini

example : Transfer.Assignment program concrete concretePlan ∧ Transfer.Constructor program concrete :=
  ⟨Transfer.assignment linked,Transfer.constructor linked⟩
