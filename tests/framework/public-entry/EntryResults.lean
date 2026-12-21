import AwardInstall
import StackInstall
import OpenWitness
import Theseus.Library.Tutorial.Witness

open Theseus Logic

theorem AwardCase.result : ∀ o : Outcome, OutcomeOf Library.Tutorial.program o ↔ o = .normal 42 :=
  fun _ => ⟨linked.only, fun h => h.symm ▸ Library.Tutorial.witness⟩

theorem StackCase.result : ∀ o : Outcome, OutcomeOf BitStack.program o ↔ o = .normal 20120111 :=
  linked.exactResult BitStack.witness
