import Theseus.Applications.ScopedResults
import Theseus.Library.Concurrent.CellResults
open Theseus Library.Concurrent
example : type_of% (@Cell.implementation) := @Applications.Protected.implementation
example : type_of% (@Cell.method) := @Applications.Protected.method
example : type_of% (@Cell.verify) := @Applications.Protected.verify
example : type_of% (@Cell.verified) := @Applications.Protected.verified
example : type_of% (@Cell.safety) := @Applications.Protected.safety
private theorem projection : Cell.commit = @Framework.Scoped.committed Unit := by
  funext event
  cases event <;> rfl

example : type_of% (@Cell.progress) := by
  intros
  rw [projection]
  apply Applications.Protected.progress <;> assumption
example : type_of% (@Cell.afterJoins) := by
  intros
  rw [projection]
  apply Applications.Protected.afterJoins <;> assumption
example : type_of% (@Cell.only) := @Applications.Protected.only

example : type_of% (@Cell.cleanup) := by
  intro p loc n x m γ ws
  exact @Framework.Scoped.cleanup Unit (Applications.Protected.layout loc n) x n p γ m ws
example : type_of% (@Cell.Witness.blocked) := @Applications.Protected.Witness.blocked
example : type_of% (@Cell.Witness.reaches) := @Applications.Protected.Witness.reaches
example : type_of% (@Cell.exactResult) := @Applications.Protected.exactResult
example : type_of% (@Cell.reject_lost) := @Applications.Protected.reject_lost
example : type_of% (@Cell.reject_overflow) := @Applications.Protected.reject_overflow
