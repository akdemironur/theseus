import ProtocolLink
import ProtocolExamples
import Theseus.Applications.CellWitness
import Theseus.Library.Concurrent.FifoWitness

/-! Reachability is independent of the universal prefix certificate. -/
namespace ProtocolCheck.Reached
open Theseus Framework Library Library.Concurrent

open Applications.Protected in
theorem scalar (t : Bool) :
    ∃ h es, Path Cell.program Cell.config (.boot (initial Cell.program))
        (.finish h es (.final (.normal 2))) ∧
      h.filterMap Scoped.committed = [1,2] ∧
      ∃ ws x, Protocol.Ledger Cell.config (Cell.model 0) ws h x ∧ ∀ t, (ws t).complete := by
  obtain ⟨es,path⟩ := Witness.reaches t
  exact ⟨_,es,path,(Scalar.complete path).2⟩

open Applications.Protected in
theorem holding (t : Bool) :
    let s := Witness.holding t
    Path Cell.program Cell.config (.boot (initial Cell.program)) (.running s) ∧
      s.blocked (!t) ∧ s.log.countP Protocol.Counters.isCommit = 0 ∧
      Protocol.Ledger Cell.config (Cell.model 0) s.workers s.log 0 ∧
      (Protocol.replay Cell.config (Cell.model 0) s.log).index t 0 = some (.called () 0) := by
  obtain ⟨path,blocked,_⟩ := Witness.blocked t
  obtain ⟨x,ledger,_⟩ := (Scalar.running path).2.2
  have prior : x = 0 := ledger.agreement.model.symm
  subst x
  exact ⟨path,blocked,rfl,ledger,by cases t <;> rfl⟩

open FIFO Examples

theorem reversedOnMachine :
    ∃ es, Path program parallel (.boot (initial program))
      (.finish Witness.delayedLog es (.final (.normal 1))) ∧
      reversed <+: Witness.delayedLog ∧
      Protocol.Ledger parallel (model 1) (read reversed).workers reversed [] ∧
      (read Witness.delayedLog).index true 0 = some (.saved .pop 123 (.popped true 10) 10 true) ∧
      (read Witness.delayedLog).index false 1 = some (.saved .pop 123 (.popped false 123) 123 true) ∧
      price Witness.delayedLog = 6 := by
  obtain ⟨es,path⟩ := Witness.delayed
  refine ⟨es,path,?_,Protocol.issue reverseReplies,rfl,rfl,rfl⟩
  exact ⟨Witness.delayedLog.drop 6,rfl⟩

theorem failedFirst :
    ∃ es, Path program parallel (.boot (initial program))
        (.finish Witness.zeroLog es (.final (.normal 0))) ∧
      first true <+: Witness.zeroLog ∧ price Witness.zeroLog = 6 ∧
      (read Witness.zeroLog).index true 0 =
        some (.saved .pop 123 (.popped false 123) 123 true) := by
  obtain ⟨es,path⟩ := Witness.zero
  exact ⟨es,path,⟨Witness.zeroLog.drop 3,rfl⟩,rfl,rfl⟩

theorem outcomes (o : Outcome) :
    (∃ h es, Path program parallel (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 0 ∨ o = .normal 1 := by
  constructor
  · rintro ⟨_,_,run⟩
    exact (QueueCheck.complete run).1
  · rintro (rfl|rfl)
    · exact ⟨_,Witness.zero⟩
    · exact ⟨_,Witness.one⟩

#print axioms outcomes
#print axioms holding
end ProtocolCheck.Reached
