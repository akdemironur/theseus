import Theseus.Library.Concurrent.FifoWitness
import Theseus.Library.Concurrent.FifoHistory

/-! Controls on the public observations only. The altered response
violates the empty-pop contract under every possible serialization. -/
namespace Theseus.Library.Concurrent.FIFO.Witness

def observed (h : Log Op Answer) := History.visible (project h)

theorem different : observed oneLog ≠ observed zeroLog ∧
    observed oneLog ≠ observed delayedLog ∧ observed zeroLog ≠ observed delayedLog := by decide

theorem delayed_reply : (observed delayedLog).take 4 =
    [.call ⟨0,0⟩ (.push 10), .call ⟨1,0⟩ (.pop 123),
     .ret ⟨1,0⟩ (.popped true 10), .ret ⟨0,0⟩ (.pushed true)] := rfl

theorem failed_full : (observed zeroLog)[5]? = some (.ret ⟨0,0⟩ (.pushed false)) := rfl

theorem failed_empty : (observed oneLog)[5]? = some (.ret ⟨1,0⟩ (.popped false 123)) := rfl

def changed := (observed oneLog).set 5 (.ret ⟨1,0⟩ (.popped false 10))

theorem reject_changed (final : List Int) : ¬ History.Linearizes 1 changed [] final := by
  rintro ⟨l,good,explains⟩
  have answer : History.Event.ret ⟨1,0⟩ (.popped false 10) ∈ changed := by decide
  obtain ⟨o,mem⟩ := explains.returned _ _ answer
  have call := explains.issued _ mem
  have eq : o = .pop 123 := by
    change History.Event.call ⟨1,0⟩ o ∈ changed at call
    have push (x old : Int) : request (.push x) old = .push x := rfl
    have pop (old : Int) : request .pop old = .pop old := rfl
    simp [changed,observed,History.visible,project,oneLog,History.mark,projectEvent,push,pop] at call
    exact call
  subst o
  obtain ⟨pre,suf,e⟩ := List.append_of_mem mem
  rw [e] at good
  obtain ⟨_,_,_,_,failure|success⟩ := good.pop
  · exact (by decide : Fifo.Answer.popped false (10 : Int) ≠ .popped false 123) failure.2.1
  · obtain ⟨_,_,bad⟩ := success
    cases bad

end Theseus.Library.Concurrent.FIFO.Witness
