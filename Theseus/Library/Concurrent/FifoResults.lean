import Theseus.Library.Concurrent.FifoVerified
import Theseus.Library.Concurrent.FifoWitness

/-! Combine universal safety with independent positive witnesses. -/
namespace Theseus.Library.Concurrent.FIFO

theorem exactResult (o : Outcome) :
    (∃ h es, Path program parallel (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 0 ∨ o = .normal 1 := by
  constructor
  · rintro ⟨_,_,path⟩
    exact only path
  · rintro (rfl|rfl)
    · exact ⟨_,Witness.zero⟩
    · exact ⟨_,Witness.one⟩

theorem reject_deterministic (r : Resources (List Int)) (n : Int) :
    ¬ Verified program parallel (model 1) r (fun _ z => z = n) := by
  intro bad
  obtain ⟨_,zero⟩ := Witness.zero
  obtain ⟨_,one⟩ := Witness.one
  have first : (0 : Int) = n := bad.outcome zero
  have second : (1 : Int) = n := bad.outcome one
  omega

end Theseus.Library.Concurrent.FIFO
