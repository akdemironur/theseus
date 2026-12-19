import Theseus.Library.Concurrent.CellSafety
import Theseus.Library.Concurrent.CellWitness

namespace Theseus.Library.Concurrent.Cell

theorem exactResult (o : Outcome) :
    (∃ h es, Path program config (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 2 := by
  constructor
  · rintro ⟨_,_,path⟩
    exact only path
  · rintro rfl
    exact ⟨_,Witness.reaches false⟩

/-- No choice of shared representation can justify a lost increment. -/
theorem reject_lost (r : Resources Int) :
    ¬ Verified program config (model 0) r (fun _ z => z = 1) := by
  intro bad
  obtain ⟨_,path⟩ := Witness.reaches true
  have wrong : (2 : Int) = 1 := bad.outcome path
  contradiction

end Theseus.Library.Concurrent.Cell
