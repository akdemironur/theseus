import Theseus.Applications.CellSafety
import Theseus.Applications.WorkerSafety
import Theseus.Applications.CellWitness

namespace Theseus.Applications
open Library.Concurrent Framework.Scoped

namespace Protected
open Cell

theorem exactResult (o : Outcome) :
    (∃ h es, Path program config (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 2 := by
  constructor
  · rintro ⟨_,_,path⟩
    exact only path
  · rintro rfl
    exact ⟨_,Witness.reaches true⟩

theorem reject_lost (r : Resources Int) :
    ¬ Verified program config (Cell.model 0) r (fun _ z => z = 1) := by
  intro bad
  obtain ⟨_,path⟩ := Witness.reaches false
  have wrong : (2 : Int) = 1 := bad.outcome path
  contradiction

end Protected

theorem exact_of_seen {p : Program} {b : ABI} {c : Framework.Scoped.Checked p b}
    {f : Int → Int} {xs : List Int} {n : Int} {events : Log Unit Int}
    (ok : c.Guarantees f xs n) (seen : Overlap.seen c events n) (o : Outcome) :
    (∃ h es, Path p c.config (.boot (initial p)) (.finish h es (.final o))) ↔ o = .normal n := by
  constructor
  · rintro ⟨_,_,path⟩
    exact (ok.teardown path).1
  · rintro rfl
    obtain ⟨_,_,_,path⟩ := seen
    exact ⟨_,_,path⟩

namespace Protected.Native
open Cell

theorem exactResult (o : Outcome) :
    (∃ h es, Path program client.config (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 2 :=
  exact_of_seen safe (Overlap.increment true) o

end Protected.Native

namespace Stride

theorem exactResult (o : Outcome) :
    (∃ h es, Path program client.config (.boot (initial program)) (.finish h es (.final o))) ↔
      o = .normal 13 :=
  exact_of_seen safe (Overlap.three false) o

theorem reject_wrong : ¬ client.Correct effect (· = 11) := by
  intro bad
  obtain ⟨_,_,_,path⟩ := Overlap.three true
  have wrong : (13 : Int) = 11 := Verified.outcome bad path
  contradiction

end Stride
end Theseus.Applications
