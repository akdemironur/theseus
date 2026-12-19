import Theseus.Applications.QueueAPI
import Theseus.Library.Concurrent.FifoExtract
import Theseus.Library.Concurrent.FifoCleanup
import Theseus.Library.Concurrent.FifoLink

namespace Theseus.Applications.Bounded
open Library Library.Concurrent Library.Concurrent.FIFO

theorem verified : Verified program parallel (FIFO.model Setup.parallel.n)
    (resources Setup.parallel Queue.concrete) (Result Setup.parallel.n) := by
  refine FIFO.verify entry Setup.parallel_valid ?_ (by decide) (certified link)
  intro t op mem
  cases t <;> simp [parallelOps] at mem <;> rcases mem with rfl | rfl <;>
    simp [valid,Logic.Fits]

variable {b : Machine Op Answer} {h : Log Op Answer} {es : List Race.Event}
  {o : Outcome}

theorem safety (path : Path program parallel (.boot (initial program)) b) :
    Concurrent.Safe program parallel (FIFO.model 1) (Result 1) b ∧ ¬ Race.DataRace b.events :=
  verified.adequacy path

theorem linearizable (path : Path program parallel (.boot (initial program)) b) :
    Refines 1 b.log :=
  refinement (cfg := Setup.parallel) (ops := parallelOps) verified path

theorem clean (path : Path program parallel (.boot (initial program)) (.finish h es (.final o))) :
    ∃ m z, Setup.Clean m ∧ Result 1 h z ∧ o = .normal z ∧
      Path program parallel (.boot (initial program)) (.finish h es (.live Setup.last [.num z] m)) ∧
      Reaches program .all (.live Setup.last [.num z] m) (.final o) :=
  teardown (cfg := Setup.parallel) (ops := parallelOps) (certified link) verified path

theorem only (path : Path program parallel (.boot (initial program)) (.finish h es (.final o))) :
    o = .normal 0 ∨ o = .normal 1 := by
  obtain ⟨_,z,_,result,rfl,_⟩ := clean path
  have range : 0 ≤ z ∧ z ≤ (1 : Int) := result.bounds
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> simp

end Theseus.Applications.Bounded
