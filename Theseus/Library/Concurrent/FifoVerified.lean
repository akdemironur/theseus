import Theseus.Library.Concurrent.FifoExtract
import Theseus.Library.Concurrent.FifoCleanup
import Theseus.Library.Concurrent.FifoLink
import Theseus.Library.Queue.Implementation

/-! Link the two imported workers and one actual shared queue body. -/
namespace Theseus.Library.Concurrent.FIFO

theorem eligible : ∀ t op, op ∈ parallelOps t → valid op := by
  intro t op mem
  cases t <;> simp [parallelOps] at mem <;> rcases mem with rfl | rfl <;>
    simp [valid,Logic.Fits]

theorem verified : Verified program parallel (model Setup.parallel.n)
    (resources Setup.parallel Queue.concrete) (Result Setup.parallel.n) :=
  verify entry Setup.parallel_valid eligible (by decide) (Queue.certified link)

variable {b : Machine Op Answer} {h : Log Op Answer} {es : List Race.Event}
    {u : State} {o : Outcome}

theorem safety (path : Path program parallel (.boot (initial program)) b) :
    Safe program parallel (model 1) (Result 1) b ∧ ¬Race.DataRace b.events :=
  verified.adequacy path

theorem linearizable (path : Path program parallel (.boot (initial program)) b) :
    Refines 1 b.log :=
  refinement (cfg := Setup.parallel) (ops := parallelOps) verified path

theorem finished (path : Path program parallel (.boot (initial program)) (.finish h es u)) :
    (∀ t, extract program t = some (h.filterMap (callFor t))) ∧
    (∀ i op, History.Event.call i op ∈ project h → ∃ a, History.Event.ret i a ∈ project h) :=
  ⟨entry.afterJoins verified path,
    (completed (cfg := Setup.parallel) (ops := parallelOps) verified path).2⟩

theorem clean (path : Path program parallel (.boot (initial program)) (.finish h es (.final o))) :
    ∃ m z, Setup.Clean m ∧ Result 1 h z ∧ o = .normal z ∧
      Path program parallel (.boot (initial program)) (.finish h es (.live Setup.last [.num z] m)) ∧
      Reaches program .all (.live Setup.last [.num z] m) (.final o) :=
  teardown (cfg := Setup.parallel) (ops := parallelOps) (Queue.certified link) verified path

theorem only (path : Path program parallel (.boot (initial program)) (.finish h es (.final o))) :
    o = .normal 0 ∨ o = .normal 1 := by
  cases o with
  | normal z =>
    have range : 0 ≤ z ∧ z ≤ (1 : Int) := (verified.outcome path).bounds
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> simp
  | fault | terminated => exact False.elim (safety path).1.2

end Theseus.Library.Concurrent.FIFO
