import ProtocolOpen
import Theseus.Applications.CellSafety
import Theseus.Applications.QueueParallel

/-! All actual scheduler prefixes and the independent observation,
    reclamation and race statements of the public applications. -/
namespace ProtocolCheck
open Theseus Framework Library Library.Concurrent

namespace Scalar
open Cell Applications.Protected

theorem plan : Protocol.Plan Cell.program config (model 0) resources (post 0) rate :=
  client entry (by unfold Logic.Fits; decide) (implementation linked)

theorem all {b : Machine Unit Int} (path : Path Cell.program config (.boot (initial Cell.program)) b) :
    Safe Cell.program config (model 0) (post 0) b ∧ ¬Race.DataRace b.events ∧
      Protocol.IndexedHistory config (model 0) b :=
  plan.all path

theorem running {s : Pool Unit Int}
    (path : Path Cell.program config (.boot (initial Cell.program)) (.running s)) :
    Enabled Cell.program config s ∧ s.log.filterMap Scoped.committed <+: [1,2] ∧
    ∃ x, Protocol.Ledger config (model 0) s.workers s.log x ∧ Joined s :=
  ⟨(progress path).1,(progress path).2,(all path).2.2⟩

theorem complete {h es o} (path : Path Cell.program config (.boot (initial Cell.program))
    (.finish h es (.final o))) :
    o = .normal 2 ∧ h.filterMap Scoped.committed = [1,2] ∧
      ∃ ws x, Protocol.Ledger config (model 0) ws h x ∧ ∀ t, (ws t).complete :=
  ⟨only path,afterJoins path,(all path).2.2⟩

end Scalar

namespace QueueCheck
open FIFO Applications.Bounded

theorem plan : Protocol.Plan program parallel (model Setup.parallel.n)
    (resources Setup.parallel Queue.concrete) (Result Setup.parallel.n) rate := by
  refine client entry Setup.parallel_valid ?_ (by decide) (certified link)
  intro t op mem
  cases t <;> simp [parallelOps] at mem <;> rcases mem with rfl | rfl <;> simp [valid,Logic.Fits]

theorem all {b : Machine Op Answer} (path : Path program parallel (.boot (initial program)) b) :
    Safe program parallel (model 1) (Result 1) b ∧ ¬Race.DataRace b.events ∧
      Protocol.IndexedHistory parallel (model 1) b ∧ Refines 1 b.log :=
  ⟨(plan.all path).1,(plan.all path).2.1,(plan.all path).2.2,linearizable path⟩

theorem complete {h es o} (path : Path program parallel (.boot (initial program))
    (.finish h es (.final o))) :
    (o = .normal 0 ∨ o = .normal 1) ∧
    (∃ ws x, Protocol.Ledger parallel (model 1) ws h x ∧ ∀ t, (ws t).complete) ∧
    ∃ m z, Setup.Clean m ∧ Result 1 h z ∧ o = .normal z ∧
      Path program parallel (.boot (initial program)) (.finish h es (.live Setup.last [.num z] m)) ∧
      Reaches program .all (.live Setup.last [.num z] m) (.final o) :=
  ⟨only path,(all path).2.2.1,clean path⟩

end QueueCheck

#print axioms Scalar.complete
#print axioms QueueCheck.complete
end ProtocolCheck
