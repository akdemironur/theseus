import Theseus.Framework.ParallelResult
import Theseus.Applications.CellLink

namespace Theseus.Applications.Protected
open Framework Library.Concurrent Cell

theorem checked : Scoped.Guarantees program config (model 0) (post 0) [1,2] 2 :=
  Scoped.guarantees (d:=layout position 0) (n:=0) (f:=effect) verified

theorem safety {m} (path : Path program config (.boot (initial program)) m) :
    Safe program config (model 0) (post 0) m ∧ ¬Race.DataRace m.events :=
  checked.safety path

theorem progress {s} (path : Path program config (.boot (initial program)) (.running s)) :
    Enabled program config s ∧ s.log.filterMap Scoped.committed <+: [1,2] :=
  checked.progress path

theorem afterJoins {h es u} (path : Path program config (.boot (initial program)) (.finish h es u)) :
    h.filterMap Scoped.committed = [1,2] :=
  checked.afterJoins path

theorem only {h es o} (path : Path program config (.boot (initial program))
    (.finish h es (.final o))) : o = .normal 2 :=
  (checked.teardown path).1

end Theseus.Applications.Protected
