import Theseus.Library.Concurrent.CellEntry
import Theseus.Library.Concurrent.ScheduleWorkers

/-! A reachable overlap in each lock order. These reductions are
independent of the symbolic increment and of concurrent adequacy. -/
namespace Theseus.Library.Concurrent.Cell.Witness

def expected (first : Bool) : Log Unit Int :=
  [.call false 0 0 (),.call true 0 0 (),
   .commit first 0 1,.ret first 0 1,.commit (!first) 0 2,.ret (!first) 0 2]

def choices (first : Bool) := [false,true,first,first,first,!first,!first,!first]

def run (first : Bool) : Option (Scheduler.Result program config) := do
  let [result] ← Scheduler.run program config .fixed (fun _ _ _ z => z == 0)
    64 ((choices first).map some) | none
  return result

theorem reaches (first : Bool) :
    ∃ es, Path program config (.boot (initial program))
      (.finish (expected first) es (.final (.normal 2))) := by
  have observed : (run first).map (fun r => (r.log,r.exit)) = some (expected first,2) := by
    cases first <;> rfl
  rw [entry.entry]
  obtain ⟨r,_,seen⟩ := Option.map_eq_some_iff.mp observed
  obtain ⟨calls,answer⟩ := Prod.mk.inj seen
  rw [← calls,← answer]
  exact ⟨r.events,r.path⟩

theorem different : expected false ≠ expected true := by
  intro wrong
  have eq := congrArg (fun h => h[2]?) wrong
  change some (Event.commit false 0 (1 : Int) : Event Unit Int) = some (.commit true 0 1) at eq
  cases eq

end Theseus.Library.Concurrent.Cell.Witness
