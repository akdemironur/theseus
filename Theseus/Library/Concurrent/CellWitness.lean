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

/-- Record the first state after both starts, before either worker
invokes the operation. Both subsequently invoke before the first lock. -/
def started :=
  ((Pool.initial config (state 0)).start false .left).start true .both

theorem starts : Path program config (.boot (initial program)) (.running started) := by
  rw [entry.entry]
  have boot : Scheduler.Reached program config (.setup config.setup) :=
    Path.refl.snoc (.boot .block)
  have observed : (Scheduler.prepare .fixed 64 config.setup boot).map
      (List.map Subtype.val) = some [started] := rfl
  obtain ⟨rs,_,eq⟩ := Option.map_eq_some_iff.mp observed
  have present : started ∈ rs.map Subtype.val := eq.symm ▸ List.mem_singleton_self _
  obtain ⟨r,_,hr⟩ := List.mem_map.mp present
  rw [← hr]
  exact r.property

def waiting := (started.call false ()).call true ()
def holding (t : Bool) := waiting.acquire t (config.enter t () (state 0))

/-- A real blocked worker coexists with a possible instruction by
the owner. The competing worker must wait while this instruction runs. -/
theorem blocked (t : Bool) :
    Path program config (.boot (initial program)) (.running (holding t)) ∧
    (holding t).blocked (!t) ∧
    ∃ b, Step program .all (holding t).current b ∧
      Tick program config.toInterface (holding t) ((holding t).access t b) := by
  have first := starts.snoc (.running (.call (t:=false) (op:=()) (os:=[]) rfl rfl rfl))
  have both : Path program config (.boot (initial program)) (.running waiting) :=
    first.snoc (.running (.call (t:=true) (op:=()) (os:=[]) rfl rfl rfl))
  have pc : (waiting.workers t).pc = .wait () := by cases t <;> rfl
  refine ⟨both.snoc (.running (.lock (t:=t) (m:=state 0) rfl pc rfl rfl)),?_,?_⟩
  · cases t <;> exact ⟨rfl,⟨(),rfl⟩,rfl⟩
  · have cur : (holding t).current = .live [.eval (workerCall position),.leave,.leave]
        [] (Logic.bindRef (state 0) parameter.id site.addr).enter := rfl
    have move : ∃ b, Step program .all (holding t).current b := by
      rw [cur]
      exact ⟨_,.call⟩
    obtain ⟨b,step⟩ := move
    exact ⟨b,step,.instruction rfl cur step⟩

end Theseus.Library.Concurrent.Cell.Witness
