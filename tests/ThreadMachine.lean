import Theseus.Library.Concurrent.FifoSource
import Theseus.Library.Concurrent.MachineRace
import Theseus.Library.Concurrent.Protocol
import Theseus.Library.Concurrent.Program

/-! Reach overlapping calls with one blocked worker. Changing the active
owner cannot make the waiting worker runnable. No scheduler transition
can silently reverse an ordinary instruction's value order. -/
namespace Theseus.Library.Concurrent
open FIFO

example : initial program = parallel.main := rfl

private def jobs (m : Memory) :=
  let s := (Pool.initial parallel m).start false .left
  ((s.start true .both).call false (.push 10)).call true .pop

private def held (m : Memory) :=
  (jobs m).acquire false (parallel.enter false (.push 10) m)

example (m : Memory) :
    Path program parallel (.running (.initial parallel m)) (.running (held m)) := by
  refine Path.snoc (Path.snoc (Path.snoc (Path.snoc (Path.snoc .refl
    (.running (.start .left))) (.running (.start .right)))
    (.running (.call (op := .push 10) (t := false) (os := [.pop]) rfl rfl rfl)))
    (.running (.call (op := .pop) (t := true) (os := [.push 20]) rfl rfl rfl)))
    (.running (.lock (s := jobs m) (t := false) (m := m) (op := .push 10) rfl rfl rfl rfl))

example (m : Memory) : (held m).blocked true := ⟨rfl,⟨.pop,rfl⟩,rfl⟩

example (m : Memory) (b : State) :
    ¬ Tick program parallel.toInterface (held m) ((held m).acquire true b) := by
  intro step
  generalize dst : (held m).acquire true b = s at step
  have owner : s.owner = some true := dst ▸ rfl
  cases step with
  | lock _ _ free _ => cases free
  | _ => cases owner

example (m : Memory) : remaining (held m).workers = 4 := rfl

example (m : Memory) : Machine.events (.running (held m)) =
    [.before,.start false,.start true,.lock false] := rfl

#print axioms Path.raceFree
#print axioms Path.sequential
#print axioms Tick.owner_step
#print axioms Trace.legal
#print axioms Model.room.charge

end Theseus.Library.Concurrent
