import Theseus.Applications.CellProgram
import Theseus.Applications.StrideRuntime
import Theseus.Library.Concurrent.ScheduleWorkers

/-! Independent existence checks. A call is pending on each side before
either release. The verifier and universal results do not import this file. -/
namespace Theseus.Applications.Overlap
open Library.Concurrent Framework.Scoped

def project : Event Invocation Int → Event Unit Int
  | .call t i z _ => .call t i z ()
  | .commit t i z => .commit t i z
  | .ret t i z => .ret t i z

def firstPair (t : Bool) (a b : Int) : Log Unit Int :=
  [.call false 0 0 (), .call true 0 0 (), .commit t 0 a, .ret t 0 a,
    .commit (!t) 0 b, .ret (!t) 0 b]

def order (t : Bool) := [false,true,t,t,t,!t,!t,!t]

variable {p : Program} {b : ABI} (w : Framework.Scoped.Checked p b)

def sample (schedule : List Bool) : Option (Scheduler.Result p w.config) := do
  let [r] ← Scheduler.run p w.config .fixed (fun _ _ _ z => z == 0)
    64 (schedule.map some) | none
  return r

def seen (events : Log Unit Int) (z : Int) :=
  ∃ h : Log Invocation Int, ∃ es, h.map project = events ∧ Path p w.config (.boot (initial p))
    (.finish h es (.final (.normal z)))

theorem witness {schedule : List Bool} {events : Log Unit Int} {z : Int}
    (eq : (sample w schedule).map (fun r => (r.log.map project,r.exit)) = some (events,z)) :
    seen w events z := by
  obtain ⟨r,_,found⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨calls,result⟩ := Prod.mk.inj found
  refine ⟨r.log,r.events,calls,?_⟩
  rw [← result, w.entry.initial]
  exact r.path

open Protected.Native in
theorem increment (first : Bool) : seen client (firstPair first 1 2) 2 := by
  apply witness (schedule:=order first)
  cases first <;> rfl

open Stride in
theorem three (first : Bool) :
    seen client (firstPair first 9 11 ++ [.call true 1 0 (),.commit true 1 13,.ret true 1 13]) 13 := by
  apply witness (schedule:=order first ++ [true,true,true,true])
  cases first <;> rfl

end Theseus.Applications.Overlap
