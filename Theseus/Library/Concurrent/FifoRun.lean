import Theseus.Library.Concurrent.ScheduleWorkers
import Theseus.Library.Concurrent.FifoSource
import Theseus.Library.Concurrent.Program

/-! Run the actual queue methods with the two worker PCs. A successful
run requires the worker output read by observation to agree with the
reported result or, for a push, with its invocation-time value. -/
namespace Theseus.Library.Concurrent.FIFO

def checkedOutput : Scheduler.Check Op Answer
  | .push _, old, .pushed _, z => old == z
  | .pop, _, .popped _ x, z => x == z
  | _, _, _, _ => false

def fixed (c : Source Op Answer) (picks : List Bool) : Option (Scheduler.Result program c) := do
  let [r] ← Scheduler.run program c .fixed checkedOutput 1024 (picks.map some) | none
  return r

def enumerate (c : Source Op Answer) : Option (List (Scheduler.Result program c)) :=
  let n := (c.scripts false).length + (c.scripts true).length
  Scheduler.run program c .all checkedOutput 1024 (List.replicate (4*n) none)

def tokens : Log Op Answer → (Bool → Int) → Option (List String)
  | [], _ => some []
  | .call t _ old _ :: h, out => do
    guard (out t = old)
    return s!"c{t.toNat}" :: (← tokens h out)
  | .commit .. :: h, out => tokens h out
  | .ret t _ answer :: h, out => do
    let success ← match answer with
      | .pushed b | .popped b _ => some b
      | _ => none
    let z := output (out t) answer
    let later := fun u => if u = t then z else out u
    return s!"r{t.toNat}:{success.toNat}:{z}" :: (← tokens h later)

def render {c : Source Op Answer} (r : Scheduler.Result program c) : Option String := do
  let tokens ← tokens r.log c.initialOut
  return String.intercalate " " (tokens ++ [s!"s:{r.exit}"])

end Theseus.Library.Concurrent.FIFO
