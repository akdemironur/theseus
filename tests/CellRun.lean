import Theseus.Library.Concurrent.CellLink
import Theseus.Library.Concurrent.CellWitness

/-! Test all invocation, acquisition, release and reply choices for two
one-call workers. Each granted protected computation explores ordinary
operand orders. This bounded test is separate from the all-prefix proof. -/
namespace Theseus.Library.Concurrent.Cell.Test

/-- An independent check on the three visible events of each worker.
The first commit must report 1 and the second must report 2. Each worker
must return the number assigned to it even when its reply is delayed. -/
def audit : Log Unit Int → List Bool → List Bool → List (Bool × Int) → Int → Bool
  | [], pending, waiting, ready, x =>
    pending.isEmpty && waiting.isEmpty && ready.isEmpty && x == 2
  | .call t 0 0 () :: es, pending, waiting, ready, x =>
    pending.contains t && audit es (pending.erase t) (t :: waiting) ready x
  | .commit t 0 n :: es, pending, waiting, ready, x =>
    waiting.contains t && n == x+1 && audit es pending (waiting.erase t) ((t,n) :: ready) (x+1)
  | .ret t 0 n :: es, pending, waiting, ready, x =>
    ready.contains (t,n) && audit es pending waiting (ready.erase (t,n)) x
  | _, _, _, _, _ => false

def good (es : Log Unit Int) := audit es [false,true] [] [] 0
def actor : Event Unit Int → Bool
  | .call t .. | .commit t .. | .ret t .. => t

def allOrders : Bool :=
  match Scheduler.run program config .all (fun _ _ _ z => z == 0)
    64 (List.replicate 8 none) with
  | none => false
  | some rs =>
    -- There are 6 choose 3 orders of the two workers' three events.
    rs.all (fun r => good r.log && r.exit == 2) &&
      (rs.map fun r => r.log.map actor).eraseDups.length == 20

#guard allOrders
#guard (Scheduler.run program config .all (fun _ _ _ z => z == 0) 0 (List.replicate 8 none)).isNone
#guard good (Witness.expected true)
#guard good (Witness.expected false)
#guard !good ((Witness.expected false).set 4 (.commit true 0 1))
#guard !good ((Witness.expected false).set 5 (.ret true 0 1))
#guard !good ((Witness.expected false).set 1 (.call false 0 0 ()))

example : ¬ Entry program position 1 := changed_initial 1 (by decide)
example : post 253 [] 255 := rfl
example : post 2147483646 [] 2147483647 := rfl
example : post 2147483647 [] 2147483647 := rfl

#print axioms Witness.reaches
#print axioms verified
#print axioms exclusive

end Theseus.Library.Concurrent.Cell.Test
