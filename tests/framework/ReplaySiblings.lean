import Theseus.Applications.Mixed.ClassModels
import Theseus.Library.IntList.WithValue
import Theseus.Library.Unique.WithValue
import Theseus.Framework.Obligations
namespace Theseus.Tests.Replay
open Applications.Mixed Framework.Automatic Library
def push (b : Bool) : Class.Unary Chains.Model := { Chains.insert with allowed := fun _ _ => b }
def query (b : Bool) : Class.Observer Chains.Model := { Chains.vacant with allowed := fun _ => b }

theorem approvals (b c : Bool) (doPush : b = true) (doQuery : c = true)
    {V : Class.Realization Chains.shape}
    (storage : WithInt IntList.withValue (Class.table V))
    (start : Class.DefaultCtor IntList.withValue V)
    (change : Class.IntCall IntList.withValue V (push b))
    (test : Class.Query IntList.withValue V (query c)) :
    Complete IntList.withValue 41 := by
  cpp_client
  cpp_report
  fail_if_success cpp_replay "root" => exact doPush
  cpp_replay "root.goal2" => exact doQuery
  cpp_report
  cpp_replay "root.goal1" => exact doPush

-- A second representation with the scalar declared before the receiver.
def get (b : Bool) : Class.Observer Owner.Model := { Owner.target with allowed := fun _ => b }

theorem permission (b : Bool) (approved : b = true)
    {V : Class.Realization Owner.shape}
    (storage : WithInt Unique.withValue (Class.table V))
    (start : Class.DefaultCtor Unique.withValue V)
    (test : Class.Query Unique.withValue V (get b)) :
    Complete Unique.withValue 42 := by
  cpp_client
  cpp_report
  cpp_goal "root"
  cpp_replay "root" => exact approved
end Theseus.Tests.Replay

-- Replay in the other order. A pre-existing suffix must stay reserved.
open Lean Elab Tactic in
example (a b c : Prop) (p : a) (q : b) (r : c) : a ∧ b ∧ c := by
  refine ⟨?_, ?_, ?_⟩
  run_tac do
    let [x,y,z] ← getGoals | throwError "expected three obligations"
    x.setTag Name.anonymous
    y.setTag Name.anonymous
    z.setTag `root.goal1
  cpp_report
  fail_if_success (cpp_replay "root.goal2" => exact p); done
  cpp_replay "root.goal2" => exact p
  cpp_report
  cpp_replay "root.goal3" => exact q
  cpp_replay "root.goal1" => exact r

open Theseus
#print axioms Tests.Replay.approvals
#print axioms Tests.Replay.permission
