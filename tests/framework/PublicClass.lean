import Theseus.Applications.Mixed.ClassLink
import Theseus.Applications.Mixed.Witness

namespace Theseus.Tests.PublicClass
open Applications.Mixed Framework.Automatic Library Logic

example (o : Outcome) : OutcomeOf IntList.withValue o ↔ o = .normal 41 :=
  ⟨listVerified.only,fun eq => eq.symm ▸ waitingReachable⟩

example (o : Outcome) : OutcomeOf Unique.withValue o ↔ o = .normal 42 :=
  ⟨ownerVerified.only,fun eq => eq.symm ▸ tokenReachable⟩

def denied : Class.Unary Chains.Model :=
  {Chains.insert with allowed := fun _ _ => false}

/--
error: unsolved goals
case «examples/library/list_value.cpp:6:3»
V : Class.Realization Chains.shape
storage : WithInt IntList.withValue (Class.table V)
start : Class.DefaultCtor IntList.withValue V
change : Class.IntCall IntList.withValue V denied
test : Class.Query IntList.withValue V Chains.vacant
⊢ false = true
-/
#guard_msgs in
example {V : Class.Realization Chains.shape}
    (storage : WithInt IntList.withValue (Class.table V))
    (start : Class.DefaultCtor IntList.withValue V)
    (change : Class.IntCall IntList.withValue V denied)
    (test : Class.Query IntList.withValue V Chains.vacant) :
    Complete IntList.withValue 41 := by
  cpp_client
  change false = true

/--
error: unsolved goals
case «examples/library/unique_value.cpp:7:10»
V : Class.Realization Owner.shape
storage : WithInt Unique.withValue (Class.table V)
start : Class.DefaultCtor Unique.withValue V
test : Class.Query Unique.withValue V Owner.target
⊢ 42 = 0
-/
#guard_msgs in
example {V : Class.Realization Owner.shape}
    (storage : WithInt Unique.withValue (Class.table V))
    (start : Class.DefaultCtor Unique.withValue V)
    (test : Class.Query Unique.withValue V Owner.target) :
    Complete Unique.withValue 0 := by
  cpp_client
  change (42 : Int) = 0

end Theseus.Tests.PublicClass
