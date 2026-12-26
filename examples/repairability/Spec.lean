import Imported
import Theseus.Behavior

namespace App
open Theseus

def expected (x : Nat) : Bool :=
  (List.range 32).any fun k => x == 2 ^ k

def entry (x : Nat) : State :=
  .live [.invoke ⟨.bool, .prvalue, "IsPowerOfTwo"⟩ symbol [0]] [.num x] {}

-- Every permitted evaluation order must terminate normally with the
-- indicated boolean and no rollback events.
def Claim (p : Program) : Prop :=
  ∀ x : Nat, x < 2^32 →
    Behavior.MustReach p (entry x) (.final (.normal (if expected x then 1 else 0)))
      (fun s t => RollbackTrace.observe s t = [])

end App
