import Theseus.Logic.GuardSpec
namespace Theseus.Applications.Restoration
open Logic Logic.Guard

def Route (p : Program) : Prop :=
  ∀ (i : Info) (order : List Nat) (args : Stack) (k : Code) (vs : Stack) (c : Caller)
    (n a b : Int),
    gather order args = ([.loc x,.num a,.num b],vs) →
    escapesCleanup ex k = false → Fits n → n < 2147483647 →
    Segment p (.live (.invoke i fn order :: k) args (c.mem n))
      (Guard.resume c n a b k vs) [event]

end Theseus.Applications.Restoration
