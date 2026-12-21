import Theseus.Library.Queue.ClientA
import Theseus.Library.Queue.ClientB

/-! The adapter takes individual sequential rules. Only the client application
    introduces the record required by the unchanged public interface. -/
namespace Theseus.Tests.DirectQueue
open Library.Queue Logic
variable {p : Program} {V : View}

theorem callA (entry : Client.Entry p ClientA.source 3 123 ClientA.checks (.size 18))
    (init : Construct p V) (push : Push p V) (pop : Pop p V)
    (size : Size p V) (destroy : Destroy p V) :
    VerifiedMain p (· = 0) (fun _ => False) :=
  ClientA.caller (V := V) entry ⟨init, push, pop, size, destroy⟩

theorem callB (entry : Client.Entry p ClientB.source 2 0 ClientB.checks (.out 12))
    (init : Construct p V) (push : Push p V) (pop : Pop p V)
    (size : Size p V) (destroy : Destroy p V) :
    VerifiedMain p (· = 20) (fun _ => False) :=
  ClientB.caller (V := V) entry ⟨init, push, pop, size, destroy⟩

#print axioms callA
#print axioms callB

end Theseus.Tests.DirectQueue
