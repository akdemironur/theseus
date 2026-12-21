import Theseus.Library.Unique.Client

/-! All nine obligations are explicit even for a caller that uses only
    a subset of the operations. This keeps the client interface fixed. -/
namespace Theseus.Tests.DirectUnique
open Library.Unique Logic
variable {p : Program} {V : View}

theorem callA (entry : Caller.EntryA p Client.firstFile 42)
    (empty : Library.Unique.Empty p V) (adopt : Adopt p V) (move : Move p V)
    (get : Get p V) (release : Release p V) (reset : Reset p V)
    (assign : Assign p V) (self : SelfAssign p V) (destroy : Destroy p V) :
    VerifiedMain p (· = 42) (fun _ => False) :=
  Client.callerA (V := V) entry ⟨empty, adopt, move, get, release, reset, assign, self, destroy⟩

theorem callB (entry : Caller.EntryB p Client.secondFile 10 20 22)
    (empty : Library.Unique.Empty p V) (adopt : Adopt p V) (move : Move p V)
    (get : Get p V) (release : Release p V) (reset : Reset p V)
    (assign : Assign p V) (self : SelfAssign p V) (destroy : Destroy p V) :
    VerifiedMain p (· = 20) (fun _ => False) :=
  Client.callerB (V := V) entry ⟨empty, adopt, move, get, release, reset, assign, self, destroy⟩

#print axioms callA
#print axioms callB

end Theseus.Tests.DirectUnique
