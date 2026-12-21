import ProtocolPaths
import Theseus.Framework.ProtocolReturns

/-! This module sees the linked queue contract, with no execution witnesses.
    All results are conditional on an actual path through the scheduler. -/
namespace ProtocolCheck.Equal
open Theseus Framework Library Library.Concurrent FIFO

variable {h mid tail : Log Op Answer} {es : List Race.Event} {u : State}
  {t v : Bool} {i j : Nat} {a : Answer}

/-- A repeated payload does not identify a response in the scheduler. -/
theorem keys
    (path : Path program parallel (.boot (initial program))
      (.finish ((((h ++ [.ret t i a]) ++ mid) ++ [.ret v j a]) ++ tail) es u)) :
    (t,i) ≠ (v,j) := by
  obtain ⟨_,_,ledger,_⟩ := (QueueCheck.plan.all path).2.2
  exact Protocol.distinctReturns (h:=h) (mid:=mid) (tail:=tail)
    (t:=t) (i:=i) (v:=v) (j:=j) (a:=a) (b:=a) ledger.trace

theorem duplicate
    (h mid tail : Log Op Answer) (t : Bool) (i : Nat) (a : Answer) :
    ¬Path program parallel (.boot (initial program))
      (.finish ((((h ++ [.ret t i a]) ++ mid) ++ [.ret t i a]) ++ tail) es u) :=
  fun path => keys (h:=h) (mid:=mid) (tail:=tail) (t:=t) (v:=t) (i:=i) (j:=i) (a:=a) path rfl

#print axioms Protocol.returned
#print axioms Protocol.distinctReturns
#print axioms keys
#print axioms duplicate

end ProtocolCheck.Equal
