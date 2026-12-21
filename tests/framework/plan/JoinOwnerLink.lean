import JoinOwner
import Theseus.Applications.Owner

namespace GateJoin
open Theseus Library.Unique Campaign

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : Logic.VerifiedMain program (· = 27) (fun _ => False) :=
  (client (Applications.Owner.implementation header)).verified

#print axioms verified
end GateJoin
