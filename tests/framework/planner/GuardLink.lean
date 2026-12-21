import GuardAlternatives
import Theseus.Applications.Owner
import Theseus.Applications.ChainAPI

/-! Only this layer installs the two concrete implementations. -/
open Theseus Library Logic Framework.Automatic

namespace GuardMove
open Campaign

theorem header : Header.Linked Unique.library program := by
  constructor <;> first | rfl | decide

theorem complete : Complete program 27 := client (Applications.Owner.implementation header)
theorem verified : VerifiedMain program (· = 27) (fun _ => False) := complete.verified
theorem manualLink : Complete program 27 := manual (Applications.Owner.implementation header)
theorem scanLink : Complete program 27 := scan (Applications.Owner.implementation header)
theorem orderedLink : Complete program 27 := ordered (Applications.Owner.implementation header)

#print axioms header
#print axioms complete
#print axioms verified
#print axioms manualLink
#print axioms scanLink
#print axioms orderedLink
end GuardMove

namespace GuardPop

theorem header : Header.Linked IntList.library program := by
  constructor <;> first | rfl | decide

theorem complete : Complete program 39 := client (Applications.Nodes.implementation header)
theorem verified : VerifiedMain program (· = 39) (fun _ => False) := complete.verified
theorem manualLink : Complete program 39 := manual (Applications.Nodes.implementation header)
theorem scanLink : Complete program 39 := scan (Applications.Nodes.implementation header)
theorem orderedLink : Complete program 39 := ordered (Applications.Nodes.implementation header)

#print axioms header
#print axioms complete
#print axioms verified
#print axioms manualLink
#print axioms scanLink
#print axioms orderedLink
end GuardPop
