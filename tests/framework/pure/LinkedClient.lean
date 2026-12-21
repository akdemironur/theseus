import tests.framework.pure.LinkedReverse
import Theseus.Applications.ChainAPI
import Theseus.Library.IntList.Link

/-! Supply only the new reversal. All other methods retain their existing
implementation. The client uses its public specification unchanged. -/
namespace Theseus.Tests.LinkedReverse
open Library Library.IntList Logic

theorem offer {p : Program} (link : Header.Linked library p) :
    Applications.Nodes.Offers p .reverse := by
  apply Applications.Nodes.realize (op := .reverse) reversed (fun _ bad => bad)
    (fun _ _ => rfl) (fun h => h.reverse) (fun h => h.reverse_effect)
  intro m s xs ready guard _ room i k order args vs given dispatch
  change m.blocks.size + (xs.length + 2) ≤ 2^31 at room
  rw [← Nat.add_assoc,Nat.add_right_comm] at room
  exact path link ready guard given dispatch room

theorem verified : VerifiedMain program (· = 42) (fun _ => False) := by
  apply Client.verify entry (by decide) (by decide) (V := concrete)
  refine ⟨construct_spec linked,?_,destroy_spec linked⟩
  intro action
  cases action with
  | empty => exact Applications.Nodes.empty linked
  | push x => exact Applications.Nodes.push linked x
  | pop a g old => exact Applications.Nodes.pop linked a g old
  | reverse => exact offer linked
  | clear => exact Applications.Nodes.clear linked

#print axioms offer
#print axioms verified

end Theseus.Tests.LinkedReverse
