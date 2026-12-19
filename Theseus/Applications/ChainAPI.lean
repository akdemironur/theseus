import Theseus.Applications.ChainPublic
import Theseus.Applications.ChainLifetime
import Theseus.Applications.ChainOutput
import Theseus.Applications.ChainInsert

namespace Theseus.Applications.Nodes
open Library Library.IntList
variable {p : Program}

theorem push (link : Header.Linked library p) (x : Int) : Offers p (.push x) := by
  apply realize (op := .push x) (fun m s xs => pushed m s xs x) (fun _ bad => bad)
    (fun _ _ => rfl) (fun ready => ready.pushed) (fun ready => ready.push_effect)
  intro m s xs ready _ _ room i k order args vs given dispatch
  exact insertPath link ready given dispatch room

theorem invoke (link : Header.Linked library p) : Invoke p concrete := by
  intro action
  cases action with
  | empty => exact empty link
  | push x => exact push link x
  | pop a g old => exact pop link a g old
  | reverse => exact reverse link
  | clear => exact clear link

theorem implementation (link : Header.Linked library p) : Spec p concrete :=
  ⟨construct link,invoke link,destroy link⟩

end Theseus.Applications.Nodes
