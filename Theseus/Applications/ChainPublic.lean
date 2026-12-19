import Theseus.Applications.ChainClear
import Theseus.Applications.ChainTurn

namespace Theseus.Applications.Nodes
open Framework Library Library.IntList
variable {p : Program}

/-- All arguments, initial lists, generations and ordinary caller continuations
    allowed by the public invocation contract for clear. -/
theorem clear (linked : Header.Linked library p) : Offers p .clear := by
  apply realize (op := .clear) cleared (fun _ bad => bad) (fun _ _ => rfl)
    (fun ready => ready.cleared) (fun ready => ready.clear_effect)
  intro m s xs ready guard _ room i k order args vs given dispatch
  simp only [IntList.Action.cost] at room
  exact clearPath linked ready (.inl rfl) guard given dispatch (by omega)

theorem empty (linked : Header.Linked library p) : Offers p .empty := by
  apply realize (op := .empty) (fun m _ _ => Method.padded m 1) (fun _ bad => bad)
    (fun _ _ => rfl) (fun ready => ready.pad 1) (fun _ => empty_effect)
  intro m s xs ready guard _ room i k order args vs given dispatch
  exact emptyPath linked ready guard given dispatch room

theorem reverse (linked : Header.Linked library p) : Offers p .reverse := by
  apply realize (op := .reverse) reversed (fun _ bad => bad) (fun _ _ => rfl)
    (fun ready => ready.reverse) (fun ready => ready.reverse_effect)
  intro m s xs ready guard _ room i k order args vs given dispatch
  simp only [IntList.Action.cost] at room
  exact reversePath linked ready guard given dispatch (by omega)

end Theseus.Applications.Nodes
