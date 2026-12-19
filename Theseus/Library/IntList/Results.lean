import Theseus.Library.IntList.Link
import Theseus.Library.IntList.Witness

/-! Independent reachability and negative controls for the list client. -/
namespace Theseus.Library.IntList

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨only,fun h => h.symm ▸ witness⟩

theorem reject_unreversed : ¬ Logic.VerifiedMain program (· = 20) (fun _ => False) := by
  intro bad
  exact (by decide : (42 : Int) ≠ 20) (Outcome.normal.inj (bad.only witness))

theorem reject_foreign_head : ¬ Logic.VerifiedMain program (· = 9) (fun _ => False) := by
  intro bad
  exact (by decide : (42 : Int) ≠ 9) (Outcome.normal.inj (bad.only witness))

theorem reject_alias (s : Site) (n : Node) (xs : List Node) (g : Nat) (old : Int) :
    ¬ (Action.pop n.data g old).valid s (n :: xs) :=
  fun outside => outside (.inr ⟨n,.head _,by simp [Node.owns,Node.data]⟩)

end Theseus.Library.IntList
