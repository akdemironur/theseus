import Theseus.Framework.TreeStack
import Theseus.Framework.RangeMode

/-! The caller lends one live slice with its generation. The allocation
owner, any exterior frame and the obligation to release storage remain
with that caller. The implementation retires two parameters and three
locals independently of the number of visits. -/
namespace Theseus.Framework.Tree

def input (t : Shape) (xs : List Int) := xs = entry t ∧ small t
private def cost (_ : Nat) := 5

def Spec (p : Program) (key : String) : Prop :=
  ∀ t : Shape, Buffer.Contract p key (input t) cost (fun _ => result t)

abbrev Cursor := Nat × List Task

def plan (t : Shape) : Buffer.Loop Cursor where
  valid a := Valid t a.1 a.2
  slots _ := 5
  locals a := [0,a.1,a.2.length,(entry t).length]
  data a := arena t a.2
  rank a := rank a.2

theorem room {t : Shape} {seen : Nat} {tasks : List Task}
    (h : Valid t seen tasks) :
    seen ≤ t.count ∧ tasks.length ≤ t.count+1 ∧ 3*t.count+1 ≤ 2147483647 := by
  have small := h.small
  unfold Tree.small at small
  rw [(extent t).1] at small
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.count),h.fits,small⟩

end Theseus.Framework.Tree
