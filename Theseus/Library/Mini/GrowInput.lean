import Theseus.Library.Mini.GrowModel
import Theseus.Library.Mini.CopyBudget

/-! A null final argument requests a reservation. A non-null argument
adds one element and may borrow the original vector itself. -/
namespace Theseus.Library.Mini.Grow

def arg : Option Item → Addr
  | none => .null
  | some x => x.loc

def Input (borrow : Append.SourceView) (m : Memory) (s : Site) (q : State) : Option Item → Prop
  | none => True
  | some x => Append.Input borrow m s q x

def desired (q : State) (last : Option Item) := q.contents ++ values last.toList
def count (q : State) (last : Option Item) := q.size + last.toList.length

theorem count_le (q : State) (last : Option Item) : q.size ≤ count q last :=
  Nat.le_add_right _ _

theorem count_max (q : State) (last : Option Item) : count q last ≤ q.size+1 := by
  cases last <;> simp [count]

end Theseus.Library.Mini.Grow
