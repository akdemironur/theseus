import Theseus.Library.Mini.PlanModel
import Theseus.Library.Reclaim

/-! Public state and observable effects of shrinking operations.
A release word names each destructor entry including the identity and
generation of its element. The budget's saturated count is separate. -/
namespace Theseus.Library.Mini
open Logic

def State.push (q : State) (x : Item) := {q with items := q.items ++ [x]}
def State.cleared (q : State) := {q with items := []}
def State.touches (q : State) (s : Site) (j : Nat) := q.owns s j ∨ q.plan.owns j

def Item.entry (x : Item) : RollbackTrace.Event := .entered ⟨x.loc,0,trackedDtorName⟩
def releases (xs : List Item) : Word := xs.reverse.map Item.entry
def counted (b : Budget) (xs : List Item) : Budget := xs.reverse.foldl (fun b _ => b.record) b

variable {s : Site} {q : State} {r : Plan} {x y : Item} {xs : List Item}
  {j i : Nat} {b : Budget}

@[simp] theorem releases_empty : releases [] = [] := rfl

@[simp] theorem releases_push : releases (xs ++ [x]) = x.entry :: releases xs := by
  simp [releases]

@[simp] theorem counted_empty : counted b [] = b := rfl

@[simp] theorem counted_push : counted b (xs ++ [x]) = counted b.record xs := by
  simp [counted]

theorem counted_legal (ok : b.Legal) (xs : List Item) : (counted b xs).Legal := by
  unfold counted
  induction xs.reverse generalizing b with
  | nil => exact ok
  | cons x xs ih => exact ih ok.record

theorem releases_once (sep : separated xs) : (releases xs).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_reverse.mpr
  refine sep.imp ?_
  intro a b distinct eq
  have same : b.root = a.root := congrArg Addr.block (congrArg RollbackTrace.Ticket.addr
    (RollbackTrace.Event.entered.inj eq))
  exact distinct a.root (by simp [Item.owns]) (by simp [Item.owns,same])

theorem State.inside_push : inside (q.push x).items j ↔ inside q.items j ∨ x.owns j := by
  simp [State.push,inside,or_and_right,exists_or]

theorem State.push_size (q : State) (x : Item) : (q.push x).size = q.size+1 := by
  simp [State.push,State.size]

theorem State.owns_push : (q.push x).owns s j ↔ q.owns s j ∨ x.owns j := by
  simp only [State.owns,State.dynamic,State.inside_push,or_assoc]
  rfl

theorem State.touches_push : (q.push x).touches s j ↔ q.touches s j ∨ x.owns j := by
  rw [State.touches,State.touches,State.owns_push,or_assoc,or_assoc]
  exact or_congr Iff.rfl or_comm

theorem State.Legal.before (h : (q.push x).Legal) : q.Legal := by
  have space := h.space
  rw [State.push_size] at space
  exact ⟨Nat.le_of_lt space,h.limit,fun y mem => h.representable y (List.mem_append_left _ mem),
    (List.pairwise_append.mp h.separate).1,
    fun hit => h.distinct (State.inside_push.mpr (.inl hit))⟩

theorem State.Legal.fresh (h : (q.push x).Legal) (hit : x.owns j) : ¬ inside q.items j := by
  rintro ⟨y,mem,owns⟩
  exact (List.pairwise_append.mp h.separate).2.2 y mem x (.head _) j owns hit

theorem State.Borrow.kept (borrow : (q.push x).Borrow i y) (lt : i < q.size) :
    q.Borrow i y := by
  unfold State.Borrow State.push at borrow
  rw [List.getElem?_append_left lt] at borrow
  exact borrow

theorem State.removed (h : (q.push x).Legal) : ∀ i y, q.Borrow i y → y.loc ≠ x.loc := by
  intro i y mem eq
  have same : y.root = x.root := congrArg Addr.block eq
  exact h.fresh (j := x.root) (by simp [Item.owns]) ⟨y,mem.mem,by simp [Item.owns,same]⟩

end Theseus.Library.Mini
