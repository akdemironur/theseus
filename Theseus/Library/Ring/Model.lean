import Theseus.Library.QueueModel

/-! Physical and logical effects of ring-span-lite. The physical step
updates head or count first, then writes the new last slot. The
simulation below is independent of the machine-to-physical proof. -/
namespace Theseus.Library.Ring.Model
open Circular

section
variable {α : Type} {n i : Nat} {xs ys : List α} {x y : α} {q : Buffer α}

def push (q : Buffer α) (x : α) : Buffer α :=
  let next := if q.count = q.capacity then {q with head := slot q.capacity q.head 1}
    else {q with count := q.count + 1}
  {next with cells := q.cells.set (slot next.capacity next.head (next.count - 1)) x}

def window (n : Nat) (xs : List α) (x : α) : List α :=
  (xs ++ [x]).drop (xs.length + 1 - n)

def order (q : Buffer α) : List (Option α) :=
  (List.range q.count).map fun i => q.cells[slot q.capacity q.head i]?

theorem with_room (h : Represents q n xs) (space : xs.length < n) (x : α) :
    push q x = q.append x := by
  have ne : q.count ≠ q.capacity := by rw [h.count,h.capacity]; omega
  simp [push,ne,Buffer.append]

theorem full_target (h : Represents q n xs) (full : xs.length = n) :
    slot q.capacity (slot q.capacity q.head 1) (q.count-1) = q.head := by
  rw [slot_advance,h.count,full,h.capacity,Nat.sub_add_cancel h.positive,slot_period h.head]

theorem when_full (h : Represents q n xs) (full : xs.length = n) (x : α) :
    push q x = q.advance.append x := by
  have eq : q.count = q.capacity := by rw [h.count,h.capacity,full]
  have positive : 0 < q.count := h.count.symm ▸ full.symm ▸ h.positive
  simp [push,eq,Buffer.append,Buffer.advance,Nat.sub_add_cancel
    (show 1 ≤ q.capacity from eq ▸ positive)]

theorem overwrite (h : Represents q n xs) (full : xs.length = n) (x : α) :
    (push q x).cells = q.cells.set q.head x ∧
    (push q x).head = slot n q.head 1 ∧ (push q x).count = n := by
  rw [when_full h full]
  simp only [Buffer.append,Buffer.advance,h.count,full,h.capacity,
    Nat.sub_add_cancel h.positive]
  exact ⟨by rw [slot_advance,Nat.sub_add_cancel h.positive,slot_period h.head],trivial,trivial⟩

theorem distinguishes_fifo (h : Represents q n (y :: xs))
    (full : (y :: xs).length = n) (ne : x ≠ y) :
    q.step (.push x) = (.pushed false,q) ∧ (push q x).cells ≠ q.cells := by
  refine ⟨h.full full x,?_⟩
  intro same
  have read := congrArg (fun cells : List α => cells[q.head]?) same
  have bound : q.head < q.cells.length := by rw [h.extent]; exact h.head
  rw [(overwrite h full x).1,List.getElem?_set_self bound,h.front] at read
  exact ne (Option.some.inj read)

theorem push_refines (h : Represents q n xs) (x : α) :
    Represents (push q x) n (window n xs x) := by
  by_cases room : xs.length < n
  · rw [with_room h room,window,show xs.length+1-n = 0 by omega,List.drop_zero]
    exact h.append room x
  · have full := Nat.le_antisymm h.bound (Nat.le_of_not_lt room)
    rw [when_full h full,window,show xs.length+1-n = 1 by omega]
    cases xs with
    | nil => have := h.positive; simp at full; omega
    | cons y xs =>
      exact h.advance.append (by simp at full; omega) x

theorem back (h : Represents q n xs) (positive : 0 < xs.length) :
    q.cells[slot q.capacity q.head (q.count - 1)]? = xs.getLast? := by
  rw [h.capacity,h.count,List.getLast?_eq_getElem?]
  exact h.atIndex _ (by omega)

theorem visit (h : Represents q n xs) : order q = xs.map some := by
  refine List.ext_getElem (by simp [order,h.count]) ?_
  intro i hi bound
  have valid := List.length_map (f := some) (as := xs)
  simp only [order,List.getElem_map,List.getElem_range,h.capacity]
  exact (h.atIndex _ (by omega)).trans (List.getElem?_eq_getElem (by omega))

theorem distinct (h : Represents q n xs) {j : Nat}
    (left : i < xs.length) (right : j < xs.length) (ne : i ≠ j) :
    slot n q.head i ≠ slot n q.head j :=
  fun eq => ne (slot_injective h.head (Nat.lt_of_lt_of_le left h.bound)
    (Nat.lt_of_lt_of_le right h.bound) eq)

end

variable {α : Type}

inductive Op (α : Type) where
  | push (value : α)
  | pop (value : α)
  | front (value : α)
  | back (value : α)
  | iterate (values : List α)
  | counts (used capacity : Nat)

/-- An observation is part of the history. There is no transition
for accessing front or back or popping when the logical list is empty. -/
inductive Law (n : Nat) : List α → Op α → List α → Prop where
  | push : Law n xs (.push x) (window n xs x)
  | pop : Law n (x :: xs) (.pop x) xs
  | front : Law n (x :: xs) (.front x) (x :: xs)
  | back : xs.getLast? = some x → Law n xs (.back x) xs
  | iterate : Law n xs (.iterate xs) xs
  | counts : Law n xs (.counts xs.length n) xs

inductive Effect : Buffer α → Op α → Buffer α → Prop where
  | push : Effect q (.push x) (Model.push q x)
  | pop : 0 < q.count → q.cells[q.head]? = some x → Effect q (.pop x) q.advance
  | front : 0 < q.count → q.cells[q.head]? = some x → Effect q (.front x) q
  | back : 0 < q.count → q.cells[slot q.capacity q.head (q.count-1)]? = some x →
      Effect q (.back x) q
  | iterate : order q = xs.map some → Effect q (.iterate xs) q
  | counts : Effect q (.counts q.count q.capacity) q

inductive Trace {σ : Type} (step : σ → Op α → σ → Prop) : σ → List (Op α) → σ → Prop where
  | nil : Trace step s [] s
  | cons : step s op t → Trace step t ops u → Trace step s (op :: ops) u

variable {n : Nat} {xs ys : List α} {q : Buffer α}

theorem effect {op : Op α} (h : Represents q n xs) (ok : Law n xs op ys) :
    ∃ out, Effect q op out ∧ Represents out n ys := by
  cases ok with
  | push => exact ⟨_,.push,push_refines h _⟩
  | pop => exact ⟨_,.pop (by simp [h.count]) h.front,h.advance⟩
  | front => exact ⟨_,.front (by simp [h.count]) h.front,h⟩
  | back value =>
    have pos : 0 < xs.length := by cases xs <;> simp_all
    exact ⟨_,.back (h.count.symm ▸ pos) ((back h pos).trans value),h⟩
  | iterate => exact ⟨_,.iterate (visit h),h⟩
  | counts => exact ⟨q,by rw [← h.count,← h.capacity]; exact .counts,h⟩

theorem trace {ops : List (Op α)} (h : Represents q n xs) (legal : Trace (Law n) xs ops ys) :
    ∃ out, Trace Effect q ops out ∧ Represents out n ys := by
  induction legal generalizing q with
  | nil => exact ⟨q,.nil,h⟩
  | cons step _ ih =>
    obtain ⟨next,one,after⟩ := effect h step
    obtain ⟨out,rest,final⟩ := ih after
    exact ⟨out,.cons one rest,final⟩

end Theseus.Library.Ring.Model
