import Theseus.Library.QueueAPI

/-! Mathematical refinement of the four-field representation in queue.hpp.
Capacity is an independent field. The cells list contains *every* slot of
the borrowed range, including slots currently outside the logical queue.
No claim about an imported body is made by the simulation alone. -/

namespace Theseus.Library.Circular

variable {α : Type} {n head i j : Nat}

def slot (n head i : Nat) : Nat := (head + i) % n

theorem slot_bound (positive : 0 < n) (head i : Nat) : slot n head i < n :=
  Nat.mod_lt _ positive

theorem slot_zero (h : head < n) : slot n head 0 = head :=
  Nat.mod_eq_of_lt h

theorem slot_advance (n head i : Nat) :
    slot n (slot n head 1) i = slot n head (i + 1) := by
  unfold slot
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1]

theorem slot_wrap (positive : 0 < n) : slot n (n - 1) 1 = 0 := by
  simp [slot, Nat.sub_add_cancel positive]

theorem slot_period (h : head < n) : slot n head n = head := by
  rw [slot, Nat.add_mod_right, Nat.mod_eq_of_lt h]

private theorem slot_cases (h : head < n) (lt : i < n) :
    slot n head i = if head + i < n then head + i else head + i - n := by
  unfold slot
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- In a single turn no two logical positions denote the same slot. -/
theorem slot_injective (h : head < n) (hi : i < n) (hj : j < n)
    (same : slot n head i = slot n head j) : i = j := by
  rw [slot_cases h hi, slot_cases h hj] at same
  split at same <;> split at same <;> omega

structure Buffer (α : Type) where
  cells : List α
  capacity : Nat
  head : Nat
  count : Nat
  deriving DecidableEq

structure Represents (q : Buffer α) (n : Nat) (xs : List α) : Prop where
  extent : q.cells.length = n
  capacity : q.capacity = n
  head : q.head < n
  count : q.count = xs.length
  bound : xs.length ≤ n
  atIndex : ∀ i, i < xs.length → q.cells[slot n q.head i]? = xs[i]?

def Buffer.borrow (cells : List α) (n : Nat) : Buffer α := ⟨cells, n, 0, 0⟩

def Buffer.append (q : Buffer α) (x : α) : Buffer α :=
  {q with cells := q.cells.set (slot q.capacity q.head q.count) x, count := q.count + 1}

def Buffer.advance (q : Buffer α) : Buffer α :=
  {q with head := slot q.capacity q.head 1, count := q.count - 1}

def Buffer.step (q : Buffer α) : Fifo.Request α → Fifo.Answer α × Buffer α
  | .push x =>
    if q.count = q.capacity then (.pushed false, q) else (.pushed true, q.append x)
  | .pop out =>
    if q.count = 0 then (.popped false out, q)
    else (.popped true (q.cells[q.head]?.getD out), q.advance)
  | .size => (.size q.count, q)

namespace Represents

variable {q : Buffer α} {xs : List α} {x : α}

theorem borrow {cells : List α} (size : cells.length = n) (positive : 0 < n) :
    Represents (Buffer.borrow cells n) n [] :=
  ⟨size, rfl, positive, rfl, Nat.zero_le _, fun _ hi => by simp at hi⟩

/-- Every logical list with room for the supplied spare cells has a witness. -/
theorem pack (xs spare : List α) (positive : 0 < xs.length + spare.length) :
    Represents ⟨xs ++ spare, xs.length + spare.length, 0, xs.length⟩
      (xs.length + spare.length) xs := by
  refine ⟨List.length_append, rfl, positive, rfl, Nat.le_add_right _ _, ?_⟩
  intro i hi
  simp only [slot, Nat.zero_add, Nat.mod_eq_of_lt (show i < xs.length + spare.length by omega)]
  exact List.getElem?_append_left hi

theorem positive (h : Represents q n xs) : 0 < n :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) h.head

theorem front (h : Represents q n (x :: xs)) : q.cells[q.head]? = some x := by
  simpa [slot_zero h.head] using h.atIndex 0 (by simp)

theorem advance (h : Represents q n (x :: xs)) : Represents q.advance n xs := by
  refine ⟨h.extent, h.capacity, ?_, ?_, ?_, ?_⟩
  · simpa only [Buffer.advance, h.capacity] using slot_bound h.positive q.head 1
  · simp [Buffer.advance, h.count]
  · have := h.bound
    simp at this
    omega
  · intro i hi
    simpa only [Buffer.advance, h.capacity, slot_advance, List.getElem?_cons_succ]
      using h.atIndex (i + 1) (by simpa using hi)

theorem append (h : Represents q n xs) (room : xs.length < n) (x : α) :
    Represents (q.append x) n (xs ++ [x]) := by
  refine ⟨?_, h.capacity, h.head, ?_, ?_, ?_⟩
  · simp [Buffer.append, h.extent]
  · simp [Buffer.append, h.count]
  · simp; omega
  · intro i hi
    simp only [Buffer.append, h.capacity, h.count]
    simp at hi
    by_cases old : i < xs.length
    · have ne : slot n q.head xs.length ≠ slot n q.head i :=
        fun e => (Nat.ne_of_lt old) (slot_injective h.head room (by omega) e).symm
      rw [List.getElem?_set_ne ne, h.atIndex i old, List.getElem?_append_left old]
    · have last : i = xs.length := by omega
      subst i
      have valid : slot n q.head xs.length < q.cells.length :=
        h.extent ▸ slot_bound h.positive _ _
      rw [List.getElem?_set_self valid, List.getElem?_append_right (Nat.le_refl _)]
      simp

/-- A successful push changes only its destination. This also frames
unused slots that no logical lookup currently names. -/
theorem append_frame (h : Represents q n xs) (x : α)
    (other : i ≠ slot n q.head xs.length) :
    (q.append x).cells[i]? = q.cells[i]? := by
  simp only [Buffer.append, h.count, h.capacity]
  exact List.getElem?_set_ne other.symm

/-- A full push preserves all cells, including their physical order. -/
theorem full (h : Represents q n xs) (eq : xs.length = n) (x : α) :
    q.step (.push x) = (.pushed false, q) := by
  simp [Buffer.step, h.count, h.capacity, eq]

theorem empty (h : Represents q n []) (out : α) :
    q.step (.pop out) = (.popped false out, q) := by
  simp [Buffer.step, h.count]

theorem pop (h : Represents q n (x :: xs)) (out : α) :
    q.step (.pop out) = (.popped true x, q.advance) ∧ Represents q.advance n xs := by
  exact ⟨by simp [Buffer.step, h.count, h.front], h.advance⟩

theorem push (h : Represents q n xs) (room : xs.length < n) (x : α) :
    q.step (.push x) = (.pushed true, q.append x) ∧ Represents (q.append x) n (xs ++ [x]) := by
  exact ⟨by simp [Buffer.step, h.count, h.capacity, Nat.ne_of_lt room], h.append room x⟩

theorem size (h : Represents q n xs) : q.step .size = (.size xs.length, q) := by
  simp [Buffer.step, h.count]

theorem step (h : Represents q n xs) (op : Fifo.Request α) :
    (q.step op).1 = (Fifo.step n xs op).1 ∧
    Represents (q.step op).2 n (Fifo.step n xs op).2 := by
  cases op with
  | push x =>
    by_cases room : xs.length < n
    · obtain ⟨eq, next⟩ := h.push room x
      simp [eq, Fifo.step, room, next]
    · have eq := h.full (Nat.le_antisymm h.bound (Nat.le_of_not_lt room)) x
      simp [eq, Fifo.step, room, h]
  | pop out =>
    cases xs with
    | nil => simp [h.empty out, Fifo.step, h]
    | cons x xs =>
      obtain ⟨eq, next⟩ := h.pop out
      simp [eq, Fifo.step, next]
  | size => simp [h.size, Fifo.step, h]

theorem trace (h : Represents q n xs) (ops : List (Fifo.Request α)) :
    (history Buffer.step q ops).1 = (history (Fifo.step n) xs ops).1 ∧
    Represents (history Buffer.step q ops).2 n (history (Fifo.step n) xs ops).2 :=
  history_refinement _ _ (fun b ys => Represents b n ys) (fun h => h.step) h ops

end Represents
end Theseus.Library.Circular
