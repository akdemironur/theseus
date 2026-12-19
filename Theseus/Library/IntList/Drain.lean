import Theseus.Library.IntList.Detach

/-! The loop variant is the number of remaining links. Each iteration
retains the suffix and frees exactly the previous first allocation.
This also applies to the clear call inside the destructor. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

def drain (m : Memory) (s : Site) : List Node → Memory
  | [] => m
  | n::xs => drain (detach m s n xs) s xs

def cleared (m : Memory) (s : Site) (xs : List Node) :=
  Method.padded (drain m s xs) (xs.length+1)

variable {m : Memory} {s : Site} {xs : List Node} {phase : Phase} {j holes : Nat}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

@[simp] theorem drain.size : (drain m s xs).blocks.size = m.blocks.size := by
  induction xs generalizing m <;> simp [drain, *]

@[simp] theorem drain.scopes : (drain m s xs).scopes = m.scopes := by
  induction xs generalizing m with
  | nil => rfl
  | cons n xs ih => exact ih (m := detach m s n xs)

theorem drain.same (ne : s.field.block ≠ j) (outside : ¬inside xs j) :
    (drain m s xs).blocks[j]? = m.blocks[j]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons n xs ih =>
    rw [drain]
    exact (ih (fun hx => outside (inside_cons.mpr (.inr hx)))).trans
      (detach.same ne (fun hx => outside (inside_cons.mpr (.inl hx))))

theorem Ready.drain (h : Ready m s xs phase) :
    Ready (IntList.drain m s xs) s [] phase := by
  induction xs generalizing m with
  | nil => exact h
  | cons n xs ih => exact ih h.detach

theorem Ready.dead (h : Ready m s xs phase) (own : IntList.inside xs j) :
    (IntList.drain m s xs).blocks[j]? = some none := by
  induction xs generalizing m with
  | nil => exact (inside_nil own).elim
  | cons n xs ih =>
    rw [IntList.drain]
    rcases inside_cons.mp own with first | rest
    · exact (IntList.drain.same (h.fresh first) ((separated_cons.mp h.sep).1 _ first)).trans
        (h.released first)
    · exact ih h.detach rest

theorem Ready.cleared (h : Ready m s xs phase) : Ready (IntList.cleared m s xs) s [] phase :=
  h.drain.transport (fun _ mem => Object.holes_at (h.drain.layout.owned mem) _) h.drain.runtime

theorem Ready.freed (h : Ready m s xs phase) (own : IntList.inside xs j) :
    (IntList.cleared m s xs).blocks[j]? = some none :=
  (Object.holes_at (Array.getElem?_eq_some_iff.mp (h.dead own)).choose _).trans (h.dead own)

theorem Ready.freed_reachable {a : Addr} (h : Ready m s xs phase) (reach : reaches m (top xs) a) :
    (IntList.cleared m s xs).blocks[a.block]? = some none := by
  obtain ⟨n,hn,rfl⟩ := h.chain.reachable.mp reach
  exact h.freed ⟨n,hn,by simp [Node.loc,Node.owns]⟩

theorem cleared.same (lt : j < m.blocks.size) (ne : s.field.block ≠ j) (outside : ¬inside xs j) :
    (cleared m s xs).blocks[j]? = m.blocks[j]? :=
  (Object.holes_at (show j < (drain m s xs).blocks.size by simpa using lt) _).trans
    (drain.same ne outside)

theorem Ready.clear_exact (h : Ready m s xs phase) :
    ((∃ b, m.blocks[j]? = some (some b)) ∧ (IntList.cleared m s xs).blocks[j]? = some none) ↔
    ∃ a, reaches m (top xs) a ∧ a.block ≤ j ∧ j ≤ a.block+2 := by
  constructor
  · rintro ⟨⟨b,live⟩,dead⟩
    have ne : s.field.block ≠ j := by
      rintro rfl
      rw [h.cleared.field.present] at dead
      cases dead
    have own : IntList.inside xs j := by
      apply Classical.byContradiction
      intro outside
      rw [IntList.cleared.same (Array.getElem?_eq_some_iff.mp live).choose ne outside,live] at dead
      cases dead
    obtain ⟨n,mem,lo,hi⟩ := own
    exact ⟨n.loc,h.chain.reachable.mpr ⟨n,mem,rfl⟩,lo,hi⟩
  · rintro ⟨a,reach,lo,hi⟩
    obtain ⟨n,mem,rfl⟩ := h.chain.reachable.mp reach
    refine ⟨?_,h.freed ⟨n,mem,lo,hi⟩⟩
    have l := h.layout.nodes n mem
    have pos : j = n.root ∨ j = n.data.block ∨ j = n.next.block := by
      simp only [Node.loc,Node.data,Node.next] at *
      omega
    rcases pos with rfl|rfl|rfl
    · exact ⟨_,l.header⟩
    · obtain ⟨_,present⟩ := l.data
      exact ⟨_,present⟩
    · obtain ⟨_,present⟩ := l.next
      exact ⟨_,present⟩

@[simp] theorem cleared.size :
    (cleared m s xs).blocks.size = m.blocks.size + (xs.length + 1) := by simp [cleared]

@[simp] theorem cleared.scopes : (cleared m s xs).scopes = m.scopes := drain.scopes

theorem cleared.retired (lo : m.blocks.size ≤ j) (hi : j < (cleared m s xs).blocks.size) :
    (cleared m s xs).blocks[j]? = some none :=
  (Changes.holes (drain m s xs) (xs.length+1) (fun _ => False)).retired j
    (by simpa using lo) hi

end Theseus.Library.IntList
