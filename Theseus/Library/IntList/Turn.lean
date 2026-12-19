import Theseus.Library.IntList.Removal

/-! Reversal maintains a pending chain at the receiver and a disjoint
completed chain at the local previous pointer. No node is copied. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

structure Turn (m : Memory) (s : Site) (todo done : List Node) : Prop where
  pending : Ready m s todo
  complete : Chain m done
  sep : separated done
  apart : IntList.apart todo done
  distinct : ∀ j, s.owns j → ¬inside done j

def flip (m : Memory) (s : Site) (n : Node) (xs ys : List Node) :=
  put (advance m s n xs) n.next (n.link (.ptr (top xs))) (.ptr (top ys))

def publish (m : Memory) (s : Site) (ys : List Node) :=
  put m s.field (s.member (.ptr .null)) (.ptr (top ys))

def stitch (m : Memory) (s : Site) : List Node → List Node → Memory
  | [],ys => publish m s ys
  | n::xs,ys => stitch (flip m s n xs ys) s xs (n::ys)

def reversed (m : Memory) (s : Site) (xs : List Node) :=
  Method.padded (stitch m s xs []) (xs.length+2)

variable {m : Memory} {s : Site} {n : Node} {xs ys : List Node} {j : Nat}

theorem Ready.turn (h : Ready m s xs) : Turn m s xs [] :=
  ⟨h,.nil,.nil,fun _ _ => inside_nil,fun _ _ => inside_nil⟩

theorem Node.ownsNext (n : Node) : n.owns n.next.block := by simp [Node.owns,Node.next]

theorem Turn.placed (h : Turn m s (n::xs) ys) :
    NodeAt (flip m s n xs ys) n (top ys) := by
  have node := h.pending.held
  have ne : n.next.block ≠ n.root := by simp [Node.next]
  have nd : n.next.block ≠ n.data.block := by simp [Node.next,Node.data]
  refine ⟨node.nz,?_,node.data.transport ?_ node.next.runtime,
    node.next.after (w := .ptr (top ys)) trivial⟩
  · simp only [flip,put,Array.getElem?_setIfInBounds_ne ne,node.header]
  · simp [flip,put,nd]

theorem Turn.step (h : Turn m s (n::xs) ys) : Turn (flip m s n xs ys) s xs (n::ys) := by
  have disjoint : ∀ j, n.owns j → ¬inside ys j :=
    fun j own => h.apart j (inside_cons.mpr (.inl own))
  refine ⟨h.pending.advance.output (h.pending.disjoint n.ownsNext) _,
    .cons h.placed (h.complete.transport ?_ h.pending.runtime),
    separated_cons.mpr ⟨disjoint,h.sep⟩,?_,?_⟩
  · intro j mem
    have ne : s.field.block ≠ j := by rintro rfl; exact h.distinct _ s.ownsField mem
    have nd : n.next.block ≠ j := by rintro rfl; exact disjoint _ n.ownsNext mem
    simp [flip,put,nd,advance.same ne]
  · intro j tail mem
    rcases inside_cons.mp mem with head | done
    · exact (separated_cons.mp h.pending.sep).1 j head tail
    · exact h.apart j (inside_cons.mpr (.inr tail)) done
  · intro j site mem
    rcases inside_cons.mp mem with head | done
    · exact h.pending.distinct j site (inside_cons.mpr (.inl head))
    · exact h.distinct j site done

theorem Turn.finish (h : Turn m s [] ys) : Ready (publish m s ys) s ys := by
  refine ⟨h.pending.nz,?_,h.pending.field.after (w := .ptr (top ys)) trivial,
    h.complete.transport ?_ h.pending.runtime,h.sep,h.distinct⟩
  · have ne : s.field.block ≠ s.root := by simp [Site.field]
    simp [publish,put,ne,h.pending.header]
  · intro j mem
    have ne : s.field.block ≠ j := by rintro rfl; exact h.distinct _ s.ownsField mem
    simp [publish,put,ne]

theorem Turn.ready (h : Turn m s xs ys) : Ready (stitch m s xs ys) s (xs.reverse ++ ys) := by
  induction xs generalizing m ys with
  | nil => exact h.finish
  | cons n xs ih =>
    rw [reverse_progress,stitch]
    exact ih h.step

theorem Turn.flip_writes (h : Turn m s (n::xs) ys) :
    Changes m (flip m s n xs ys) 0 (footprint s ((n::xs) ++ ys)) :=
  (Changes.write h.pending.headSlot (.ptr (top xs)) (.inl s.ownsField)).trans
    (Changes.write h.pending.held.next (.ptr (top ys)) (.inr ⟨n,by simp,n.ownsNext⟩))

theorem Turn.writes (h : Turn m s xs ys) :
    Changes m (stitch m s xs ys) 0 (footprint s (xs ++ ys)) := by
  induction xs generalizing m ys with
  | nil => exact Changes.write h.pending.field _ (.inl s.ownsField)
  | cons n xs ih =>
    refine h.flip_writes.trans ((ih h.step).widen ?_)
    intro j mem
    simp only [footprint,inside_append,inside_cons] at *
    exact mem.imp_right fun r => r.elim (fun x => .inl (.inr x))
      (fun y => y.imp_left Or.inl)

theorem Ready.reverse (h : Ready m s xs) : Ready (reversed m s xs) s xs.reverse := by
  have result := h.turn.ready
  rw [List.append_nil] at result
  exact result.transport (fun _ mem => Object.holes_at (result.layout.owned mem) _) result.runtime

theorem Ready.reverse_changes (h : Ready m s xs) :
    Changes m (reversed m s xs) (xs.length+2) (footprint s xs) := by
  have effect := h.turn.writes
  rw [List.append_nil] at effect
  have out := effect.trans (Changes.holes _ (xs.length+2) _)
  rw [Nat.zero_add] at out
  exact out

end Theseus.Library.IntList
