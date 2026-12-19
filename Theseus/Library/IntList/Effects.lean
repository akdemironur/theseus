import Theseus.Library.IntList.View
import Theseus.Library.IntList.PushResult
import Theseus.Library.IntList.Reverse
import Theseus.Library.IntList.Clear

/-! Concrete stores realize the advertised frame and lifetime effects.
In particular a pop's independent reference assignment changes only
the cells of its original block, preserving all its storage metadata. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {xs : List Node} {n : Node}
  {action : Action} {a : Addr} {g j : Nat} {old : Int} {b : Block}

theorem Ready.pad (h : Ready m s xs) (k : Nat) : Ready (Method.padded m k) s xs :=
  h.transport (fun _ mem => Object.holes_at (h.layout.owned mem) k) h.runtime

theorem Effect.unchanged (e : Changes m out (action.cost xs) (footprint s xs))
    (keep : ∀ j, ¬action.reclaimed xs j) : Effect m out s xs action :=
  ⟨e.scopes,e.size,fun j lt away _ => e.same j lt away,
   fun j del => (keep j del).elim,fun j lo hi _ => e.retired j lo hi,
   fun j b live _ => e.shape j b live,e.dead⟩

theorem Ready.reverse_effect (h : Ready m s xs) : Effect m (reversed m s xs) s xs .reverse :=
  .unchanged h.reverse_changes (fun _ e => e)

theorem empty_effect : Effect m (Method.padded m 1) s xs .empty :=
  .unchanged (Changes.holes m 1 _) (fun _ e => e)

theorem pop_empty_effect : Effect m (Method.padded m 1) s [] (.pop a g old) :=
  .unchanged (Changes.holes m 1 _) (fun _ e => e)

theorem Layout.away (h : Layout m s xs) (dead : m.blocks[j]? = some none) :
    ¬footprint s xs j := by
  intro own
  obtain ⟨_,live⟩ := h.present own
  rw [dead] at live
  cases live

theorem detach.shape (h : Ready m s (n::xs)) (live : m.blocks[j]? = some (some b))
    (keep : ¬n.owns j) :
    ∃ cells, (detach m s n xs).blocks[j]? = some (some {b with cells}) := by
  have e : Changes m (advance m s n xs) 0 s.owns :=
    Changes.write h.headSlot _ s.ownsField
  obtain ⟨c,eq⟩ := e.shape j b live
  exact ⟨c,(erase.other keep).trans eq⟩

theorem drain.shape (h : Ready m s xs) (live : m.blocks[j]? = some (some b))
    (keep : ¬inside xs j) : ∃ cells, (drain m s xs).blocks[j]? = some (some {b with cells}) := by
  induction xs generalizing m b with
  | nil => exact ⟨b.cells,live⟩
  | cons n xs ih =>
    obtain ⟨cells,eq⟩ := detach.shape h live (fun own => keep (inside_cons.mpr (.inl own)))
    exact ih (b := {b with cells}) h.detach eq (fun own => keep (inside_cons.mpr (.inr own)))

theorem Ready.clear_effect (h : Ready m s xs) : Effect m (IntList.cleared m s xs) s xs .clear := by
  have same : ∀ j, j < m.blocks.size → ¬footprint s xs j →
      (IntList.cleared m s xs).blocks[j]? = m.blocks[j]? := by
    intro j lt away
    exact IntList.cleared.same lt (by rintro rfl; exact away (.inl s.ownsField))
      (fun own => away (.inr own))
  refine ⟨IntList.cleared.scopes,IntList.cleared.size,fun j lt away _ => same j lt away,
    fun _ own => h.freed own,fun _ lo hi _ => IntList.cleared.retired lo hi,?_,?_⟩
  · intro j b live keep
    obtain ⟨cells,eq⟩ := IntList.drain.shape h live keep
    exact ⟨cells,(Object.holes_at (Array.getElem?_eq_some_iff.mp eq).choose _).trans eq⟩
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose (h.layout.away dead)).trans dead

private theorem pop_after {mid : Memory}
    (h : Ready m s (n::xs)) (written : Changes m mid 0 (· = a.block))
    (ready : Ready mid s (n::xs)) :
    Effect m (popped mid s n xs) s (n::xs) (.pop a g old) := by
  have same : ∀ j, j < m.blocks.size → ¬footprint s (n::xs) j →
      (IntList.popped mid s n xs).blocks[j]? = mid.blocks[j]? := by
    intro j lt outside
    exact IntList.popped.same (by rw [written.size]; exact lt)
      (by rintro rfl; exact outside (.inl s.ownsField))
      (fun own => outside (.inr (inside_cons.mpr (.inl own))))
  refine ⟨written.scopes,?_,fun j lt outside extra => (same j lt outside).trans (written.same j lt extra),
    fun _ own => ready.pop_freed own,?_,?_,?_⟩
  · simp [IntList.popped,Action.cost,written.size]
  · intro j lo hi _
    exact IntList.popped.retired (by rw [written.size]; exact lo) hi
  · intro j c live keep
    obtain ⟨cells,eq⟩ := written.shape j c live
    obtain ⟨cells',eq'⟩ := IntList.detach.shape ready eq keep
    exact ⟨cells',(Object.holes_at (Array.getElem?_eq_some_iff.mp eq').choose _).trans eq'⟩
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose (h.layout.away dead)).trans
      (written.dead j dead)

theorem Ready.pop_effect (h : Ready m s (n::xs))
    (slot : Slot m a b g .int .live (.num old)) (away : ¬footprint s (n::xs) a.block) :
    Effect m (IntList.popped (put m a b (.num n.value)) s n xs) s (n::xs) (.pop a g old) :=
  pop_after h (Changes.write slot _ rfl) (h.output away _)

end Theseus.Library.IntList
