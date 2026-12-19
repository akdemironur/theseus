import Theseus.Library.Mini.DestroyAPI
import Theseus.Library.Mini.AppendAPI

/-! Growth either publishes fresh storage and expires the original
dynamic footprint, or keeps the original and publishes one exception.
The plan is external and may have spent credits on a failed attempt. -/
namespace Theseus.Library.Mini.Grow

def events (m : Memory) (xs : List Item) :=
  Site.entry ⟨"d19",m.blocks.size+3⟩ :: releases xs

def completedEvents (m : Memory) (xs : List Item) :=
  releases xs ++ [Site.entry ⟨"d19",m.blocks.size+3⟩]

theorem completed_once (m : Memory) {xs : List Item} (ok : separated xs) :
    (completedEvents m xs).Nodup := by
  let t : Site := ⟨"d19",m.blocks.size+3⟩
  have once := List.nodup_cons.mp (t.entries_once ok)
  apply List.nodup_append.mpr
  refine ⟨once.2,by simp,?_⟩
  rintro a ha b hb rfl
  exact once.1 ((List.mem_singleton.mp hb) ▸ ha)

structure RolledBack (m out : Memory) (r : Plan) (cost j : Nat) (code : Int) : Prop where
  effect : Added m out cost r.owns (Eq j)
  fresh : m.blocks.size ≤ j
  error : out.blocks[j]? = some (some (Dynamic.Rollback.errorBlock code))

structure Completed (m out : Memory) (s : Site) (q v : State) (cost : Nat) : Prop where
  effect : Added m out cost (q.touches s) v.dynamic
  fresh : ∀ j, v.dynamic j → m.blocks.size ≤ j
  expired : Expired m out q.dynamic
  shared : v.plan = q.plan

theorem Completed.invalidates {m out : Memory} {s : Site} {q v : State} {cost i : Nat} {x : Item}
    (step : Completed m out s q v cost) (borrow : q.Borrow i x) (j : Nat) :
    ¬v.Borrow j x := by
  have old := (step.expired x.root).mpr (.inr ⟨x,borrow.mem,by simp [Item.owns]⟩)
  obtain ⟨_,pres⟩ := old.1
  intro hit
  exact Nat.not_le_of_lt (Array.getElem?_eq_some_iff.mp pres).choose
    (step.fresh _ (.inr ⟨x,hit.mem,by simp [Item.owns]⟩))

end Theseus.Library.Mini.Grow
