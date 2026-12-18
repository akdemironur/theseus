import Theseus.EditExchange
import Theseus.FlatEdit
import Theseus.TreeLocal

namespace Theseus.Memory

/-- [basic.life]/8. Successful checked paths on distinct complete trees
    may exchange order. This concerns the lifetime primitives alone.
    A constructor argument is free to read a member of its peer. -/
theorem TreePath.swap {m mid out : Memory} {x y : ClassKey}
    (sx : NestedSlot p m x.id x.name x xs) (sy : NestedSlot p m y.id y.name y ys)
    (distinct : x.addr.block ≠ y.addr.block)
    (left : TreePath p x m ops (.ok mid)) (right : TreePath p y mid more (.ok out)) :
    ∃ other, TreePath p y m more (.ok other) ∧ TreePath p x other ops (.ok out) := by
  obtain ⟨other, a, b⟩ := (treePath_local sx ops).swap (treePath_local sy more)
    (sx.disjoint sy distinct) (treePath_iff.mp left) (treePath_iff.mp right)
  exact ⟨other, treePath_iff.mpr a, treePath_iff.mpr b⟩

/-- Unlike the flat-only path, publishing an incompletely initialized
    member tree can fail even in the right phase. Preserve the first
    diagnostic instead of equating all failures. -/
theorem runTreePath_commute_iff {m : Memory} {x y : ClassKey}
    (sx : NestedSlot p m x.id x.name x xs) (sy : NestedSlot p m y.id y.name y ys)
    (distinct : x.addr.block ≠ y.addr.block) (ops more : List ClassAction) :
    (runTreePath p x m ops >>= fun n => runTreePath p y n more) =
      (runTreePath p y m more >>= fun n => runTreePath p x n ops) ↔
    ∀ f g, runTreePath p x m ops = .error f → runTreePath p y m more = .error g → f = g :=
  (treePath_local sx ops).exchange_iff (treePath_local sy more) (sx.disjoint sy distinct)

/-- The same exchange law holds with a scalar-field class on one side.
    It requires neither a common class type nor a common scope depth. -/
theorem runTreePath_flat_commute_iff {m : Memory} {x y : ClassKey}
    (sx : NestedSlot p m x.id x.name x xs) (sy : ClassSlot p m y.id y.name y)
    (distinct : x.addr.block ≠ y.addr.block) (ops more : List ClassAction) :
    (runTreePath p x m ops >>= fun n => runClassPath p y n more) =
      (runClassPath p y m more >>= fun n => runTreePath p x n ops) ↔
    ∀ f g, runTreePath p x m ops = .error f → runClassPath p y m more = .error g → f = g := by
  have root : ∃ b, m.blocks[y.addr.block]? = some (some b) := by
    generalize y.id = id, y.name = name at sy
    cases sy with
    | localSlot _ hb => exact ⟨_, hb⟩
  obtain ⟨_, hb⟩ := root
  exact (treePath_local sx ops).exchange_iff (classPath_local sy hb more)
    (sx.disjoint_flat sy distinct hb)

end Theseus.Memory
