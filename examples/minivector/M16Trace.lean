import M16Commit

namespace Theseus.Library.Mini

/-- The two slots consumed by at and the two occupied by push_back
precede growth. Pair each actual constructor's root with its index before
reversing the order for cleanup. -/
theorem Located.rollback {m inner : Memory} {v : State}
    (atRoot : Located (inner.blocks.size + 13) v)
    (setup : inner.blocks.size = m.blocks.size + 4) :
    Grow.events inner v.items = App.rollback m v.size := by
  have paired : v.items.map Item.entry = (List.range v.size).map (App.copied m) := by
    apply List.ext_getElem (by simp [State.size])
    intro i left _
    have lt : i < v.items.length := by simpa only [List.length_map] using left
    have hit : v.Borrow i v.items[i] := List.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩
    have place : v.items[i].root = m.blocks.size + 19 + 7*i := by
      rw [atRoot _ _ hit, setup]
      omega
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    unfold Item.entry Item.loc App.copied
    rw [place]
  rw [Grow.events,App.rollback,releases,List.map_reverse,List.map_reverse,paired,setup,
    Site.entry,Site.loc,App.temporary]

/-- Record every destruction, including any after the counter saturates. -/
theorem counted_saturated (b : Budget) (xs : List Item) (hi : b.destroyed ≤ 2147483647) :
    counted b xs = {b with destroyed := min 2147483647 (b.destroyed + xs.length)} := by
  unfold counted
  rw [← List.length_reverse]
  induction xs.reverse generalizing b with
  | nil => simp [Int.min_eq_right hi]
  | cons x tail ih =>
    have upper : b.record.destroyed ≤ 2147483647 := by
      unfold Budget.record
      split
      · change b.destroyed + 1 ≤ 2147483647
        omega
      · exact hi
    rw [List.foldl_cons,List.length_cons,ih _ upper]
    unfold Budget.record
    split <;> simp only [Budget.mk.injEq] <;> exact ⟨trivial,trivial,by omega⟩

end Theseus.Library.Mini
