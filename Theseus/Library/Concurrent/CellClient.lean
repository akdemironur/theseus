import Theseus.Library.Concurrent.CellRules

/-! The caller only needs the public reference operation and the
checked shape of the two-worker client. -/
namespace Theseus.Library.Concurrent.Cell

theorem verify {p : Program} {loc : Guard.Loc} {n : Int}
    (entry : Entry p loc n) (ok : Logic.Fits n) (spec : Spec p) :
    Verified p (source loc n) (model n) resources (post n) :=
  ⟨entry.entry,fun _ _ _ => trivial,fun _ => init ok,method spec,
    fun _ _ _ _ _ trace done _ => returnRule trace done⟩

end Theseus.Library.Concurrent.Cell
