import Theseus.Applications.Series.Extract
import Theseus.Framework.CompanionMode

/-! Register a caller family using its checked source parameters and the
two contracts on the same vector and plan. -/
namespace Theseus.Applications.Series
open Framework Library Mini Mini.Caller Mini.History Logic

instance interface : Companion.Interface Caller.Spec where
  Extra := Append.SourceView
  companion p c borrow := History.Spec p c.v c.pv borrow
  Arguments := Request
  inspect := inspect
  site q := q.site
  answer q := result q.lines q.probe
  accepts := accepts
  Entry p q := entry p q.file q.input q.lines q.site q.probe
  prove := by
    intro p c borrow q source ok calls spec
    obtain ⟨valid,lines,room,fit⟩ := inputs ok
    cases probe : q.probe with
    | none =>
      rw [probe] at source room
      exact Series.verify source valid lines room calls spec
    | some _ =>
      rw [← probe]
      exact (close source valid lines room fit calls spec).verified

end Theseus.Applications.Series
