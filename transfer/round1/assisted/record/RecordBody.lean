import Theseus.Framework.Automatic.Series
import RecordModel
import Library
import RecordPublish
import RecordEffects
import RecordRetire

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem recordProvider {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Record.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V Record.offer ∧ Class.Query p V Record.prior := by
  exact ⟨Record.view, Record.cleanup link, Record.defaultCtor link,
    Record.invoke link, Record.observe link⟩

/-- Any admitted prefix, regardless of its length or positions. The same
view supplies construction, continuation, observations and cleanup. -/
theorem recordHistory {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Record.shape, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V Record.prior ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor Record.Model) (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold Record.shape Record.offer Record.prior id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z := by
  obtain ⟨V,clean,start,step,read⟩ := recordProvider link
  exact ⟨V,clean,start,read,fun _ _ _ _ _ _ _ _ => Class.Cursor.resume step read⟩

end Transfer
