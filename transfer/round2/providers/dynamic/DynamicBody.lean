import Theseus.Framework.Automatic.Series
import DynamicModel
import Library
import Theseus.Framework
import DynamicStart
import DynamicCall

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem dynamicProvider {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Dynamic.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V Dynamic.record ∧ Class.Query p V Dynamic.waiting := by
  exact ⟨Dynamic.rep,⟨Dynamic.discharge link⟩,Dynamic.create link,Dynamic.perform link,Dynamic.inspect link⟩

/-- Any admitted prefix, regardless of its length or positions. The same
view supplies construction, continuation, observations and cleanup. -/
theorem dynamicHistory {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Dynamic.shape, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V Dynamic.waiting ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor Dynamic.Model) (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold Dynamic.shape Dynamic.record Dynamic.waiting id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z := by
  obtain ⟨V,clean,start,step,read⟩ := dynamicProvider link
  exact ⟨V,clean,start,read,fun _ _ _ _ _ _ _ _ => Class.Cursor.resume step read⟩

end Transfer
