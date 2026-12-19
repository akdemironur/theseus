import Theseus.Framework.Automatic.Series
import LagModel
import Library
import Theseus.Framework
import LagDefault
import LagDestroy
import LagMethod
import LagQuery

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem lagProvider {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Lag.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V Lag.sample ∧ Class.Query p V Lag.ready := by
  exact ⟨Lag.view, Lag.End.destroy link, Lag.FreshSite.build link, Lag.mutate link, Lag.inspect link⟩

/-- Any admitted prefix, regardless of its length or positions. The same
view supplies construction, continuation, observations and cleanup. -/
theorem lagHistory {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Lag.shape, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V Lag.ready ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor Lag.Model) (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold Lag.shape Lag.sample Lag.ready id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z := by
  obtain ⟨V,clean,start,step,read⟩ := lagProvider link
  exact ⟨V,clean,start,read,fun _ _ _ _ _ _ _ _ => Class.Cursor.resume step read⟩

end Transfer
