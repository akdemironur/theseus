import Theseus.Framework.Automatic.Series
import LifetimeModel
import Library
import Theseus.Framework
import LifetimeStart
import LifetimeCall

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem lifetimeProvider {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Lifetime.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V Lifetime.submit ∧ Class.Query p V Lifetime.unfunded := by
  exact ⟨Lifetime.rep,⟨Lifetime.discharge link⟩,Lifetime.create link,Lifetime.perform link,Lifetime.inspect link⟩

/-- Any admitted prefix, regardless of its length or positions. The same
view supplies construction, continuation, observations and cleanup. -/
theorem lifetimeHistory {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Lifetime.shape, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V Lifetime.unfunded ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor Lifetime.Model) (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold Lifetime.shape Lifetime.submit Lifetime.unfunded id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z := by
  obtain ⟨V,clean,start,step,read⟩ := lifetimeProvider link
  exact ⟨V,clean,start,read,fun _ _ _ _ _ _ _ _ => Class.Cursor.resume step read⟩

end Transfer
