import Theseus.Framework.Automatic.Series
import ArrayModel
import Library
import ArrayPublish
import ArrayEffects
import ArrayRetire

/-! PairFold uses the two-cell storage and lifetime proofs from the
BandLatch implementation and the direct read pattern from RecordPair.
The invariant bounds the pending sample independently of the published
sum. A completed pair writes the sum before clearing the pending cell. -/
namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem arrayProvider {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Transfer.Array.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V Transfer.Array.feed ∧ Class.Query p V Transfer.Array.total := by
  exact ⟨Transfer.Array.view, Transfer.Array.cleanup link, Transfer.Array.defaultCtor link,
    Transfer.Array.invoke link, Transfer.Array.observe link⟩

/-- Any admitted prefix, regardless of its length or positions. The same
view supplies construction, continuation, observations and cleanup. -/
theorem arrayHistory {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Transfer.Array.shape, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V Transfer.Array.total ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor Transfer.Array.Model) (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold Transfer.Array.shape Transfer.Array.feed Transfer.Array.total id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z := by
  obtain ⟨V,clean,start,step,read⟩ := arrayProvider link
  exact ⟨V,clean,start,read,fun _ _ _ _ _ _ _ _ => Class.Cursor.resume step read⟩

end Transfer
