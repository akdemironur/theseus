import AccumulatorLifetime
import TransportSource
import Theseus.Framework.ShiftInverse

/-! Retire a mapped single-field activation for any field transposition,
    local identifier, member contents and accumulated slot charge. The
    implicit destructor walks the stored field address. -/
noncomputable section
namespace ProjectedScope.Outer
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework.Transport
open Theseus.Framework Accumulator Accumulator.Client

def rename (old newName : String) : Shift := ⟨Accumulator.cls,old,newName⟩

theorem retire (old newName id : String) (cells : Std.TreeMap Nat Value) (spent : Nat)
    {p : Program} {k : Code} {vs : Stack} :
    To p (.live (.leave :: k) vs ((rename old newName).action.memory (Single.activation id cells spent)))
      (.live k vs ((rename old newName).action.memory {Single.removed id spent with scopes := [{}]})) := by
  let a := (rename old newName).action
  let s := Single.site id
  let m := a.memory (Single.activation id cells spent)
  let out := a.memory (Single.removed id spent)
  let dying := {a.block s.header with phase := .destroying}
  let cur := {m with blocks := m.blocks.setIfInBounds s.root (some dying)}
  have scalar : Dispose p "" (.loc s.field) cur (cur.finishDestruction (.loc s.field)) [] := by
    simp only [cur,m,Action.memory,Single.activation,List.map_toArray,List.map_cons,
      List.map_replicate,Option.map_none,Option.map_some]
    exact Dispose.leaf rfl rfl rfl
  have dispose : Dispose p "" (.loc s.loc) m out [] := by
    simp only [cur,m,out,Action.memory,Single.activation,Single.removed,List.map_toArray,
      List.map_cons,List.map_replicate,Option.map_none,Option.map_some] at scalar ⊢
    exact Dispose.implicit (mid := _) (xs := [("",.loc s.field)]) rfl rfl (.cons scalar .nil) rfl
  have cleanup : Drain p [("",.loc s.loc)] m out [] := .cons dispose .nil
  simp only [m,out,Action.memory,Single.activation,Single.removed,List.map_toArray,
    List.map_cons,List.map_replicate,Option.map_none,Option.map_some] at cleanup ⊢
  exact cleanup.leave rfl

end ProjectedScope.Outer
