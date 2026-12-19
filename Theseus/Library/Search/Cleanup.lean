import Theseus.Library.Search.Aggregate
import Theseus.Library.LocalDestroy

/-! The two automatic cursors occupy private storage. Their containing
scope remains in place until all its pending actions have completed. -/
namespace Theseus.Library.Search.Frame
open Logic

variable {f : Frame} {d : Template} {a : Addr} {scopes : List Scope} {count : Nat}
  {p : Program} {k : Code} {vs : Stack}

def beforeDrop (f : Frame) (d : Template) (a : Addr) (count : Nat)
    (scopes : List Scope) : Memory :=
  ⟨Object.holes (f.after d a).blocks count,scopes⟩

theorem header : (beforeDrop f d a count scopes).blocks[f.bs.size]? =
    some (some ((f.shape d).header .live)) := by
  refine (Object.holes_at (by simp [after]; omega : f.bs.size < (f.after d a).blocks.size) count).trans ?_
  simp [after,Array.getElem?_push]

theorem pointer : (beforeDrop f d a count scopes).blocks[f.bs.size+1]? =
    some (some (f.ptrValue d a)) := by
  refine (Object.holes_at (by simp [after] : f.bs.size+1 < (f.after d a).blocks.size) count).trans ?_
  simp [after,Array.getElem_push]

theorem cleanup (nz : f.bs.size ≠ 0) :
    To p (.live (.destroy "" (.loc f.cursor.loc) :: k) vs (beforeDrop f d a count scopes))
      (.live k vs ⟨Object.holes f.bs (count+2),scopes⟩) := by
  let m := beforeDrop f d a count scopes
  let s := f.shape d
  have done : OneField.retired (OneField.ending m s) s d.ptr (.ptr a) =
      ⟨Object.holes f.bs (count+2),scopes⟩ := by
    simp only [OneField.retired,OneField.ending,OneField.replace,m,beforeDrop,s,shape,after]
    simp (disch := simp <;> omega) only [LocalRetire.set_holes]
    simp (disch := omega) [Array.setIfInBounds,Array.set_push,Nat.add_assoc,Object.holes]
    rw [← show Object.holes f.bs 2 = (f.bs.push none).push none by rfl]
    have join : Method.padded (Method.padded ⟨f.bs,[]⟩ 2) count =
        Method.padded ⟨f.bs,[]⟩ (count+2) := by rw [Method.padded_add,Nat.add_comm]
    exact congrArg Memory.blocks join
  rw [← done]
  exact OneField.automatic (s := s) nz (Nat.lt_succ_self _) header pointer rfl

end Theseus.Library.Search.Frame
