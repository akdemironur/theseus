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
    some (some ((f.shape d).header .live)) :=
  PointerAggregate.Frame.header (f := f.generic) (d := model d) (a := a) (count := count) (scopes := scopes)

theorem pointer : (beforeDrop f d a count scopes).blocks[f.bs.size+1]? =
    some (some (f.ptrValue d a)) :=
  PointerAggregate.Frame.pointer (f := f.generic) (d := model d) (a := a) (count := count) (scopes := scopes)

theorem cleanup (nz : f.bs.size ≠ 0) :
    To p (.live (.destroy "" (.loc f.cursor.loc) :: k) vs (beforeDrop f d a count scopes))
      (.live k vs ⟨Object.holes f.bs (count+2),scopes⟩) :=
  PointerAggregate.Frame.cleanup (f := f.generic) (d := model d) (a := a) (count := count) (scopes := scopes) nz

end Theseus.Library.Search.Frame
