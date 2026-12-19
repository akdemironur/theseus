import Theseus.Library.PointerArray
import Theseus.Library.PointerAggregate
import Theseus.Library.RefArray.Contract

/-! Public representation of the aggregate initializer: the local
array of slots, followed by the one-field RefArray and its pointer
member. The caller, not the array, owns the referenced objects. -/
noncomputable section
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

def Template.aggregate (d : Template) : PointerAggregate.Template :=
  ⟨d.cls,d.field,d.ptr⟩

structure Local where
  data : Automatic.Site
  name : String

namespace Local
variable (f : Local) (d : Template)

def extent := f.data.blocks.size

def site : Site :=
  ⟨⟨f.extent+1,0⟩,⟨f.extent+2,0⟩,0,⟨f.extent,0,d.ptr,d.capacity⟩⟩

def named : Scope := {f.data.scope with
  names := (f.data.id,f.data.addr) :: f.data.scope.names
  owned := f.extent :: f.data.scope.owned}

def frame (b : Block) : PointerAggregate.Frame :=
  ⟨f.data.blocks.push (some b),f.named,f.data.rest,f.name⟩

def after (b : Block) := (f.frame b).after d.aggregate f.data.addr

def declaration (d : Template) (name dataId loc useAt : String) := Stmt.seq [.decl ⟨name,d.ty,false⟩
  (.aggregate ⟨d.ty,.prvalue,loc⟩ .braces [
    .cast ⟨d.dataTy,.prvalue,useAt⟩ "ArrayToPointerDecay"
      (.var ⟨.array d.ptr d.capacity,.lvalue,useAt⟩ dataId)])]

def init (loc useAt : String) := declaration d f.name f.data.id loc useAt

variable {f d} {b : Block} {k : Nat} {m : Memory}

theorem frame_size (f : Local) (b : Block) : (f.frame b).bs.size = f.extent + 1 := by
  simp [frame,extent]

theorem size : (f.after d b).blocks.size = f.extent + 3 := by
  simp [after,PointerAggregate.Frame.after,frame_size]

theorem prior (lt : k < f.extent) : (f.after d b).blocks[k]? = f.data.blocks[k]? := by
  unfold extent at lt
  simp [after,PointerAggregate.Frame.after,Array.getElem?_push,frame]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem bufferAt : (f.after d b).blocks[f.extent]? = some (some b) := by
  simp [after,PointerAggregate.Frame.after,Array.getElem?_push,frame,extent]
  omega

theorem bind (sc : m.scopes = (f.after d b).scopes) : m.lookup f.name = .ok (.loc (f.site d).loc) := by
  simp [Memory.lookup,sc,after,PointerAggregate.Frame.after,PointerAggregate.Frame.site,
    LocalAggregate.Site.scheduled,Memory.schedule,LocalAggregate.Site.named,LocalAggregate.Site.loc,
    List.lookup,frame,site,extent]
  rfl

theorem runtime (rt : f.data.before.constantFloor = none) :
    (f.after d b).constantFloor = none := rt

end Local

variable {α : Type}
def storage (d : Template) (E : Element α) (xs : List α) := Pointers.result d.type (xs.map E.loc)

structure Setup (p : Program) (d : Template) (V : View α) (E : Element α) : Prop where
  init : ∀ (f : Local) (xs : List α) (loc useAt : String),
    f.data.id ≠ f.name → f.extent ≠ 0 → f.extent + 3 ≤ 2^31 →
    xs.length = d.capacity → f.data.before.constantFloor = none →
    Exec p (f.init d loc useAt) (f.data.install (storage d E xs)) (f.after d (storage d E xs)) ∧
      V.live (f.after d (storage d E xs)) d (f.site d)
  borrow : ∀ f : Local, ∀ γ xs, V.own γ (f.site d) E xs =
    region γ f.data.addr 0 d.ptr (xs.map E.pointer)

end Theseus.Library.RefArray
