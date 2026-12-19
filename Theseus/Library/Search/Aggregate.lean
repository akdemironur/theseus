import Theseus.Library.PointerAggregate
import Theseus.Library.Search.Layout
import Theseus.Library.Search.CursorState
import Theseus.Library.OneField

/-! Initialization of the single pointer in a local Cursor<T,N>.
The initializer sees the name already in scope. -/
namespace Theseus.Library.Search
open Logic Logic.Indexed Logic.Iter

structure Frame where
  bs : Array (Option Block)
  scope : Scope
  rest : List Scope
  id : String

namespace Frame

variable (f : Frame) (d : Template)

def site : LocalAggregate.Site := ⟨f.bs,f.scope,f.rest,f.id,d.cls⟩
def shape : OneField.Site := ⟨d.cls,f.id,d.posField,f.bs.size,f.bs.size+1⟩
def cursor : CursorSite := ⟨⟨f.bs.size,0⟩,⟨f.bs.size+1,0⟩,0⟩

def placeholder : Block :=
  {storage := .member, size := 1, ty := some d.ptr, fill := .uninit, cells := ∅
   phase := .reserved, position := some (f.bs.size,0)}

def ptrValue (a : Addr) := OneField.member f.bs.size 0 d.ptr (.ptr a)

def stage (b : Block) : Memory :=
  ⟨(f.bs.push (some ((f.shape d).header .constructing))).push (some b),(f.site d).named :: f.rest⟩

def started := f.stage d (f.placeholder d)
def initialized (a : Addr) := f.stage d (f.ptrValue d a)
def after (a : Addr) : Memory :=
  ⟨(f.bs.push (some ((f.shape d).header .live))).push (some (f.ptrValue d a)),
    (f.site d).scheduled :: f.rest⟩

variable {f d} {p : Program} {δ : Symbols} {i h : Info} {vs : Stack} {k : Code}
  {a : Addr} {e : Expr} {tag : String} {pos : Position}

def generic (f : Frame) : PointerAggregate.Frame := ⟨f.bs,f.scope,f.rest,f.id⟩

def model (d : Template) : PointerAggregate.Template := ⟨d.cls,d.posField,d.elem⟩

theorem facts (layout : Layout d) : PointerAggregate.Layout (model d) :=
  ⟨layout.cursor,layout.pos⟩

theorem prepare (layout : Layout d) (nz : f.bs.size ≠ 0) (room : f.bs.size + 2 ≤ 2^31) :
    (f.site d).destination.beginRecord (Source.cursorRecord d).fields (some d.cursorTy)
      p.records none none false (some (f.site d).loc) =
        .ok (f.started d,.loc (f.site d).loc) :=
  PointerAggregate.Frame.prepare (p := p) (f := f.generic) (d := model d) (facts layout) nz room

theorem write (nz : f.bs.size ≠ 0) :
    (f.started d).initField (.loc (f.site d).loc) ⟨d.posField,d.ptr,false⟩ (.ptr a) =
      .ok (f.initialized d a) :=
  PointerAggregate.Frame.write (f := f.generic) (d := model d) (a := a) nz

theorem publish : (f.initialized d a).onExit "" (.loc (f.site d).loc) = f.after d a :=
  PointerAggregate.Frame.publish (f := f.generic) (d := model d) (a := a)

theorem declare (checked : Matches p d δ) (layout : Layout d) (nz : f.bs.size ≠ 0)
    (room : f.bs.size + 2 ≤ 2^31) (ty : i.ty = d.cursorTy)
    (arg : Eval p (.cast h tag e) (f.started d) (.ptr a) (f.started d)) :
    Exec p (Source.declare f.id d.cursorTy (.aggregate i .braces [.cast h tag e]))
      (f.site d).before (f.after d a) :=
  PointerAggregate.Frame.declare (p := p) (f := f.generic) (d := model d) checked.cursor (facts layout) nz room ty arg

theorem cursorAt (nz : f.bs.size ≠ 0) (rt : (f.after d pos.addr).constantFloor = none)
    (scalar : pos.owner.ty = d.elem) (extent : pos.owner.size = d.capacity) :
    CursorAt (f.after d pos.addr) d f.cursor pos ((f.shape d).header .live) (f.ptrValue d pos.addr) := by
  refine ⟨⟨nz,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,rfl,?_,
    ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,scalar,extent⟩
  · simp [cursor,after,Array.getElem?_push]
  · refine ⟨⟨d.posField,false,some f.cursor.field,0⟩,?_,rfl⟩
    simp [shape,OneField.Site.header,cursor,OneField.Site.field]
  · simp [cursor,after,Array.getElem_push]

end Frame
end Theseus.Library.Search
