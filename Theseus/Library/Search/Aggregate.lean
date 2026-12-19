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

theorem prepare (layout : Layout d) (nz : f.bs.size ≠ 0) (room : f.bs.size + 2 ≤ 2^31) :
    (f.site d).destination.beginRecord (Source.cursorRecord d).fields (some d.cursorTy)
      p.records none none false (some (f.site d).loc) =
        .ok (f.started d,.loc (f.site d).loc) := by
  let s := f.site d
  have nz' : s.bs.size ≠ 0 := nz
  change s.destination.beginRecord _ (some (.record s.cls)) _ _ _ _ (some s.loc) = _
  rw [Memory.beginRecord,s.held]
  simp only [Memory.record,show s.destination.scopes = s.named :: s.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout.cursor,s.element nz',s.storage nz',
    Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  rw [ite_eq_left s.owned]
  have add : s.destination.reserveMember d.ptr (f.bs.size,0) 8 false =
      .ok (⟨s.destination.blocks.push (some (f.placeholder d)),s.named :: f.rest⟩,f.cursor.field) := by
    have limit : ¬ s.destination.blocks.size ≥ 2^31 := by
      simp [s,site,LocalAggregate.Site.destination]; omega
    simp [Memory.reserveMember,Template.ptr,Memory.reserve,limit]
    rw [show s.destination.blocks.size = f.bs.size+1 by simp [s,site,LocalAggregate.Site.destination]]
    rfl
  simp only [Source.cursorRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show s.loc.block = f.bs.size by rfl,
    add,layout.pos,Bool.false_eq_true,↓reduceIte]
  simp (disch := omega) [started,stage,s,site,LocalAggregate.Site.destination,
    LocalAggregate.Site.reserved,show (Storage.auto == Storage.auto) = true by rfl,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

theorem write (nz : f.bs.size ≠ 0) :
    (f.started d).initField (.loc (f.site d).loc) ⟨d.posField,d.ptr,false⟩ (.ptr a) =
      .ok (f.initialized d a) := by
  let s := f.site d
  have elem : (f.started d).element s.loc = .ok ((f.shape d).header .constructing) := by
    simp [Memory.element,Memory.storageAt,s,site,LocalAggregate.Site.loc,nz,
      started,stage,OneField.Site.header,Array.getElem?_push]
  have member : (f.started d).member (.loc s.loc) d.posField = .ok (.loc f.cursor.field) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    have found : ((f.shape d).header .constructing).fields.find? (·.id == d.posField) =
        some ⟨d.posField,false,some f.cursor.field,0⟩ := by
      simp [shape,OneField.Site.header,cursor,OneField.Site.field]
    rw [show ((f.shape d).header .constructing).phase = .constructing from rfl]
    simp only [show (Phase.constructing == Phase.reserved) = false from rfl,
      show (Phase.constructing == Phase.ended) = false from rfl,
      show ((f.shape d).header .constructing).elements = none from rfl,
      Bool.false_or,Bool.false_eq_true,↓reduceIte,Option.isSome_none,Pure.pure,Except.pure,found]
  have reserved : (f.started d).element f.cursor.field = .ok (f.placeholder d) := by
    simp [Memory.element,Memory.storageAt,cursor,started,stage,placeholder,Array.getElem_push]
  have put : (f.started d).initScalar f.cursor.field (.ptr a) = .ok (f.initialized d a) := by
    simp only [Memory.initScalar,reserved,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [ite_eq_left (show f.cursor.field.index = 0 ∧ (f.placeholder d).size = 1 ∧
      (f.placeholder d).phase = .reserved ∧ (f.placeholder d).scalarPrefix = none from ⟨rfl,rfl,rfl,rfl⟩)]
    simp (disch := omega) [cursor,started,initialized,stage,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  change (f.started d).initField (.loc s.loc) _ _ = _
  simp only [Memory.initField,member,put,Bind.bind,Except.bind]
  rfl

theorem publish : (f.initialized d a).onExit "" (.loc (f.site d).loc) = f.after d a := by
  have pres : (f.initialized d a).blocks[(f.site d).loc.block]? =
      some (some ((f.shape d).header .constructing)) := by
    simp [initialized,stage,site,LocalAggregate.Site.loc,Array.getElem?_push]
  simp only [Memory.onExit,Memory.markLive,pres,
    show (f.initialized d a).scopes = (f.site d).named :: f.rest from rfl]
  change Memory.mk ((f.initialized d a).blocks.setIfInBounds f.bs.size
    (some ((f.shape d).header .live))) ((f.site d).scheduled :: f.rest) = _
  simp (disch := omega) [after,initialized,stage,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem declare (checked : Matches p d δ) (layout : Layout d) (nz : f.bs.size ≠ 0)
    (room : f.bs.size + 2 ≤ 2^31) (ty : i.ty = d.cursorTy)
    (arg : Eval p (.cast h tag e) (f.started d) (.ptr a) (f.started d)) :
    Exec p (Source.declare f.id d.cursorTy (.aggregate i .braces [.cast h tag e]))
      (f.site d).before (f.after d a) := by
  intro k vs
  have space : (f.site d).bs.size < 2^31 := by change f.bs.size < _; omega
  refine (LocalAggregate.Site.start (args := [.cast h tag e]) (k := k) (vs := vs)
    space ty checked.cursor (prepare layout nz room) ?_ rfl).trans ?_
  · rfl
  refine (LocalAggregate.Site.field (s := f.site d) arg (t := d.ptr) rfl
    (fun _ _ => rfl) (write nz)).trans (LocalAggregate.Site.finish publish ?_)
  simp [Memory.phaseAt,after,site,LocalAggregate.Site.loc,Array.getElem?_push,OneField.Site.header,nz]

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
