import Theseus.Framework.Select
import Theseus.Library.Method
import Theseus.Library.Initializer

/-! A scalar allocation of a standard-layout record containing an int
    followed by a pointer. The two formal names, both members, the class,
    constructor, pointee and expression metadata are inputs. -/
namespace Theseus.Framework.Pair
open Logic Library

structure Schema where
  cls : String
  ctor : String
  pointee : Ty
  first : String
  last : String
  valueArg : String
  pointerArg : String
  readValue : Info
  valueSite : Info
  readPointer : Info
  pointerSite : Info

namespace Schema
variable (q : Schema)
def ty := Ty.record q.cls
def ptr := Ty.ptr q.pointee
def data : Param := ⟨q.first,.int,false⟩
def link : Param := ⟨q.last,q.ptr,false⟩
def element : Record := {name := q.cls, fields := [q.data,q.link]}
def lhs := Expr.cast q.readValue "LValueToRValue" (.var q.valueSite q.valueArg)
def rhs := Expr.cast q.readPointer "LValueToRValue" (.var q.pointerSite q.pointerArg)
def definition : Func := ⟨q.ctor,
  [⟨"this",.ptr q.ty,false⟩,⟨q.valueArg,.int,false⟩,⟨q.pointerArg,q.ptr,false⟩],.void,
  .seq [.fieldInit q.data q.lhs,.fieldInit q.link q.rhs,.block []],true⟩
structure Valid : Prop where
  members : q.last ≠ q.first
  params : q.valueArg ≠ q.pointerArg
  left : "this" ≠ q.valueArg
  right : "this" ≠ q.pointerArg
  explicit : (match q.ctor.toList with | '{' :: '}' :: cs => String.ofList cs | _ => q.ctor) = q.ctor
  named : q.ctor.isEmpty = false
  dataName : Memory.isBaseSlot q.data = false
  linkName : Memory.isBaseSlot q.link = false
  layout : ∀ rs, Memory.layout rs (rs.length+1) q.element.fields = .ok ⟨16,8,[(0,4),(8,8)]⟩
end Schema

structure PairStorage where
  schema : Schema
  root : Nat
namespace PairStorage
variable (u : PairStorage)
def loc : Addr := ⟨u.root,0⟩
def data : Addr := ⟨u.root+1,0⟩
def next : Addr := ⟨u.root+2,0⟩
def header : Block :=
  { storage := .dynamic false, size := 1, ty := some u.schema.ty, fill := .uninit, cells := ∅,
    recordBytes := 16, destructor := some "",
    fields := [⟨u.schema.first,false,some u.data,0⟩,⟨u.schema.last,false,some u.next,8⟩] }
def member (offset : Nat) (t : Ty) (v : Value) : Block :=
  { storage := .member, size := 1, ty := some t, fill := .uninit
    position := some (u.root,offset), cells := (∅ : Std.TreeMap Nat Value).insert 0 v }
def payload (v : Value) := u.member 0 .int v
def link (v : Value) := u.member 8 u.schema.ptr v
end PairStorage

structure Allocation where
  schema : Schema
  mem : Memory
  value : Int
  tail : Addr

namespace Allocation
open Logic Logic.Indexed
variable (f : Allocation)

def object : PairStorage := ⟨f.schema,f.mem.blocks.size⟩
def temporary : Block := {f.object.header with storage := .auto, destructor := none}
def building : Block := {f.temporary with phase := .constructing}
def pending (offset : Nat) (t : Ty) : Block :=
  {storage := .member, size := 1, ty := some t, phase := .reserved,
   position := some (f.object.root,offset), fill := .uninit, cells := ∅}

def payload (k : Nat) := if k = 0 then f.pending 0 .int else f.object.payload (.num f.value)
def pointer (k : Nat) := if k < 2 then f.pending 8 f.schema.ptr else f.object.link (.ptr f.tail)
def blocks (root : Block) (k : Nat) :=
  ((f.mem.blocks.push (some root)).push (some (f.payload k))).push (some (f.pointer k))

def owned : Scope := {owned := [f.object.root]}
def started : Memory := ⟨f.blocks f.building 0,f.owned :: f.mem.scopes⟩
def receiver := Method.self f.schema.cls f.object.loc
def dataArg := Method.param .int (.num f.value)
def tailArg := Method.param f.schema.ptr (.ptr f.tail)
def params : Scope :=
  {names := [(f.schema.pointerArg,⟨f.object.root+5,0⟩),(f.schema.valueArg,⟨f.object.root+4,0⟩),("this",⟨f.object.root+3,0⟩)],
   owned := [f.object.root+5,f.object.root+4,f.object.root+3]}
def stage (k : Nat) : Memory :=
  ⟨(((f.blocks f.building k).push (some f.receiver)).push (some f.dataArg)).push (some f.tailArg),
   f.params :: f.owned :: f.mem.scopes⟩
def complete : Memory := ⟨Object.holes (f.blocks f.building 2) 3,f.owned :: f.mem.scopes⟩
def registered : Memory := ⟨Object.holes (f.blocks f.temporary 2) 3,
  Memory.schedule f.owned f.object.loc "" :: f.mem.scopes⟩
def allocated : Memory := ⟨Object.holes (f.blocks f.object.header 2) 3,f.mem.scopes⟩

variable {f : Allocation} {p : Program}

private theorem reserve (space : f.object.root + 6 ≤ 2^31) :
    f.mem.enter.reserve .auto 1 [] .uninit (some f.schema.ty) =
      .ok (⟨f.mem.blocks.push (some {storage := .auto, size := 1, ty := some f.schema.ty, fill := .uninit, cells := ∅}),{} :: f.mem.scopes⟩, f.object.loc) := by
  have limit : ¬ f.mem.blocks.size ≥ 2^31 := by
    change ¬ f.object.root ≥ 2^31
    omega
  simp [Memory.reserve,Memory.enter,limit]
  rfl

theorem start (valid : f.schema.Valid) (nz : f.object.root ≠ 0) (space : f.object.root + 6 ≤ 2^31) :
    f.mem.enter.beginRecord f.schema.element.fields (some f.schema.ty) p.records none none false none =
      .ok (f.started,.loc f.object.loc) := by
  let blank : Block := {storage := .auto, size := 1, ty := some f.schema.ty, fill := .uninit, cells := ∅}
  let before : Memory := ⟨f.mem.blocks.push (some blank),{} :: f.mem.scopes⟩
  let first : Memory := ⟨before.blocks.push (some (f.pending 0 .int)),before.scopes⟩
  let last : Memory := ⟨first.blocks.push (some (f.pending 8 f.schema.ptr)),first.scopes⟩
  have storage : before.storageAt f.object.loc = .ok blank := by
    simp only [Memory.storageAt,PairStorage.loc,nz,↓reduceIte]
    simp [before,show f.object.root = f.mem.blocks.size from rfl]
  have layout : Memory.layout p.records (p.records.length+1) f.schema.element.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := valid.layout _
  have data : before.reserveMember .int (f.object.root,0) 4 false = .ok (first,f.object.data) := by
    have bound : before.blocks.size = f.object.root+1 := Array.size_push _
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.object.root+1 ≥ 2147483648 by omega]
    rfl
  have ptr : first.reserveMember f.schema.ptr (f.object.root,8) 8 false = .ok (last,f.object.next) := by
    have bound : first.blocks.size = f.object.root+2 := by simp [first,before,object]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.object.root+2 ≥ 2147483648 by omega,Schema.ptr]
    rfl
  rw [Memory.beginRecord]
  have alloc : f.mem.enter.reserve .auto 1 [] .uninit (some f.schema.ty) = .ok (before,f.object.loc) :=
    reserve space
  simp only [Memory.retainedMember?,Memory.record,show f.mem.enter.scopes = {} :: f.mem.scopes from rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,alloc,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  simp only [Schema.element,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.object.loc.block = f.object.root by rfl,
    Schema.data,Schema.link,data,ptr,
    (show Memory.isBaseSlot ⟨f.schema.first,.int,false⟩ = false from valid.dataName),
    (show Memory.isBaseSlot ⟨f.schema.last,f.schema.ptr,false⟩ = false from valid.linkName),Bool.false_eq_true,↓reduceIte]
  simp [last,first,before,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Allocation
end Theseus.Framework.Pair
