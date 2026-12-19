import Theseus.Library.Mini.TrackedCount
import Theseus.Library.Initializer

/-! A tracked new-expression constructs the object in a temporary
scope before transferring it to dynamic storage. The two scalar
members occupy distinct slots from the start of construction. -/
namespace Theseus.Library.Mini.Tracked

/-- A new-expression uses a fresh temporary scope. For a declaration the
placement instead records the local name and the enclosing runtime scope. -/
abbrev Placement := Option (String × Scope)

structure Build (placement : Placement := none) where
  m : Memory
  q : Plan
  value : Int

namespace Build
open Logic Logic.Indexed

variable {place : Placement} (f : Build place)

def planPtr := Ty.ptr planTy
def x : Item := ⟨f.m.blocks.size,f.value⟩
def temporary : Block :=
  {f.x.header .live with storage := .auto, destructor := none, localDecl := place.map Prod.fst}
def building : Block := {f.temporary with phase := .constructing}
def pending (offset : Nat) (t : Ty) : Block :=
  {storage := .member, size := 1, ty := some t, phase := .reserved,
   position := some (f.x.root,offset), fill := .uninit, cells := ∅}
def payload (k : Nat) := if k = 0 then f.pending 0 .int else
  OneField.member f.x.root 0 .int (.num f.value)
def pointer (k : Nat) := if k < 2 then f.pending 8 planPtr else
  OneField.member f.x.root 8 planPtr (.ptr f.q.loc)
def blocks (root : Block) (k : Nat) :=
  ((f.m.blocks.push (some root)).push (some (f.payload k))).push (some (f.pointer k))

def owned : Scope :=
  {(place.map Prod.snd).getD {owned := [f.x.root]} with constantStart := none}
def stage (k : Nat) : Memory := ⟨f.blocks f.building k,f.owned :: f.m.scopes⟩
abbrev started := f.stage 0
/-- Private slots comprise the receiver and any value parameter or
nested charge receiver. A pure move needs only the receiver. -/
def complete (count : Nat := 2) := Method.padded (f.stage 2) count
def registered (count : Nat := 2) : Memory := ⟨Object.holes (f.blocks f.temporary 2) count,
  Memory.schedule f.owned f.x.loc trackedDtorName :: f.m.scopes⟩
def allocated (count : Nat := 2) : Memory := ⟨Object.holes (f.blocks (f.x.header .live) 2) count,f.m.scopes⟩

@[simp] theorem size (k : Nat) : (f.stage k).blocks.size = f.m.blocks.size+3 := by
  simp [stage,blocks]

theorem prior (k j : Nat) (lt : j < f.m.blocks.size) :
    (f.stage k).blocks[j]? = f.m.blocks[j]? := by
  simp only [stage,blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem direct (k : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    Method.Direct (f.stage k) f.x.loc f.building trackedCls := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  simp only [stage,blocks,Item.loc,x,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

variable {f : Build} {p : Program}

private theorem reserve (space : f.x.root + 3 ≤ 2^31) :
    f.m.enter.reserve .auto 1 [] .uninit (some trackedTy) =
      .ok (⟨f.m.blocks.push (some {storage := .auto, size := 1, ty := some trackedTy, fill := .uninit, cells := ∅}),{} :: f.m.scopes⟩, f.x.loc) := by
  have limit : ¬ f.m.blocks.size ≥ 2^31 := by
    change ¬ f.x.root ≥ 2^31
    omega
  simp [Memory.reserve,Memory.enter,limit]
  rfl

theorem start (nz : f.x.root ≠ 0) (space : f.x.root + 3 ≤ 2^31) :
    f.m.enter.beginRecord Source.trackedRecord.fields (some trackedTy) p.records none none false none =
      .ok (f.started,.loc f.x.loc) := by
  let blank : Block := {storage := .auto, size := 1, ty := some trackedTy, fill := .uninit, cells := ∅}
  let before : Memory := ⟨f.m.blocks.push (some blank),{} :: f.m.scopes⟩
  let first : Memory := ⟨before.blocks.push (some (f.pending 0 .int)),before.scopes⟩
  let last : Memory := ⟨first.blocks.push (some (f.pending 8 planPtr)),first.scopes⟩
  have storage : before.storageAt f.x.loc = .ok blank := by
    simp only [Memory.storageAt,Item.loc,nz,↓reduceIte]
    simp [before,show f.x.root = f.m.blocks.size from rfl]
  have layout : Memory.layout p.records (p.records.length+1) Source.trackedRecord.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := rfl
  have data : before.reserveMember .int (f.x.root,0) 4 false = .ok (first,f.x.payload) := by
    have bound : before.blocks.size = f.x.root+1 := Array.size_push _
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.x.root+1 ≥ 2147483648 by omega]
    rfl
  have ptr : first.reserveMember (.ptr planTy) (f.x.root,8) 8 false = .ok (last,f.x.plan) := by
    have bound : first.blocks.size = f.x.root+2 := by simp [first,before,x]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.x.root+2 ≥ 2147483648 by omega,planTy]
    rfl
  rw [Memory.beginRecord]
  have alloc : f.m.enter.reserve .auto 1 [] .uninit (some trackedTy) = .ok (before,f.x.loc) :=
    reserve space
  simp only [Memory.retainedMember?,Memory.record,show f.m.enter.scopes = {} :: f.m.scopes from rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,alloc,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  simp only [Source.trackedRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.x.loc.block = f.x.root by rfl,
    Source.value,Source.itemPlan,data,ptr,
    show Memory.isBaseSlot ⟨"d5",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d6",.ptr planTy,false⟩ = false by rfl,Bool.false_eq_true,↓reduceIte]
  simp [last,first,before,x,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Build
end Theseus.Library.Mini.Tracked
