import Theseus.Library.IntList.Calls
import Theseus.Library.IntList.Detach
import Theseus.Library.Initializer

/-! During new-expression evaluation the node is initially automatic.
The record and its two scalar subobjects are followed by three private
constructor parameters. Heap transfer occurs after all three retire. -/
namespace Theseus.Library.IntList

structure Build where
  mem : Memory
  value : Int
  tail : Addr

namespace Build
open Logic Logic.Indexed
variable (f : Build)

def node : Node := ⟨f.mem.blocks.size,f.value⟩
def temporary : Block := {f.node.header with storage := .auto, destructor := none}
def building : Block := {f.temporary with phase := .constructing}
def pending (offset : Nat) (t : Ty) : Block :=
  {storage := .member, size := 1, ty := some t, phase := .reserved,
   position := some (f.node.root,offset), fill := .uninit, cells := ∅}

def payload (k : Nat) := if k = 0 then f.pending 0 .int else f.node.payload (.num f.value)
def pointer (k : Nat) := if k < 2 then f.pending 8 ptrTy else f.node.link (.ptr f.tail)
def blocks (root : Block) (k : Nat) :=
  ((f.mem.blocks.push (some root)).push (some (f.payload k))).push (some (f.pointer k))

def owned : Scope := {owned := [f.node.root]}
def started : Memory := ⟨f.blocks f.building 0,f.owned :: f.mem.scopes⟩
def receiver := Method.self nodeCls f.node.loc
def dataArg := Method.param .int (.num f.value)
def tailArg := Method.param ptrTy (.ptr f.tail)
def params : Scope :=
  {names := [("d1",⟨f.node.root+5,0⟩),("d0",⟨f.node.root+4,0⟩),("this",⟨f.node.root+3,0⟩)],
   owned := [f.node.root+5,f.node.root+4,f.node.root+3]}
def stage (k : Nat) : Memory :=
  ⟨(((f.blocks f.building k).push (some f.receiver)).push (some f.dataArg)).push (some f.tailArg),
   f.params :: f.owned :: f.mem.scopes⟩
def complete : Memory := ⟨Object.holes (f.blocks f.building 2) 3,f.owned :: f.mem.scopes⟩
def registered : Memory := ⟨Object.holes (f.blocks f.temporary 2) 3,
  Memory.schedule f.owned f.node.loc "" :: f.mem.scopes⟩
def allocated : Memory := ⟨Object.holes (f.blocks f.node.header 2) 3,f.mem.scopes⟩

variable {f : Build} {p : Program}

private theorem reserve (space : f.node.root + 6 ≤ 2^31) :
    f.mem.enter.reserve .auto 1 [] .uninit (some nodeTy) =
      .ok (⟨f.mem.blocks.push (some {storage := .auto, size := 1, ty := some nodeTy, fill := .uninit, cells := ∅}),{} :: f.mem.scopes⟩, f.node.loc) := by
  have limit : ¬ f.mem.blocks.size ≥ 2^31 := by
    change ¬ f.node.root ≥ 2^31
    omega
  simp [Memory.reserve,limit]
  rfl

theorem start (nz : f.node.root ≠ 0) (space : f.node.root + 6 ≤ 2^31) :
    f.mem.enter.beginRecord Source.element.fields (some nodeTy) p.records none none false none =
      .ok (f.started,.loc f.node.loc) := by
  let blank : Block := {storage := .auto, size := 1, ty := some nodeTy, fill := .uninit, cells := ∅}
  let before : Memory := ⟨f.mem.blocks.push (some blank),{} :: f.mem.scopes⟩
  let first : Memory := ⟨before.blocks.push (some (f.pending 0 .int)),before.scopes⟩
  let last : Memory := ⟨first.blocks.push (some (f.pending 8 ptrTy)),first.scopes⟩
  have storage : before.storageAt f.node.loc = .ok blank := by
    simp only [Memory.storageAt,Node.loc,nz,↓reduceIte]
    simp [before,show f.node.root = f.mem.blocks.size from rfl]
  have layout : Memory.layout p.records (p.records.length+1) Source.element.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := rfl
  have data : before.reserveMember .int (f.node.root,0) 4 false = .ok (first,f.node.data) := by
    have bound : before.blocks.size = f.node.root+1 := Array.size_push _
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.node.root+1 ≥ 2147483648 by omega]
    rfl
  have ptr : first.reserveMember ptrTy (f.node.root,8) 8 false = .ok (last,f.node.next) := by
    have bound : first.blocks.size = f.node.root+2 := by simp [first,before,node]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.node.root+2 ≥ 2147483648 by omega,ptrTy]
    rfl
  rw [Memory.beginRecord]
  have alloc : f.mem.enter.reserve .auto 1 [] .uninit (some nodeTy) = .ok (before,f.node.loc) :=
    reserve space
  simp only [Memory.retainedMember?,Memory.record,show f.mem.enter.scopes = {} :: f.mem.scopes from rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,alloc,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  simp only [Source.element,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.node.loc.block = f.node.root by rfl,
    Source.data,Source.link,data,ptr,
    show Memory.isBaseSlot ⟨"d2",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d3",ptrTy,false⟩ = false by rfl,Bool.false_eq_true,↓reduceIte]
  simp [last,first,before,node,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Build
end Theseus.Library.IntList
