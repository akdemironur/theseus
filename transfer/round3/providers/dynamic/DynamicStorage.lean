import DynamicHeap
import Theseus.Framework.PairConstructor

noncomputable section
namespace Transfer.Dynamic

open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

structure FreshSite where
  id : String
  bs : Object.StorageMap
  sc : Scope
  rest : List Scope

namespace FreshSite
variable (f : FreshSite)

def before : Memory := ⟨f.bs,f.sc :: f.rest⟩
def item : Item := ⟨f.id,f.bs.size,shape.initial f.bs.size⟩
def binding : Param := ⟨f.id,.record shape.name,false⟩
def addr := loc f.bs.size
def named : Scope :=
  {f.sc with names := (f.id,f.addr) :: f.sc.names,owned := f.bs.size :: f.sc.owned}
def reserved : Block :=
  {storage := .auto,size := 1,ty := some (.record shape.name),phase := .reserved,fill := .uninit,
   cells := ∅,localDecl := some f.id}
def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩
def pending (off : Nat) : Block :=
  {storage := .member,phase := .reserved,ty := some (.ptr .int),size := 1,
   fill := .uninit,cells := ∅,position := some (f.bs.size,off)}
def add (m : Memory) (off : Nat) : Memory := ⟨m.blocks.push (some (f.pending off)),m.scopes⟩

def image (ph : Phase) (l r : Block) : Memory :=
  ⟨((f.bs.push (some (header f.item ph))).push (some l)).push (some r),f.named :: f.rest⟩
def active (l r : Block) := f.image .constructing l r
def start := f.active (f.pending 0) (f.pending 8)
def first := f.active (member f.bs.size 0 none) (f.pending 8)
def both := f.active (member f.bs.size 0 none) (member f.bs.size 8 none)
def after : Memory :=
  ⟨(((f.bs.push (some (header f.item .live))).push (some (member f.bs.size 0 none))).push
     (some (member f.bs.size 8 none))).push none,Memory.schedule f.named f.addr shape.dtor :: f.rest⟩

def lhs : Param := ⟨leftName,.ptr .int,false⟩
def rhs : Param := ⟨rightName,.ptr .int,false⟩

variable {f} {p : Program}

theorem reserve (budget : f.bs.size + 4 ≤ 2^31) :
    f.before.reserveLocal f.binding = .ok (f.destination,f.addr) := by
  have limit : ¬ f.before.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,binding,Memory.reserve,limit]
  rfl

theorem reserveMember {m : Memory} {off : Nat}
    (room : m.blocks.size < 2^31) :
    m.reserveMember (.ptr .int) (f.bs.size,off) 8 false =
      .ok (f.add m off,loc m.blocks.size) := by
  simp [Memory.reserveMember, Memory.reserve, Nat.not_le.mpr room]
  rfl

theorem beginRecord (nz : f.bs.size ≠ 0) (budget : f.bs.size + 4 ≤ 2^31) :
    f.destination.beginRecord [lhs,rhs] (some (.record shape.name)) p.records none none false
      (some f.addr) = .ok (f.start,.loc f.addr) := by
  have elem : f.destination.element f.addr = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,destination,addr,loc,nz,reserved]
  have storage : f.destination.storageAt f.addr = .ok f.reserved := by
    simp [Memory.storageAt,destination,addr,loc,nz]
  have held : f.destination.retainedMember? (some f.addr) = none := by
    simp [Memory.retainedMember?,addr,loc,destination,reserved]
  rw [Memory.beginRecord,held]
  have abi : Memory.layout p.records (p.records.length+1) [lhs,rhs] =
      .ok ⟨16,8,[(0,8),(8,8)]⟩ := rfl
  simp only [Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,abi,elem,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  have dest : (f.addr.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some (.record shape.name) && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.addr.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let mid := f.add f.destination 0
  have left : f.destination.reserveMember (.ptr .int) (f.bs.size,0) 8 false =
      .ok (mid,loc f.destination.blocks.size) :=
    reserveMember (by simp [destination]; omega)
  have right : mid.reserveMember (.ptr .int) (f.bs.size,8) 8 false =
      .ok (f.add mid 8,loc mid.blocks.size) :=
    reserveMember (by simp [mid,add,destination]; omega)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.addr.block = f.bs.size by rfl,
    lhs,rhs,left,right,show Memory.isBaseSlot ⟨leftName,.ptr .int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨rightName,.ptr .int,false⟩ = false by rfl,Bool.false_eq_true,↓reduceIte]
  simp [mid,add,destination,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

theorem direct {l r : Block} (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    Direct (f.active l r) f.addr (header f.item .constructing) shape.name := by
  refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inr (.inr rfl),rfl,rfl,rfl,rt⟩
  simp [active,image,addr,loc,Array.getElem?_push]
  intro impossible; omega

end FreshSite
end Transfer.Dynamic
