import Theseus.Library.Queue.Contract
import Theseus.Library.Queue.Access
import Theseus.Library.Method

/-! Intermediate states of automatic IntQueue construction. The root is
followed by four member blocks and three by-value parameters. Stage k
has initialized exactly the first k fields in declaration order. -/

namespace Theseus.Library.Queue.Fresh
open Logic Logic.Indexed Circular

variable (f : Fresh) (n : Nat)

def building := {f.site.header with phase := Phase.constructing}

/-- The layout identifies the scalar destination. Each constructor proof
provides its own active receiver and write in its own call frame. -/
theorem initializeField {m out : Memory} {v : Value} (u : Field)
    (active : m.element f.site.loc = .ok f.building)
    (write : m.initScalar (u.addr f.site) v = .ok out) :
    m.initField (.loc f.site.loc) ⟨u.id,u.ty,false⟩ v = .ok out := by
  have field : m.member (.loc f.site.loc) u.id = .ok (.loc (u.addr f.site)) := by
    simp only [Memory.member,Memory.recordAt,active,Bind.bind,Except.bind]
    cases u <;> rfl
  cases u <;> simp only [Memory.initField,field,write,Bind.bind,Except.bind] <;> rfl

def pending (u : Field) : Block :=
  {storage := .member, phase := .reserved, ty := some u.ty, size := 1,
   fill := .uninit, cells := ∅, position := some (f.bs.size,u.offset)}

def fieldAt (k : Nat) (u : Field) : Block :=
  if u.number ≤ k then u.image f.site (Buffer.borrow [] n) else f.pending u

def objects (root : Block) (k : Nat) : Object.StorageMap :=
  ((((f.bs.push (some root)).push (some (f.fieldAt n k .data))).push
    (some (f.fieldAt n k .capacity))).push (some (f.fieldAt n k .head))).push
    (some (f.fieldAt n k .count))

def started : Memory := ⟨f.objects 0 f.building 0,f.named :: f.rest⟩

def receiver := Method.self cls f.site.loc
def pointer := Method.param (.ptr .int) (.ptr f.base)
def lengthArg := Method.param .int (.num n)

def paramScope : Scope :=
  {names := [("d1",⟨f.bs.size+7,0⟩),("d0",⟨f.bs.size+6,0⟩),("this",⟨f.bs.size+5,0⟩)],
   owned := [f.bs.size+7,f.bs.size+6,f.bs.size+5]}

def stage (k : Nat) : Memory :=
  let bs := f.objects n f.building k
  ⟨((bs.push (some f.receiver)).push (some f.pointer)).push (some (lengthArg n)),
   f.paramScope :: f.named :: f.rest⟩

def allocated (root : Block) : Object.StorageMap :=
  (((f.objects n root 4).push none).push none).push none

def completed : Memory := ⟨f.allocated n f.building,f.named :: f.rest⟩

def after : Memory := ⟨f.allocated n f.site.header,f.scheduled :: f.rest⟩

theorem constructed : Constructed f (f.after n) := by
  refine ⟨rfl,by simp [after,allocated,objects],?_,?_⟩
  · intro j lt
    simp only [after,allocated,objects,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  · intro j lo hi
    simp only [after,allocated,objects,Array.getElem?_push,Array.size_push] at hi ⊢
    repeat' first | rfl | omega | split

theorem after_root : (f.after n).blocks[f.site.root]? = some (some f.site.header) := by
  simp only [after,allocated,objects,site,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem after_field (u : Field) (cells : List Int) :
    (f.after n).blocks[(u.addr f.site).block]? =
      some (some (u.image f.site (Buffer.borrow cells n))) := by
  cases u <;> simp only [after,allocated,objects,site,Field.addr,Field.number,
    Array.getElem?_push,Array.size_push]
  all_goals repeat' first | rfl | omega | split

variable {f n} {p : Program}

theorem before_bound (r : Range f.before f.base n) : f.base.block < f.bs.size := by
  obtain ⟨_,h,_⟩ := r.allocated
  exact (Array.getElem?_eq_some_iff.mp h).choose

theorem nz (r : Range f.before f.base n) : f.bs.size ≠ 0 :=
  Nat.ne_of_gt (Nat.zero_lt_of_lt (before_bound r))

theorem ready (r : Range f.before f.base n) (cells : List Int) :
    Ready (f.after n) f.site (Buffer.borrow cells n) := by
  refine ⟨⟨before_bound r,f.after_root n,fun u => ⟨_,f.after_field n u cells⟩⟩,?_⟩
  intro u
  exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (u.address f.site).1),f.after_field n u cells,
    Nat.zero_lt_one,rfl,rfl,rfl,rfl,u.typed _ _,r.runtime⟩

theorem after_range (r : Range f.before f.base n) : Range (f.after n) f.base n := by
  obtain ⟨b,h,rest⟩ := r.allocated
  exact ⟨r.nz,⟨b,((f.constructed n).prior _ (before_bound r)).trans h,rest⟩,r.runtime⟩

theorem reserve (budget : f.bs.size + 8 ≤ 2^31) :
    f.before.reserveLocal f.binding = .ok (f.destination,f.site.loc) := by
  have limit : ¬ f.before.blocks.size ≥ 2^31 := by change ¬ f.bs.size ≥ 2^31; omega
  simp [Memory.reserveLocal,binding,Memory.reserve,limit,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

private theorem reserve_member {m : Memory} (u : Field) {bytes : Nat}
    (size : m.blocks.size = f.bs.size + u.number) (budget : f.bs.size + 8 ≤ 2^31) :
    m.reserveMember u.ty (f.bs.size,u.offset) bytes false =
      .ok (⟨m.blocks.push (some (f.pending u)),m.scopes⟩,u.addr f.site) := by
  have upper : u.number ≤ 4 := by cases u <;> decide
  have limit : ¬ m.blocks.size ≥ 2^31 := by omega
  cases u <;> simp [Field.ty,Memory.reserveMember,Memory.reserve,limit] <;> rw [size] <;> rfl

set_option maxHeartbeats 650000 in
theorem start (r : Range f.before f.base n) (budget : f.bs.size + 8 ≤ 2^31) :
    f.destination.beginRecord Source.record.fields (some ty) p.records none none false
      (some f.site.loc) = .ok (f.started,.loc f.site.loc) := by
  have elem : f.destination.element f.site.loc = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,destination,Site.loc,site,nz r,reserved]
  have storage : f.destination.storageAt f.site.loc = .ok f.reserved := by
    simp [Memory.storageAt,destination,Site.loc,site,nz r]
  have held : f.destination.retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,Site.loc,site,destination,reserved]
  rw [Memory.beginRecord,held]
  have layout : Memory.layout p.records (p.records.length+1) Source.record.fields =
      .ok ⟨24,8,[(0,8),(8,4),(12,4),(16,4)]⟩ := rfl
  simp only [Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some ty && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.site.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let add := fun (m : Memory) (u : Field) => Memory.mk (m.blocks.push (some (f.pending u))) m.scopes
  let d := add f.destination .data
  let c := add d .capacity
  let h := add c .head
  have data : f.destination.reserveMember (.ptr .int) (f.bs.size,0) 8 false =
      .ok (d,Field.data.addr f.site) :=
    reserve_member .data (by simp [destination,Field.number]) budget
  have cap : d.reserveMember .int (f.bs.size,8) 4 false =
      .ok (c,Field.capacity.addr f.site) :=
    reserve_member .capacity (by simp [d,add,destination,Field.number]) budget
  have head : c.reserveMember .int (f.bs.size,12) 4 false =
      .ok (h,Field.head.addr f.site) :=
    reserve_member .head (by simp [c,d,add,destination,Field.number]) budget
  have count : h.reserveMember .int (f.bs.size,16) 4 false =
      .ok (add h .count,Field.count.addr f.site) :=
    reserve_member .count (by simp [h,c,d,add,destination,Field.number]) budget
  simp only [Source.record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.data,Source.capacity,Source.head,Source.count,data,cap,head,count,
    show Memory.isBaseSlot ⟨"d2",.ptr .int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d3",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d4",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d5",.int,false⟩ = false by rfl,Bool.false_eq_true,↓reduceIte]
  simp [h,c,d,add,destination,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Theseus.Library.Queue.Fresh
