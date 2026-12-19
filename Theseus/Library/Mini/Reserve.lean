import Theseus.Library.Mini.Construction

/-! Resolve the automatic class destination and reserve each member, in
declaration order, using the machine's record layout computation. -/
namespace Theseus.Library.Mini.Fresh
open Logic Logic.Indexed

variable {f : Fresh} {p : Program}

private theorem reserve_member {m : Memory} (u : Column) {bytes : Nat}
    (size : m.blocks.size = f.bs.size + u.number) (budget : f.bs.size + 6 ≤ 2^31) :
    m.reserveMember u.field.ty (f.bs.size,u.offset) bytes false =
      .ok (⟨m.blocks.push (some (u.pending f.site)),m.scopes⟩,u.addr f.site) := by
  have upper : u.number ≤ 4 := by cases u <;> decide
  have limit : ¬ m.blocks.size ≥ 2^31 := by omega
  cases u <;> simp [Column.field,Source.plan,Source.data,Source.count,Source.capacity,tableTy,
    Memory.reserveMember,Memory.reserve,limit] <;> rw [size] <;> rfl

set_option maxHeartbeats 650000 in
theorem beginRecord (nz : f.bs.size ≠ 0) (budget : f.bs.size + 6 ≤ 2^31) :
    f.destination.beginRecord Source.record.fields (some ty) p.records none none false
      (some f.site.loc) = .ok (f.started,.loc f.site.loc) := by
  have elem : f.destination.element f.site.loc = .ok f.reserved := by
    simp [Memory.element,Memory.storageAt,destination,Site.loc,site,nz,reserved]
  have storage : f.destination.storageAt f.site.loc = .ok f.reserved := by
    simp [Memory.storageAt,destination,Site.loc,site,nz]
  have held : f.destination.retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,Site.loc,site,destination,reserved]
  rw [Memory.beginRecord,held]
  have layout : Memory.layout p.records (p.records.length+1) Source.record.fields =
      .ok ⟨24,8,[(0,8),(8,8),(16,4),(20,4)]⟩ := rfl
  simp only [Memory.record,show f.destination.scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some ty && (f.reserved.storage == Storage.member ||
      f.named.owned.contains f.site.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let add := fun (m : Memory) (u : Column) => Memory.mk (m.blocks.push (some (u.pending f.site))) m.scopes
  let first := add f.destination .plan
  let second := add first .data
  let third := add second .count
  have plan : f.destination.reserveMember (.ptr planTy) (f.bs.size,0) 8 false =
      .ok (first,Column.plan.addr f.site) :=
    reserve_member .plan (by simp [destination,Column.number]) budget
  have data : first.reserveMember tableTy (f.bs.size,8) 8 false =
      .ok (second,Column.data.addr f.site) :=
    reserve_member .data (by simp [first,add,destination,Column.number]) budget
  have count : second.reserveMember .int (f.bs.size,16) 4 false =
      .ok (third,Column.count.addr f.site) :=
    reserve_member .count (by simp [second,first,add,destination,Column.number]) budget
  have capacity : third.reserveMember .int (f.bs.size,20) 4 false =
      .ok (add third .capacity,Column.capacity.addr f.site) :=
    reserve_member .capacity (by simp [third,second,first,add,destination,Column.number]) budget
  simp only [Source.record,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.plan,Source.data,Source.count,Source.capacity,plan,data,count,capacity,
    show Memory.isBaseSlot ⟨"d12",.ptr planTy,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d13",tableTy,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d14",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d15",.int,false⟩ = false by rfl,Bool.false_eq_true,↓reduceIte]
  simp [third,second,first,add,destination,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Theseus.Library.Mini.Fresh
