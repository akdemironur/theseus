import Theseus.Library.Ring.CtorLayout

/-! Reserve all five actual members using the linked record layout.
The empty popper has its own lifetime even though its byte extent
in the parent layout is zero. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed
variable {p : Program} {f : Fresh} {n : Nat}

private theorem reserve_member {m : Memory} (u : Field)
    (size : m.blocks.size = f.bs.size + (u.number+1)) (budget : f.bs.size + 10 ≤ 2^31) :
    m.reserveMember u.ty (f.bs.size,u.offset) 8 false =
      .ok (⟨m.blocks.push (some (u.pending f)),m.scopes⟩,u.addr f) := by
  have upper := u.bounded
  have limit : ¬ m.blocks.size ≥ 2^31 := by omega
  cases u <;> simp [Field.ty,Memory.reserveMember,Memory.reserve,limit] <;> rw [size] <;> rfl

set_option maxHeartbeats 600000 in
theorem start (link : Header.Linked library p) (r : Range f.before f.base n)
    (budget : f.bs.size + 10 ≤ 2^31) :
    f.tempReady.beginRecord Source.ringRecord.fields (some (.record ringName)) p.records
      none none false (some f.site.loc) = .ok (f.started,.loc f.site.loc) := by
  have atRoot : f.tempReady.blocks[f.site.loc.block]? = some (some f.reserved) := by
    simp [tempReady,destination,site,atSlot,Array.getElem?_push]
  have elem : f.tempReady.element f.site.loc = .ok f.reserved := by
    simp only [Memory.element,Memory.storageAt,atRoot,show f.site.loc.block ≠ 0 from nz r,↓reduceIte]
    rfl
  have storage : f.tempReady.storageAt f.site.loc = .ok f.reserved := by
    simp only [Memory.storageAt,atRoot,show f.site.loc.block ≠ 0 from nz r,↓reduceIte]
  have held : f.tempReady.retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,atRoot,reserved]
  rw [Memory.beginRecord,held]
  simp only [Memory.record,show f.tempReady.scopes = f.registered :: f.sc :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Source.ctor_layout link,elem,storage,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && f.reserved.phase == Phase.reserved &&
      f.reserved.ty == some (.record ringName) && (f.reserved.storage == Storage.member ||
      f.registered.owned.contains f.site.loc.block)) = true := by
    change (true && [f.bs.size+1,f.bs.size].contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let add := fun (m : Memory) (u : Field) => Memory.mk (m.blocks.push (some (u.pending f))) m.scopes
  let d := add f.tempReady .data
  let s := add d .used
  let c := add s .limit
  let h := add c .front
  have data : f.tempReady.reserveMember (.ptr .int) (f.bs.size,0) 8 false =
      .ok (d,Field.data.addr f) :=
    reserve_member .data (by simp [tempReady,destination,Field.number]) budget
  have used : d.reserveMember .ulong (f.bs.size,8) 8 false =
      .ok (s,Field.used.addr f) :=
    reserve_member .used (by simp [d,add,tempReady,destination,Field.number]) budget
  have cap : s.reserveMember .ulong (f.bs.size,16) 8 false =
      .ok (c,Field.limit.addr f) :=
    reserve_member .limit (by simp [s,d,add,tempReady,destination,Field.number]) budget
  have front : c.reserveMember .ulong (f.bs.size,24) 8 false =
      .ok (h,Field.front.addr f) :=
    reserve_member .front (by simp [c,s,d,add,tempReady,destination,Field.number]) budget
  have pop : h.reserveMember (.record popperName) (f.bs.size,0) 0 false =
      .ok (⟨h.blocks.push (some (f.popper .reserved false)),h.scopes⟩,f.site.popper) := by
    have size : h.blocks.size = f.bs.size + 6 := by simp [h,c,s,d,add,tempReady,destination]
    have limit : ¬ h.blocks.size ≥ 2^31 := by omega
    simp [Memory.reserveMember,Memory.reserve,limit]
    rw [size]
    rfl
  simp only [Source.ringRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.dataField,Source.usedField,Source.limitField,Source.frontField,Source.popperField,
    data,used,cap,front,pop,
    show Memory.isBaseSlot ⟨dataId,.ptr .int,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨sizeId,.ulong,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨capacityId,.ulong,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨headId,.ulong,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨popperId,.record popperName,false⟩ = false by decide +kernel,
    Bool.false_eq_true,↓reduceIte]
  simp [h,c,s,d,add,tempReady,destination,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Theseus.Library.Ring.Fresh
