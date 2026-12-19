import Theseus.Library.Mini.PlanFields

/-! The plan constructor requires a named class destination with three
distinct, initially reserved, scalar members. -/
namespace Theseus.Library.Mini.LocalPlan
variable {f : Fresh} {p : Program}

theorem beginRecord (nz : f.bs.size ≠ 0) (space : f.bs.size + 5 ≤ 2^31) :
    (f.dest planTy).beginRecord Source.planRecord.fields (some planTy) p.records none none false
      (some f.site.loc) = .ok (stage f 0,.loc f.site.loc) := by
  have elem : (f.dest planTy).element f.site.loc = .ok (f.blank planTy) := by
    simp [Memory.element,Memory.storageAt,Fresh.dest,Site.loc,Fresh.site,nz,Fresh.blank,Fresh.reserved]
  have storage : (f.dest planTy).storageAt f.site.loc = .ok (f.blank planTy) := by
    simp [Memory.storageAt,Fresh.dest,Site.loc,Fresh.site,nz]
  have held : (f.dest planTy).retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,Site.loc,Fresh.site,Fresh.dest,Fresh.blank,Fresh.reserved]
  rw [Memory.beginRecord,held]
  have layout : Memory.layout p.records (p.records.length+1) Source.planRecord.fields =
      .ok ⟨12,4,[(0,4),(4,4),(8,4)]⟩ := rfl
  simp only [Memory.record,show (f.dest planTy).scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && (f.blank planTy).phase == Phase.reserved &&
      (f.blank planTy).ty == some planTy && ((f.blank planTy).storage == Storage.member ||
      f.named.owned.contains f.site.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let a0 := f.dest planTy
  let a1 := Memory.mk (a0.blocks.push (some (Counter.allocations.pending f))) a0.scopes
  have h0 : (f.dest planTy).reserveMember .int (f.bs.size,0) 4 false =
      .ok (a1,Counter.allocations.addr f) := by
    have bound : (f.dest planTy).blocks.size = f.bs.size+1 := by simp [Fresh.dest]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.bs.size+1 ≥ 2147483648 by omega]
    rfl
  let a2 := Memory.mk (a1.blocks.push (some (Counter.copies.pending f))) a1.scopes
  have h1 : a1.reserveMember .int (f.bs.size,4) 4 false =
      .ok (a2,Counter.copies.addr f) := by
    have bound : a1.blocks.size = f.bs.size+2 := by simp [a1,a0,Fresh.dest]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.bs.size+2 ≥ 2147483648 by omega]
    rfl
  let a3 := Memory.mk (a2.blocks.push (some (Counter.destroyed.pending f))) a2.scopes
  have h2 : a2.reserveMember .int (f.bs.size,8) 4 false =
      .ok (a3,Counter.destroyed.addr f) := by
    have bound : a2.blocks.size = f.bs.size+3 := by simp [a2,a1,a0,Fresh.dest]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.bs.size+3 ≥ 2147483648 by omega]
    rfl
  simp only [Source.planRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.allocations,h0,Source.copies,h1,Source.destroyed,h2,
    show Memory.isBaseSlot ⟨"d0",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d1",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d2",.int,false⟩ = false by rfl,
    Bool.false_eq_true,↓reduceIte]
  simp [a3,a2,a1,a0,Fresh.dest,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

end Theseus.Library.Mini.LocalPlan
