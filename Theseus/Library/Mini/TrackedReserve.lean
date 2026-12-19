import Theseus.Library.Mini.LocalObjects

/-! An automatic destination shares the two field slots and construction
stages of a new-expression. It keeps its own name in the enclosing scope. -/
namespace Theseus.Library.Mini.LocalTracked
open Logic Logic.Indexed
variable {f : Fresh} {p : Program} {r : Plan} {b : Budget} {n : Int}

def build (f : Fresh) (r : Plan) (n : Int) : Tracked.Build (some (f.id,f.named)) :=
  ⟨⟨f.bs,f.rest⟩,r,n⟩

theorem floor (rt : f.before.constantFloor = none) :
    f.sc.constantStart = none ∧ (Memory.mk f.bs f.rest).constantFloor = none := by
  simp only [Memory.constantFloor,Fresh.before,List.findSome?_cons] at *
  cases h : f.sc.constantStart <;> simp_all

theorem owned (rt : f.before.constantFloor = none) :
    (build f r n).owned = f.named := by
  have same : f.named.constantStart = none := (floor rt).1
  change {f.named with constantStart := none} = _
  rw [← same]

theorem prior (n : Int) (h : PlanAt f.before r b) :
    PlanAt (build f r n).m (build f r n).q b :=
  h.transport (fun _ _ _ => rfl) (floor h.destroyed.runtime).2

theorem beginRecord (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (space : f.bs.size + 5 ≤ 2^31) :
    (f.dest trackedTy).beginRecord Source.trackedRecord.fields (some trackedTy) p.records none none false
      (some f.site.loc) = .ok ((build f r n).started,.loc f.site.loc) := by
  have elem : (f.dest trackedTy).element f.site.loc = .ok (f.blank trackedTy) := by
    simp [Memory.element,Memory.storageAt,Fresh.dest,Site.loc,Fresh.site,nz,Fresh.blank,Fresh.reserved]
  have storage : (f.dest trackedTy).storageAt f.site.loc = .ok (f.blank trackedTy) := by
    simp [Memory.storageAt,Fresh.dest,Site.loc,Fresh.site,nz]
  have held : (f.dest trackedTy).retainedMember? (some f.site.loc) = none := by
    simp [Memory.retainedMember?,Site.loc,Fresh.site,Fresh.dest,Fresh.blank,Fresh.reserved]
  rw [Memory.beginRecord,held]
  have layout : Memory.layout p.records (p.records.length+1) Source.trackedRecord.fields =
      .ok ⟨16,8,[(0,4),(8,8)]⟩ := rfl
  simp only [Memory.record,show (f.dest trackedTy).scopes = f.named :: f.rest by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,layout,elem,storage,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  have dest : (f.site.loc.index == 0 && (f.blank trackedTy).phase == Phase.reserved &&
      (f.blank trackedTy).ty == some trackedTy && ((f.blank trackedTy).storage == Storage.member ||
      f.named.owned.contains f.site.loc.block)) = true := by
    change (true && (f.bs.size :: f.sc.owned).contains f.bs.size) = true
    simp
  rw [ite_eq_left dest]
  let a0 := f.dest trackedTy
  let a1 := Memory.mk (a0.blocks.push (some ((build f r n).pending 0 .int))) a0.scopes
  have h0 : (f.dest trackedTy).reserveMember .int (f.bs.size,0) 4 false =
      .ok (a1,(f.item n).payload) := by
    have bound : (f.dest trackedTy).blocks.size = f.bs.size+1 := by simp [Fresh.dest]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.bs.size+1 ≥ 2147483648 by omega]
    rfl
  let a2 := Memory.mk (a1.blocks.push (some ((build f r n).pending 8 (.ptr planTy)))) a1.scopes
  have h1 : a1.reserveMember (.ptr planTy) (f.bs.size,8) 8 false =
      .ok (a2,(f.item n).plan) := by
    have bound : a1.blocks.size = f.bs.size+2 := by simp [a1,a0,Fresh.dest]
    simp [Memory.reserveMember,Memory.reserve,bound,show ¬f.bs.size+2 ≥ 2147483648 by omega,planTy]
    rfl
  simp only [Source.trackedRecord,List.zip_cons_cons,List.zip_nil_left,List.foldlM_cons,List.foldlM_nil,
    Bind.bind,Except.bind,Pure.pure,Except.pure,show f.site.loc.block = f.bs.size by rfl,
    Source.value,h0,Source.itemPlan,h1,
    show Memory.isBaseSlot ⟨"d5",.int,false⟩ = false by rfl,
    show Memory.isBaseSlot ⟨"d6",(.ptr planTy),false⟩ = false by rfl,
    Bool.false_eq_true,↓reduceIte]
  simp [a2,a1,a0,Fresh.dest,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  unfold Tracked.Build.started Tracked.Build.stage
  rw [owned rt]
  rfl

end Theseus.Library.Mini.LocalTracked
