import Theseus.Framework.PairLaunch

/-! Start both member lifetimes in declaration order. -/
namespace Theseus.Framework.Pair.Allocation
open Library Logic Logic.Indexed
variable {f : Allocation} {p : Program}

private theorem root (nz : f.object.root ≠ 0) (k : Nat) :
    (f.stage k).element f.object.loc = .ok f.building := by
  have present : (f.stage k).blocks[f.object.root]? = some (some f.building) := by
    simp only [stage,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,PairStorage.loc,present,nz,↓reduceIte]
  rfl

private theorem owner (valid : f.schema.Valid) (nz : f.object.root ≠ 0) (k : Nat) :
    fieldOwner (f.stage k) none = .ok (.loc f.object.loc) := by
  let a : Addr := ⟨f.object.root+3,0⟩
  have present : (f.stage k).blocks[a.block]? = some (some f.receiver) := by
    simp only [stage,blocks,object,a,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have load : (f.stage k).load (.loc a) = .ok (.ptr f.object.loc) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,present,
      show a.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have name : (f.stage k).lookup "this" = .ok (.loc a) := by
    simp [stage,params,Memory.lookup,List.lookup,
      beq_eq_false_iff_ne.mpr valid.left,beq_eq_false_iff_ne.mpr valid.right]
    rfl
  simp only [fieldOwner,name,Bind.bind,Except.bind]
  simp only [load,Memory.deref,root nz k,Bind.bind,Except.bind]
  rfl

theorem init_data (nz : f.object.root ≠ 0) :
    (f.stage 0).initField (.loc f.object.loc) f.schema.data (.num f.value) = .ok (f.stage 1) := by
  have select : (f.stage 0).member (.loc f.object.loc) f.schema.first = .ok (.loc f.object.data) := by
    have recd : (f.stage 0).recordAt f.object.loc = .ok (f.object.loc,f.building) := by
      simp only [Memory.recordAt,root nz,Bind.bind,Except.bind]
      rfl
    simp only [Memory.member,recd,Bind.bind,Except.bind]
    simp [building,temporary,PairStorage.header,object]
    rfl
  have present : (f.stage 0).blocks[f.object.data.block]? = some (some (f.pending 0 .int)) := by
    simp only [stage,blocks,object,PairStorage.data,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have element : (f.stage 0).element f.object.data = .ok (f.pending 0 .int) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.object.data.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.stage 0).initScalar f.object.data (.num f.value) = .ok (f.stage 1) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.object.data.index = 0 ∧ (f.pending 0 .int).size = 1 ∧
        (f.pending 0 .int).phase = .reserved ∧ (f.pending 0 .int).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    simp (disch := omega) [stage,blocks,PairStorage.data,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  simp only [Memory.initField,Schema.data,select,init,Bind.bind,Except.bind]
  rfl

theorem init_next (valid : f.schema.Valid) (nz : f.object.root ≠ 0) :
    (f.stage 1).initField (.loc f.object.loc) f.schema.link (.ptr f.tail) = .ok (f.stage 2) := by
  have select : (f.stage 1).member (.loc f.object.loc) f.schema.last = .ok (.loc f.object.next) := by
    have recd : (f.stage 1).recordAt f.object.loc = .ok (f.object.loc,f.building) := by
      simp only [Memory.recordAt,root nz,Bind.bind,Except.bind]
      rfl
    simp only [Memory.member,recd,Bind.bind,Except.bind]
    simp [building,temporary,PairStorage.header,object,
      beq_eq_false_iff_ne.mpr (Ne.symm valid.members)]
    rfl
  have present : (f.stage 1).blocks[f.object.next.block]? = some (some (f.pending 8 f.schema.ptr)) := by
    simp only [stage,blocks,object,PairStorage.next,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have element : (f.stage 1).element f.object.next = .ok (f.pending 8 f.schema.ptr) := by
    simp only [Memory.element,Memory.storageAt,present,
      show f.object.next.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  have init : (f.stage 1).initScalar f.object.next (.ptr f.tail) = .ok (f.stage 2) := by
    simp only [Memory.initScalar,element,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : f.object.next.index = 0 ∧ (f.pending 8 f.schema.ptr).size = 1 ∧
        (f.pending 8 f.schema.ptr).phase = .reserved ∧ (f.pending 8 f.schema.ptr).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    simp (disch := omega) [stage,blocks,PairStorage.next,object,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
    rfl
  simp only [Memory.initField,Schema.link,select,init,Bind.bind,Except.bind]
  rfl

theorem init (valid : f.schema.Valid) (nz : f.object.root ≠ 0) (rt : f.mem.constantFloor = none) :
    Exec p f.schema.definition.body (f.stage 0) (f.stage 2) := by
  have x : Slot (f.stage 0) ⟨f.object.root+4,0⟩ f.dataArg 0 .int .live (.num f.value) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [stage,blocks,object,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have tail : Slot (f.stage 1) ⟨f.object.root+5,0⟩ f.tailArg 0 f.schema.ptr .live (.ptr f.tail) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    simp only [stage,blocks,object,Array.getElem?_push,Array.size_push]
    rfl
  have first : (f.stage 0).lookup f.schema.valueArg = .ok (.loc ⟨f.object.root+4,0⟩) := by
    simp [stage,params,Memory.lookup,List.lookup,beq_eq_false_iff_ne.mpr valid.params]
    rfl
  have last : (f.stage 1).lookup f.schema.pointerArg = .ok (.loc ⟨f.object.root+5,0⟩) := by
    simp [stage,params,Memory.lookup,List.lookup]
    rfl
  have data : Exec p (.fieldInit f.schema.data (f.schema.lhs))
      (f.stage 0) (f.stage 1) :=
    Initializer.scalar (eval_read (Eval.var first) x (by intro e; cases e))
      rfl (fun _ _ => rfl) (owner valid nz 0) (init_data nz)
  have next : Exec p (.fieldInit f.schema.link (f.schema.rhs))
      (f.stage 1) (f.stage 2) :=
    Initializer.scalar (eval_read (Eval.var last) tail (by intro e; cases e))
      rfl (fun _ _ => rfl) (owner valid nz 1) (init_next valid nz)
  intro k vs
  exact Arguments.seq.trans ((data _ _).trans ((next _ _).trans
    (Arguments.block.trans (To.leave rfl))))

end Theseus.Framework.Pair.Allocation
