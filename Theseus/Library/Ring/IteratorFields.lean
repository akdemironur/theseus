import Theseus.Library.Ring.IteratorReserve

/-! Both direct members are initialized in declaration order. The
constructor writes a logical index and a pointer to the unmodified
parent into distinct 8-byte subobjects. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed
variable {f : IteratorResult} {a : Addr} {j : Nat} {p : Program}

theorem start_nz (f : IteratorResult) : f.start ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt f.root_lt)

theorem stage_root (nz : f.bs.size ≠ 0) (index parent : Bool) :
    (f.stage a j index parent).element f.site.loc = .ok (f.rootBlock .constructing) := by
  have lt := f.root_lt
  have pres : (f.stage a j index parent).blocks[f.site.loc.block]? =
      some (some (f.rootBlock .constructing)) := by
    simp (disch := omega) only [ite_eq_right,stage,objects,header,site,Array.getElem?_push,
      Array.size_push,pair_size,rootAt]
  simp only [Memory.element,Memory.storageAt,pres,f.root_nz nz,↓reduceIte]
  rfl

theorem field_owner (nz : f.bs.size ≠ 0) (index parent : Bool) :
    fieldOwner (f.stage a j index parent) none = .ok (.loc f.site.loc) := by
  let x : Addr := ⟨f.start+2,0⟩
  let m := f.stage a j index parent
  have name : m.lookup "this" = .ok (.loc x) := rfl
  have pres : m.blocks[x.block]? = some (some f.self) := by
    simp (disch := omega) only [ite_eq_right,m,stage,objects,header,x,
      Array.getElem?_push,Array.size_push,pair_size]
    rfl
  have load : m.load (.loc x) = .ok (.ptr f.site.loc) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,pres,
      show x.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  unfold fieldOwner
  change ((m.lookup "this").bind fun v => (m.load v).bind m.deref) = _
  simp only [name,load,m,Memory.deref,stage_root nz,Bind.bind,Except.bind]
  rfl

theorem set_index :
    (f.stage a j false false).initScalar f.site.index (.num j) = .ok (f.stage a j true false) := by
  have pres : (f.stage a j false false).blocks[f.site.index.block]? =
      some (some (f.pending .ulong 0)) := by
    simp (disch := omega) only [ite_eq_right,stage,objects,header,site,
      Array.getElem?_push,Array.size_push,pair_size]
    rfl
  have elem : (f.stage a j false false).element f.site.index = .ok (f.pending .ulong 0) := by
    simp only [Memory.element,Memory.storageAt,pres,
      show f.site.index.block ≠ 0 from f.start_nz,↓reduceIte]
    rfl
  simp only [Memory.initScalar,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : f.site.index.index = 0 ∧ (f.pending .ulong 0).size = 1 ∧
      (f.pending .ulong 0).phase = .reserved ∧ (f.pending .ulong 0).scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  simp (disch := omega) [stage,objects,header,site,pair_size,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

theorem set_parent :
    (f.stage a j true false).initScalar f.site.parent (.ptr a) = .ok (f.stage a j true true) := by
  let b := f.pending (.ptr (.record ringName)) 8
  have pres : (f.stage a j true false).blocks[f.site.parent.block]? =
      some (some b) := by
    simp (disch := omega) only [ite_eq_right,stage,objects,header,site,
      Array.getElem?_push,Array.size_push,pair_size]
    rfl
  have elem : (f.stage a j true false).element f.site.parent = .ok b := by
    simp only [Memory.element,Memory.storageAt,pres,
      show f.site.parent.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  simp only [Memory.initScalar,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : f.site.parent.index = 0 ∧ b.size = 1 ∧ b.phase = .reserved ∧ b.scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  simp (disch := omega) [stage,objects,header,site,pair_size,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

theorem ctor_body (nz : f.bs.size ≠ 0) (runtime : f.before.constantFloor = none) :
    Exec p Source.iteratorCtorBody (f.stage a j false false) (f.stage a j true true) := by
  have first : Slot (f.stage a j false false) ⟨f.start+3,0⟩ (indexArg j) 0 .ulong .live (.num j) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,?_⟩
    · simp (disch := omega) only [ite_eq_right,stage,objects,header,
        Array.getElem?_push,Array.size_push,pair_size]
      rfl
    · rcases f with ⟨bs,rest,dest⟩
      cases dest <;> exact runtime
  have second : Slot (f.stage a j true false) ⟨f.start+4,0⟩ (parentArg a) 0
      (.ptr (.record ringName)) .live (.ptr a) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,?_⟩
    · simp (disch := omega) only [ite_eq_right,stage,objects,header,
        Array.getElem?_push,Array.size_push,pair_size]
      rfl
    · rcases f with ⟨bs,rest,dest⟩
      cases dest <;> exact runtime
  have index : (f.stage a j false false).initField (.loc f.site.loc) Source.indexField (.num j) =
      .ok (f.stage a j true false) := by
    have select : (f.stage a j false false).member (.loc f.site.loc) indexId =
        .ok (.loc f.site.index) := by
      simp only [Memory.member,Memory.recordAt,stage_root nz,Bind.bind,Except.bind]
      rfl
    simp only [Memory.initField,Source.indexField,select,set_index,Bind.bind,Except.bind]
    rfl
  have parent : (f.stage a j true false).initField (.loc f.site.loc) Source.parentField (.ptr a) =
      .ok (f.stage a j true true) := by
    have select : (f.stage a j true false).member (.loc f.site.loc) parentId =
        .ok (.loc f.site.parent) := by
      simp only [Memory.member,Memory.recordAt,stage_root nz,Bind.bind,Except.bind]
      rfl
    simp only [Memory.initField,Source.parentField,select,set_parent,Bind.bind,Except.bind]
    rfl
  have ix : Exec p (.fieldInit Source.indexField Source.indexInit)
      (f.stage a j false false) (f.stage a j true false) :=
    Initializer.scalar (eval_read (Eval.var rfl) first (by intro h; cases h)) rfl
      (fun _ _ => rfl) (field_owner nz _ _) index
  have ptr : Exec p (.fieldInit Source.parentField Source.parentInit)
      (f.stage a j true false) (f.stage a j true true) :=
    Initializer.scalar (eval_read (Eval.var rfl) second (by intro h; cases h)) rfl
      (fun _ _ => rfl) (field_owner nz _ _) parent
  intro k vs
  exact Arguments.seq.trans ((ix _ _).trans ((ptr _ _).trans (Arguments.block.trans (To.leave rfl))))

theorem release : (f.stage a j true true).leave = f.completed a j := by
  apply Method.releaseThree (f.objects a (f.indexAt j true) (f.parentAt a true))
    f.ctorScope f.baseScopes (.ptr (.record iteratorName)) .ulong (.ptr (.record ringName))
    (.ptr f.site.loc) (.num j) (.ptr a)
  simp [ctorScope,objects,header,pair_size]

end Theseus.Library.Ring.IteratorResult
