import Theseus.Library.Ring.CtorLaunch

/-! Initialize the four scalar members. The end iterator is only
subtracted. The address taken through the first iterator is in bounds
because the public contract requires a positive capacity. -/
namespace Theseus.Library.Ring.Fresh
open Logic Logic.Indexed

variable {p : Program} {f : Fresh} {n : Nat}

theorem root (r : Range f.before f.base n) (k : Nat) (pop : Block) (sc : Scope) :
    (f.during n k pop sc).element f.site.loc = .ok (f.header .constructing) := by
  have pres : (f.during n k pop sc).blocks[f.site.loc.block]? =
      some (some (f.header .constructing)) := by
    simp (disch := omega) only [ite_eq_right,during,building,objects,site,atSlot,Nat.add_zero,
      Array.getElem?_push,Array.size_push]
    rfl
  simp only [Memory.element,Memory.storageAt,pres,show f.site.loc.block ≠ 0 from nz r,↓reduceIte]
  rfl

theorem receiver_ok (r : Range f.before f.base n) (k : Nat) (pop : Block) (sc : Scope)
    (names : sc.names = f.paramScope.names) :
    fieldOwner (f.during n k pop sc) none = .ok (.loc f.site.loc) := by
  let a := f.atSlot 7
  let m := f.during n k pop sc
  have name : m.lookup "this" = .ok (.loc a) := by
    simp only [Memory.lookup,m,during,List.findSome?,names]
    rfl
  have pres : m.blocks[a.block]? = some (some f.receiver) := by
    simp (disch := omega) only [ite_eq_right,m,during,building,objects,a,atSlot,
      Array.getElem?_push,Array.size_push]
    rfl
  have load : m.load (.loc a) = .ok (.ptr f.site.loc) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,pres,
      show a.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  unfold fieldOwner
  change ((m.lookup "this").bind fun v => (m.load v).bind m.deref) = _
  simp only [name,load,m,Memory.deref,root r,Bind.bind,Except.bind]
  rfl

private theorem pending_el (f : Fresh) (n : Nat) (u : Field) :
    (f.stage n (u.number-1)).element (u.addr f) = .ok (u.pending f) := by
  have pres : (f.stage n (u.number-1)).blocks[(u.addr f).block]? =
      some (some (u.pending f)) := by
    cases u <;> simp (disch := omega) only [ite_eq_right,stage,during,building,objects,Field.addr,
      Field.number,atSlot,Array.getElem?_push,Array.size_push] <;> rfl
  have positive : (u.addr f).block ≠ 0 := by simp [Field.addr,atSlot]
  simp only [Memory.element,Memory.storageAt,pres,positive,↓reduceIte]
  rfl

private theorem install (f : Fresh) (n : Nat) (u : Field) :
    (f.stage n (u.number-1)).initScalar (u.addr f)
      (u.value f n) = .ok (f.stage n u.number) := by
  simp only [Memory.initScalar,pending_el,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : (u.addr f).index = 0 ∧ (u.pending f).size = 1 ∧
      (u.pending f).phase = .reserved ∧ (u.pending f).scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  cases u <;> simp (disch := omega) [stage,during,building,objects,Field.addr,Field.number,atSlot,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl

theorem init (r : Range f.before f.base n) (u : Field) :
    (f.stage n (u.number-1)).initField (.loc f.site.loc) ⟨u.id,u.ty,false⟩
      (u.value f n) = .ok (f.stage n u.number) := by
  have select : (f.stage n (u.number-1)).member (.loc f.site.loc) u.id =
      .ok (.loc (u.addr f)) := by
    simp only [Memory.member,Memory.recordAt,stage,root r,Bind.bind,Except.bind]
    cases u <;> rfl
  have write := install f n u
  cases u <;> simp only [Memory.initField,select,write,Bind.bind,Except.bind] <;> rfl

theorem prior (f : Fresh) (n k j : Nat) (lt : j < f.bs.size) :
    (f.stage n k).blocks[j]? = f.bs[j]? := by
  simp (disch := omega) only [ite_eq_right,stage,during,building,objects,
    Array.getElem?_push,Array.size_push]

theorem stage_range (r : Range f.before f.base n) (k : Nat) :
    Range (f.stage n k) f.base n := by
  obtain ⟨b,h,rest⟩ := r.allocated
  exact ⟨r.nz,⟨b,(f.prior n k _ (before_bound r)).trans h,rest⟩,r.runtime⟩

theorem data (r : Range f.before f.base n) (direct : Range.direct f.before f.base)
    (pos : 0 < n) :
    Exec p (.fieldInit Source.dataField Source.initData) (f.stage n 0) (f.stage n 1) := by
  have ptr : Slot (f.stage n 0) (f.atSlot 8) f.beginArg 0 (.ptr .int) .live (.ptr f.base) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.runtime⟩
    simp (disch := omega) only [ite_eq_right,stage,during,building,objects,atSlot,
      Array.getElem?_push,Array.size_push]
    rfl
  exact Initializer.scalar (Source.data_eval (stage_range r 0) (direct.extend r (f.prior n 0))
    pos (eval_read (Eval.var rfl) ptr (by intro e; cases e))) rfl (fun _ _ => rfl)
    (receiver_ok r 0 _ _ rfl) (init r .data)

theorem limit (r : Range f.before f.base n) (bound : n ≤ 2^32) :
    Exec p (.fieldInit Source.limitField Source.initLimit) (f.stage n 2) (f.stage n 3) := by
  have ptr : Slot (f.stage n 2) (f.atSlot 8) f.beginArg 0 (.ptr .int) .live (.ptr f.base) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.runtime⟩
    simp (disch := omega) only [ite_eq_right,stage,during,building,objects,atSlot,
      Array.getElem?_push,Array.size_push]
    rfl
  have stop : Slot (f.stage n 2) (f.atSlot 9) (f.endArg n) 0 (.ptr .int) .live
      (.ptr (advance f.base n)) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.runtime⟩
    simp only [stage,during,building,objects,atSlot,Array.getElem?_push,Array.size_push]
    rfl
  exact Initializer.scalar (Source.limit_eval (stage_range r 2) bound
    (eval_read (Eval.var rfl) ptr (by intro e; cases e))
    (eval_read (Eval.var rfl) stop (by intro e; cases e))) rfl (fun _ _ => rfl)
    (receiver_ok r 2 _ _ rfl) (init r .limit)

theorem used (r : Range f.before f.base n) :
    Exec p (.fieldInit Source.usedField (Source.initZero "512:20")) (f.stage n 1) (f.stage n 2) :=
  Initializer.scalar (Source.zero_eval _) rfl (fun _ _ => rfl)
    (receiver_ok r 1 _ _ rfl) (init r .used)

theorem front (r : Range f.before f.base n) :
    Exec p (.fieldInit Source.frontField (Source.initZero "514:20")) (f.stage n 3) (f.stage n 4) :=
  Initializer.scalar (Source.zero_eval _) rfl (fun _ _ => rfl)
    (receiver_ok r 3 _ _ rfl) (init r .front)

end Theseus.Library.Ring.Fresh
