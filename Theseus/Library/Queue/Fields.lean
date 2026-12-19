import Theseus.Library.Queue.Launch

/-! Evaluate the constructor's two parameter reads and two literal
initializers, starting one scalar member lifetime at each step. -/

namespace Theseus.Library.Queue.Fresh
open Logic Logic.Indexed Circular

variable {p : Program} {f : Fresh} {n : Nat}

private theorem root (r : Range f.before f.base n) (k : Nat) :
    (f.stage n k).element f.site.loc = .ok f.building := by
  have pres : (f.stage n k).blocks[f.site.root]? = some (some f.building) := by
    simp only [stage,objects,site,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,Site.loc,pres,show f.site.root ≠ 0 from nz r,↓reduceIte]
  rfl

private theorem receiver_ok (r : Range f.before f.base n) (k : Nat) :
    fieldOwner (f.stage n k) none = .ok (.loc f.site.loc) := by
  let a : Addr := ⟨f.bs.size+5,0⟩
  have pres : (f.stage n k).blocks[a.block]? = some (some f.receiver) := by
    simp only [stage,objects,a,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have load : (f.stage n k).load (.loc a) = .ok (.ptr f.site.loc) := by
    simp only [Memory.load,Memory.element,Memory.storageAt,pres,
      show a.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte]
    rfl
  change ((f.stage n k).load (.loc a)).bind (f.stage n k).deref = _
  simp only [load,Memory.deref,root r k,Bind.bind,Except.bind]
  rfl

private theorem pending_el (f : Fresh) (n : Nat) (u : Field) :
    (f.stage n (u.number-1)).element (u.addr f.site) = .ok (f.pending u) := by
  have pres : (f.stage n (u.number-1)).blocks[(u.addr f.site).block]? =
      some (some (f.pending u)) := by
    cases u <;> simp only [stage,objects,Field.addr,Field.number,site,
      Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have positive := Nat.ne_of_gt (Nat.zero_lt_of_lt (u.address f.site).1)
  simp only [Memory.element,Memory.storageAt,pres,positive,↓reduceIte]
  rfl

private theorem install (f : Fresh) (n : Nat) (u : Field) :
    (f.stage n (u.number-1)).initScalar (u.addr f.site)
      (u.value f.site (Buffer.borrow [] n)) = .ok (f.stage n u.number) := by
  simp only [Memory.initScalar,pending_el,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : (u.addr f.site).index = 0 ∧ (f.pending u).size = 1 ∧
      (f.pending u).phase = .reserved ∧ (f.pending u).scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  cases u <;> simp (disch := omega) [stage,objects,Field.addr,Field.number,site,
    Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl

theorem init (r : Range f.before f.base n) (u : Field) :
    (f.stage n (u.number-1)).initField (.loc f.site.loc) ⟨u.id,u.ty,false⟩
      (u.value f.site (Buffer.borrow [] n)) = .ok (f.stage n u.number) := by
  have select : (f.stage n (u.number-1)).member (.loc f.site.loc) u.id =
      .ok (.loc (u.addr f.site)) := by
    simp only [Memory.member,Memory.recordAt,root r,Bind.bind,Except.bind]
    cases u <;> rfl
  have write := install f n u
  cases u <;> simp only [Memory.initField,select,write,Bind.bind,Except.bind] <;> rfl

theorem init_body (r : Range f.before f.base n) :
    Exec p Source.ctor.body (f.stage n 0) (f.stage n 4) := by
  have pointerArg : Slot (f.stage n 0) ⟨f.bs.size+6,0⟩ f.pointer 0
      (.ptr .int) .live (.ptr f.base) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.runtime⟩
    simp only [stage,objects,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have countArg : Slot (f.stage n 1) ⟨f.bs.size+7,0⟩ (lengthArg n) 0
      .int .live (.num n) := by
    refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.runtime⟩
    simp only [stage,objects,Array.getElem?_push,Array.size_push]
    rfl
  have data : Exec p (.fieldInit Source.data (Source.readVar "11:34" "d0" (.ptr .int)))
      (f.stage n 0) (f.stage n 1) :=
    Initializer.scalar (eval_read (Eval.var rfl) pointerArg (by intro e; cases e))
      rfl (fun _ _ => rfl) (receiver_ok r 0) (init r .data)
  have cap : Exec p (.fieldInit Source.capacity (Source.readVar "11:47" "d1"))
      (f.stage n 1) (f.stage n 2) :=
    Initializer.scalar (eval_read (Eval.var rfl) countArg (by intro e; cases e))
      rfl (fun _ _ => rfl) (receiver_ok r 1) (init r .capacity)
  have head : Exec p (.fieldInit Source.head (.lit (Source.info "11:56") 0))
      (f.stage n 2) (f.stage n 3) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl) (receiver_ok r 2) (init r .head)
  have count : Exec p (.fieldInit Source.count (.lit (Source.info "11:66") 0))
      (f.stage n 3) (f.stage n 4) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl) (receiver_ok r 3) (init r .count)
  intro k vs
  exact Arguments.seq.trans ((data _ _).trans ((cap _ _).trans ((head _ _).trans
    ((count _ _).trans (Arguments.block.trans (To.leave rfl))))))

end Theseus.Library.Queue.Fresh
