import Theseus.Library.Mini.TrackedCopy

/-! The successful copy publishes only the fully constructed object.
The new block is fresh even when the copy source is an element of
the vector being grown. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

variable {p : Program} {f : Build} {i : Info} {src : Item} {e : Expr}
  {k : Code} {vs : Stack} {s t : String} {b : Budget}

theorem copy_finish :
    To p (.live (f.tail i k) (.unit :: vs) (Method.padded (f.inside src) 1))
      (.live (f.publish i k) vs f.complete) := by
  let mid := Method.padded (f.frame (.ref "d7" src) 2) 1
  refine To.step (u := .live (.leave :: f.endCopy i k) vs mid.enter) rfl rfl ?_
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .drop :: f.publish i k) (.unit :: vs) mid) rfl rfl ?_
  refine (Method.leave_padded (m := f.stage 2) (arg := .record "d7" trackedCls src.loc)
    (cls := trackedCls) (a := f.x.loc) rfl 1).trans ?_
  exact Segment.one rfl rfl

theorem new_copy (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (ok : b.Legal) (available : b.copies ≠ 0) (room : f.m.blocks.size + 5 ≤ 2^31)
    (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) (ordinary : Object.Ordinary k) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
          (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live k (.ptr f.x.loc :: vs) (f.adjusted b).allocated.enter) := by
  have nz := positive plan
  have room4 : f.x.root + 4 ≤ 2^31 := by change f.m.blocks.size + 4 ≤ 2^31; omega
  refine (check link plan h v room4 read).trans ?_
  have charged := Charge.success .copy (i := Source.info "27:5" .void) (order := [0])
    (stack := .ptr f.q.loc :: vs) (vs := vs) (k := f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k) link
    (inside_plan (src := src) plan) ok available rfl (dispatch plan ordinary) (by rw [inside_size]; exact room)
  rw [adjusted_inside plan] at charged
  have eq : f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k = (f.adjusted b).tail (⟨ptrTy,.prvalue,s⟩ : Info) k := by
    simp only [tail,endCopy,publish,adjusted_x]
  refine charged.trans ?_
  rw [eq,← f.adjusted_x b]
  exact copy_finish.trans (finish (by rw [adjusted_x]; exact nz))

theorem plan_preserved (plan : PlanAt f.m f.q b) : PlanAt f.allocated.enter f.q b :=
  plan.transport (fun j _ lt => f.earlier j lt) plan.destroyed.runtime

theorem copy_post (plan : PlanAt f.m f.q b) :
    PlanAt (f.adjusted b).allocated.enter f.q (b.spend .copy) ∧
    ItemAt (f.adjusted b).allocated.enter f.q f.x ∧
    (f.adjusted b).allocated.blocks.size = f.m.blocks.size+5 ∧
    (∀ j, ¬ f.q.owns j → Kept f.m (f.adjusted b).allocated.enter j) := by
  obtain ⟨charged,change⟩ := Charge.update .copy plan
  have after : PlanAt (f.adjusted b).m (f.adjusted b).q (b.spend .copy) := charged
  have size : (f.adjusted b).m.blocks.size = f.m.blocks.size := change.size
  have new := ready (positive after) after.destroyed.runtime
  refine ⟨plan_preserved after,?_,by rw [extent,size],?_⟩
  · have fresh := new.transport (out := (f.adjusted b).allocated.enter)
      (fun _ _ _ => rfl) after.destroyed.runtime
    rw [adjusted_x] at fresh
    exact fresh
  · intro j ne lt
    exact ((f.adjusted b).earlier j (by rwa [size])).trans (change.same j lt ne)

end Theseus.Library.Mini.Tracked.Build
