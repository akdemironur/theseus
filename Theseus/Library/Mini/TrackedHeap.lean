import Theseus.Library.Mini.TrackedPublish

/-! Source-preserving field initialization and the nested call to
GrowthPlan::copy. The private receiver of the enclosing constructor is
still present when the failure plan is tested. -/
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed

abbrev inside (f : Build) (src : Item) := (f.frame (.ref "d7" src) 2).enter

def tail (f : Build) (i : Info) (k : Code) :=
  Instr.drop :: .leave :: f.endCopy i k

def adjusted (f : Build) (b : Budget) : Build :=
  {f with m := Charge.copy.updated f.m f.q b}

variable {p : Program} {f : Build} {i : Info} {src : Item} {e : Expr}
  {k : Code} {vs : Stack} {s t : String} {b : Budget}

@[simp] theorem inside_size (f : Build) (src : Item) :
    (f.inside src).blocks.size = f.m.blocks.size + 4 := by
  simp [inside,frame,Memory.enter,Method.frame,Method.Arg.attach]

theorem adjusted_x (f : Build) (b : Budget) : (f.adjusted b).x = f.x := by
  simp only [adjusted,Charge.updated,x]
  split <;> simp [Charge.write,put]

theorem adjusted_inside (h : PlanAt f.m f.q b) :
    Charge.copy.updated (f.inside src) f.q b = (f.adjusted b).inside src := by
  have lt : f.q.root+2 < f.m.blocks.size := (Array.getElem?_eq_some_iff.mp h.copies.present).choose
  have same : (f.adjusted b).building = f.building := by
    unfold building temporary; rw [adjusted_x]
  have blocksEq : (f.adjusted b).blocks (f.adjusted b).building 2 =
      (Charge.copy.updated (f.stage 2) f.q b).blocks := by
    rw [same]
    simp only [blocks,payload,pointer,adjusted_x]
    simp only [adjusted,Charge.updated,stage,blocks,payload,pointer]
    split <;> simp (disch := omega) [Charge.write,put,Charge.address,Array.setIfInBounds,Array.set_push,lt]
    repeat' first | rfl | omega | split
  have st : Charge.copy.updated (f.stage 2) f.q b = (f.adjusted b).stage 2 := by
    have sc : (Charge.copy.updated (f.stage 2) f.q b).scopes =
        ((f.adjusted b).stage 2).scopes := by
      simp only [stage,owned,adjusted_x]
      simp only [adjusted,Charge.updated]
      split <;> rfl
    exact (congrArg (fun bs => Memory.mk bs _) blocksEq.symm).trans (congrArg (Memory.mk _) sc)
  change Charge.copy.updated (Method.body trackedCls f.x.loc (.record "d7" trackedCls src.loc)
      (f.stage 2)) f.q b = Method.body trackedCls (f.adjusted b).x.loc (.record "d7" trackedCls src.loc)
        ((f.adjusted b).stage 2)
  rw [adjusted_x,← st]
  unfold Charge.updated
  split
  · exact Method.put_body (h.copies.transport (out := f.stage 2) (f.prior 2 _ lt) h.copies.runtime)
  · rfl

theorem inside_plan (h : PlanAt f.m f.q b) : PlanAt (f.inside src) f.q b :=
  h.transport (fun j _ lt => frame_prior (o := .ref "d7" src) 2 j lt) h.destroyed.runtime

theorem dispatch (plan : PlanAt f.m f.q b) (ordinary : Object.Ordinary k) :
    dispatchPhase (f.inside src) (.loc f.q.loc) (f.tail i k) = .loc f.q.loc := by
  have lt : f.q.root < f.m.blocks.size := (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose
  have ne : (Value.loc f.x.loc == .loc f.q.loc) = false := by
    change (f.m.blocks.size == f.q.root && true) = false
    simp [Nat.ne_of_gt lt]
  have obj : Method.Direct (f.inside src) f.x.loc f.building trackedCls :=
    (f.direct 2 (positive plan) plan.destroyed.runtime).inside
  have recv : (f.inside src).receiver (.loc f.x.loc) = .ok (f.x.loc,f.building) := obj.recordAt
  have whole : (f.inside src).mostDerived (.loc f.x.loc) = .ok (.loc f.x.loc) := by
    simp only [Memory.mostDerived,recv,obj.derived,Option.getD_none,obj.element,Bind.bind,Except.bind]
    rfl
  simp only [dispatchPhase,tail,endCopy,publish,List.findSome?,whole,Except.toOption,ne,Bind.bind,Option.bind]
  exact ordinary _ _

theorem check (link : Header.Linked library p) (plan : PlanAt f.m f.q b)
    (h : Members f.m f.q src) (v : f.value = src.value)
    (room : f.x.root + 4 ≤ 2^31) (read : Eval p e f.m.enter (.loc src.loc) f.m.enter) :
    To p (.live (.eval (.newObj (⟨ptrTy,.prvalue,s⟩ : Info) none
        (some (.construct (⟨trackedTy,.prvalue,t⟩ : Info) trackedCopyName [e]))) :: k) vs f.m.enter)
      (.live (.invoke (Source.info "27:5" .void) copyName [0] :: f.tail (⟨ptrTy,.prvalue,s⟩ : Info) k)
        (.ptr f.q.loc :: vs) (f.inside src)) := by
  let i := (⟨ptrTy,.prvalue,s⟩ : Info)
  refine To.step rfl rfl ((copy_start (s := t) (i := i) link plan h room read).trans ?_)
  obtain ⟨first,last⟩ := ref_fields (p := p) (id := "d7") h v (positive plan) (by decide)
      "26:37" "26:52"
  refine Arguments.seq.trans ((first _ _).trans ((last _ _).trans (Arguments.block.trans ?_)))
  let arg := Source.addr "27:5" planTy
    (Source.deref "27:5" planTy (Source.load "27:5" Source.itemPlan trackedTy))
  refine To.step (u := .live (.eval (.call (Source.info "27:5" .void) copyName [arg]) ::
    f.tail i k) vs (f.inside src)) rfl rfl ?_
  have mem := fresh_members (positive plan) plan.destroyed.runtime
  have atPlan := inside_plan (src := src) plan
  have receiver' : Receiver (f.inside src) f.x :=
    receiver (arg := .record "d7" trackedCls src.loc) mem (by change "d7" ≠ "this"; decide)
  have here : Members (f.inside src) f.q f.x := mem.in_body
  have call : Eval p arg (f.inside src) (.ptr f.q.loc) (f.inside src) :=
    Object.addressOf (Eval.dereference (here.plan_ptr receiver') atPlan.layout.direct.designate)
      atPlan.layout.direct.address
  exact Arguments.call1.trans (call _ _)

/-! The successful copy publishes only the fully constructed object.
The new block is fresh even when the copy source is an element of
the vector being grown. -/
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
