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

end Theseus.Library.Mini.Tracked.Build
