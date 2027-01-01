import M02Lookup

/-! Machine-level tests and writes in the two failure hooks. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {q : Plan} {b : Budget} {p : Program}

theorem PlanAt.build (root : Method.Direct m q.loc (q.header .live) planCls)
    (a : Slot m q.allocations (OneField.member q.root 0 .int (.num b.allocations))
      0 .int .live (.num b.allocations))
    (c : Slot m q.copies (OneField.member q.root 4 .int (.num b.copies))
      0 .int .live (.num b.copies))
    (d : Slot m q.destroyed (OneField.member q.root 8 .int (.num b.destroyed))
      0 .int .live (.num b.destroyed)) : PlanAt m q b :=
  ⟨⟨root,⟨_,a.present⟩,⟨_,c.present⟩,⟨_,d.present⟩⟩,a,c,d⟩

theorem PlanAt.padded (h : PlanAt m q b) {n : Nat} : PlanAt (Method.padded m n) q b :=
  h.transport (fun _ _ lt => Object.holes_at lt n) h.layout.direct.runtime

namespace Charge
open Source

def offset : Charge → Nat
  | .allocation => 0
  | .copy => 4

abbrev localPlan (m : Memory) (q : Plan) := Method.body planCls q.loc .none m

variable (c : Charge)

def cell (q : Plan) (b : Budget) := OneField.member q.root c.offset .int (.num (b.left c))
def write (m : Memory) (q : Plan) (b : Budget) :=
  put m (c.address q) (c.cell q b) (.num (b.left c - 1))

theorem slot (h : PlanAt m q b) :
    Slot m (c.address q) (c.cell q b) 0 .int .live (.num (b.left c)) := by
  cases c
  · exact h.allocations
  · exact h.copies

theorem location (h : PlanAt m q b) (s : String) :
    Eval p (field s c.param planTy) (localPlan m q) (.loc (c.address q)) (localPlan m q) := by
  refine Eval.member (h.layout.direct.self (arg := .none) trivial) ?_
  cases c
  · exact h.layout.direct.inside.member (f := ⟨"field:GrowthPlan/allocations",false,some q.allocations,0⟩) rfl rfl
  · exact h.layout.direct.inside.member (f := ⟨"field:GrowthPlan/copies",false,some q.copies,4⟩) rfl rfl

theorem read (h : PlanAt m q b) (s : String) :
    Eval p (load s c.param planTy) (localPlan m q) (.num (b.left c)) (localPlan m q) :=
  eval_read (c.location h s) (Method.slot (c.slot h)) (by simp)

theorem zeroTest (h : PlanAt m q b) :
    Eval p (c.test "==" c.pos.test c.pos.zero) (localPlan m q)
      (boolean (b.left c == 0)) (localPlan m q) := by
  have zero : Eval p (.lit (info c.pos.zero) 0) (localPlan m q) (.num 0) (localPlan m q) := by cases c <;> exact Eval.lit
  exact Eval.binary (c.read h _) zero rfl rfl (by cases c <;> rfl) rfl

theorem positiveTest (h : PlanAt m q b) :
    Eval p (c.test ">" c.pos.positive c.pos.rhs) (localPlan m q)
      (boolean (b.left c > 0)) (localPlan m q) := by
  have zero : Eval p (.lit (info c.pos.rhs) 0) (localPlan m q) (.num 0) (localPlan m q) := by cases c <;> exact Eval.lit
  exact Eval.binary (c.read h _) zero rfl rfl (by cases c <;> rfl) rfl

theorem written (h : PlanAt m q b) (pos : 0 < b.left c) :
    PlanAt (c.write m q b) q (b.spend c) := by
  rw [Budget.spend,ite_eq_left pos]
  cases c
  · exact .build (h.layout.direct.transport (by simp [write,put,address,Plan.loc]) h.layout.direct.runtime)
      (h.allocations.after (w := .num (b.allocations-1)) trivial)
      (h.copies.transport (by simp [write,put,address,Plan.copies]) h.copies.runtime)
      (h.destroyed.transport (by simp [write,put,address,Plan.destroyed]) h.destroyed.runtime)
  · exact .build (h.layout.direct.transport (by simp [write,put,address,Plan.loc]) h.layout.direct.runtime)
      (h.allocations.transport (by simp [write,put,address,Plan.allocations]) h.allocations.runtime)
      (h.copies.after (w := .num (b.copies-1)) trivial)
      (h.destroyed.transport (by simp [write,put,address,Plan.destroyed]) h.destroyed.runtime)

theorem decrement (h : PlanAt m q b) (ok : b.Legal) (pos : 0 < b.left c) :
    Exec p c.reduce (localPlan m q) (localPlan (c.write m q b) q) := by
  intro k vs
  refine Arguments.block.trans ?_
  have fits := ok.left_fits c
  have lhs : Eval p (field c.pos.change c.param planTy) (localPlan m q).enter
      (.loc (c.address q)) (localPlan m q).enter := by
    obtain ⟨a,name,load⟩ := Method.receiver (m := m) (cls := planCls) (a := q.loc) (arg := .none)
      trivial (by have := (Array.getElem?_eq_some_iff.mp h.layout.direct.present).choose; omega)
    have hear : (localPlan m q).enter.lookup "this" = .ok (.loc a) := name
    have direct : Method.Direct (localPlan m q).enter q.loc (q.header .live) planCls :=
      (h.layout.direct.inside (arg := .none)).transport rfl
        (Method.runtime (arg := .none) (cls := planCls) (a := q.loc) h.layout.direct.runtime)
    refine Eval.member (v := .loc q.loc) (Eval.dereference (v := .ptr q.loc) (Eval.cast (Eval.var hear) (by decide) ?_) ?_) ?_
    · exact load
    · exact (h.layout.direct.inside (arg := .none)).designate
    · cases c
      · exact direct.member (f := ⟨"field:GrowthPlan/allocations",false,some q.allocations,0⟩) rfl rfl
      · exact direct.member (f := ⟨"field:GrowthPlan/copies",false,some q.copies,4⟩) rfl rfl
  have l : Slot (localPlan m q).enter (c.address q) (c.cell q b) 0 .int .live (.num (b.left c)) :=
    (Method.slot (arg := .none) (cls := planCls) (a := q.loc) (c.slot h)).transport rfl
      (Method.runtime (arg := .none) (cls := planCls) (a := q.loc) h.layout.direct.runtime)
  have one : Eval p (.lit (info c.pos.one) 1) (localPlan m q).enter (.num 1) (localPlan m q).enter := by cases c <;> exact Eval.lit
  refine (Exec.discard (eval_subtract rfl one lhs l (by unfold Fits at *; omega)) _ _).trans ?_
  unfold write localPlan
  rw [← Method.put_body (c.slot h)]
  exact To.leave rfl

end Charge
end Theseus.Library.Mini

/-! A call to either counter method, parameterized by the caller's
continuation and dispatch. Success uses one retired receiver slot.
Failure also leaves a live exception after the retired receiver. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {q : Plan} {b : Budget} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code}

theorem select {yes no : Stmt} {e : Expr} {test : Bool}
    (read : Eval p e m (boolean test) m) :
    To p (.live (.exec (.branch e yes no) :: k) vs m)
      (.live (.exec (if test then yes else no) :: k) vs m) := by
  refine To.step (u := .live (.eval e :: .choose e.info [.exec yes] [.exec no] :: k) vs m)
    rfl rfl ((read _ _).trans ?_)
  cases test
  · exact To.choose (b := false) rfl
  · exact To.choose (b := true) rfl

namespace Charge
open Theseus.Library.Dynamic Dynamic.Rollback Source
variable (c : Charge)

def updated (m : Memory) (q : Plan) (b : Budget) :=
  if 0 < b.left c then c.write m q b else m

theorem update (h : PlanAt m q b) :
    PlanAt (c.updated m q b) q (b.spend c) ∧ Changes m (c.updated m q b) 0 q.owns := by
  unfold updated
  split
  · rename_i pos
    exact ⟨c.written h pos,Changes.write (c.slot h) _ (by cases c <;> simp [Plan.owns,address])⟩
  · rename_i le
    rw [Budget.spend,ite_eq_right le]
    exact ⟨h,Changes.refl _ _⟩

theorem enter (link : p = App.program) (h : PlanAt m q b)
    (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i c.name order :: k) stack m)
      (.live (.exec (if b.left c == 0 then c.failure else .skip) ::
        .exec c.spend :: .leave :: .endCall c.name .void :: k) vs (localPlan m q)) := by
  have root := h.layout.direct
  refine (Method.enter_checked (arg := .none) (cls := planCls) (code := c.body)
    (barrier := false) (result := .void) (by cases c <;> rfl) (c.definition link)
    dispatch root.runtime space trivial root.mostDerived (root.checkCall (.inl rfl)) root.recordName hd).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans (select (c.zeroTest h)))

theorem exec_spend (h : PlanAt m q b) (ok : b.Legal) :
    Exec p c.spend (localPlan m q) (localPlan (c.updated m q b) q) := by
  intro k vs
  refine (select (c.positiveTest h)).trans ?_
  by_cases positive : 0 < b.left c
  · simp only [updated,positive,decide_true,↓reduceIte]
    exact c.decrement h ok positive _ _
  · simp only [updated,positive,decide_false,↓reduceIte]
    exact Exec.skip _ _

theorem success (link : p = App.program) (h : PlanAt m q b) (ok : b.Legal)
    (available : b.left c ≠ 0) (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i c.name order :: k) stack m)
      (.live k (.unit :: vs) (Method.padded (c.updated m q b) 1)) := by
  have start := c.enter (i := i) link h hd dispatch space
  rw [beq_eq_false_iff_ne.mpr available] at start
  refine start.trans ((Exec.skip _ _).trans ((c.exec_spend h ok _ _).trans ?_))
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.unit :: vs)
    (Method.frame planCls q.loc .none (c.updated m q b))) ?_ rfl ?_
  · cases c <;> rfl
  exact Method.leave

theorem leave_exception {name : String} {d : Addr} {a : Block} :
    (install (Method.frame name d .none m) a).leave = install (Method.padded m 1) a := by
  let tmp := install (install m (Method.self name d)) a
  have pres : tmp.blocks[m.blocks.size]? = some (some (Method.self name d)) := by
    simp [tmp,install,Array.getElem?_push]
  change Method.release tmp m.blocks.size = _
  rw [Method.release_param (t := .ptr (.record name)) (v := .ptr d) pres]
  simp [tmp,install,Method.padded,Object.holes,Array.setIfInBounds,Array.set_push]
  omega

theorem exception (link : p = App.program) (h : PlanAt m q b)
    (zero : b.left c = 0) (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (space : m.blocks.size + 2 ≤ 2^31)
    (safe : escapesCleanup (Catch.object (m.blocks.size+1)) k = false) :
    To p (.live (.invoke i c.name order :: k) stack m)
      (.live (.propagate (Catch.object (m.blocks.size+1)) :: k) vs
        (install (Method.padded m 1) (errorBlock c.code))) := by
  have start := c.enter (i := i) link h hd dispatch (by omega)
  rw [zero] at start
  refine start.trans (Arguments.block.trans ?_)
  let mid := (localPlan m q).enter
  let tail := Instr.drop :: .leave :: .exec c.spend :: .leave :: .endCall c.name .void :: k
  let e := Expr.lit (info c.pos.code) c.code
  refine To.step (u := .live (.eval (.raise (info c.pos.raise .void) (some e)) :: tail) vs mid) rfl rfl ?_
  have value : Eval p e mid (.num c.code) mid := by cases c <;> exact Eval.lit
  have size : mid.blocks.size = m.blocks.size+1 := by
    simp [mid,localPlan,Method.body,Memory.enter,Method.frame,Method.Arg.attach]
  have alloc : mid.newException .int (.num c.code) = .ok
      (install mid (errorBlock c.code),.loc ⟨m.blocks.size+1,0⟩) := by
    have room : ¬ 2^31 ≤ mid.blocks.size := by omega
    simp [Memory.newException,Memory.reserve,room,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,by rw [size]⟩
  have rt : mid.constantFloor = none :=
    Method.runtime (cls := planCls) (a := q.loc) (arg := .none) h.layout.direct.runtime
  refine (To.raiseInt (k := tail) value rfl (by simp [Memory.inConstant,rt]) alloc safe).trans ?_
  refine (Arguments.propagate (rest := .exec c.spend :: .leave :: .endCall c.name .void :: k) rfl rfl).trans ?_
  refine (Arguments.propagate (rest := .endCall c.name .void :: k) rfl rfl).trans ?_
  rw [← leave_exception (name := planCls) (d := q.loc)]
  apply Arguments.propagate rfl
  change (install (Method.frame planCls q.loc .none m) (errorBlock c.code)).actions = []
  simp [Memory.actions,install,Method.frame,Method.scope,Memory.noExits]

end Charge
end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris

structure ItemAt (m : Memory) (r : Plan) (x : Item) (phase := Phase.live) : Prop where
  layout : ItemLayout m x phase
  payload : Slot m x.payload (OneField.member x.root 0 .int (.num x.value)) 0 .int .live (.num x.value)
  plan : Slot m x.plan (OneField.member x.root 8 (.ptr planTy) (.ptr r.loc))
    0 (.ptr planTy) .live (.ptr r.loc)

variable {γ : GName} {m out : Memory} {r : Plan} {x : Item} {phase : Phase}
  {k : Key} {e : Entry}

theorem ItemAt.transport (h : ItemAt m r x phase)
    (keep : ∀ j, x.owns j → Kept m out j) (rt : out.constantFloor = none) :
    ItemAt out r x phase :=
  ⟨h.layout.transport keep rt,
    h.payload.transport (keep _ (by simp [Item.payload,Item.owns])
      (Array.getElem?_eq_some_iff.mp h.payload.present).choose) rt,
    h.plan.transport (keep _ (by simp [Item.plan,Item.owns])
      (Array.getElem?_eq_some_iff.mp h.plan.present).choose) rt⟩

end Theseus.Library.Mini

namespace Theseus.Library.Mini.Source
def sourceField (pos id : String) (f : Param) :=
  Expr.member (info pos f.ty .lvalue) (variableAt pos id trackedTy) f.id

def sourceLoad (pos id : String) (f : Param) := read pos f.ty (sourceField pos id f)

def checkCopy := Stmt.eval (.call (info "27:5" .void) copyName [
  addr "27:5" planTy (deref "27:5" planTy (load "27:5" itemPlan trackedTy))])

def trackedCopy : Func :=
  ⟨trackedCopyName,[receiver trackedTy,⟨"d3",trackedTy,true⟩],.void,.seq [
    .fieldInit value (sourceLoad "26:37" "d3" value),
    .fieldInit itemPlan (sourceLoad "26:52" "d3" itemPlan),.block [checkCopy]],false⟩

def counter (pos : String) := Expr.member (info pos .int .lvalue)
  (deref pos planTy (load pos itemPlan trackedTy)) destroyed.id
def belowMax := Expr.binary (info "40:9" .bool) "<"
  (read "40:9" .int (counter "40:9")) (.lit (info "40:27") 2147483647)
def bump := Stmt.block [.eval (.binary (info "40:39" .int .lvalue) "+="
  (counter "40:39") (.lit (info "40:58") 1))]
def trackedDtor : Func := ⟨trackedDtorName,[receiver trackedTy],.void,.seq [
  .block [.branch belowMax bump .skip]],true⟩

variable {p : Program} (link : p = App.program)
include link

theorem trackedCopy_def : p.funcs.find? (·.name == trackedCopyName) = some trackedCopy :=
  by subst p; rfl
theorem trackedDtor_def : p.funcs.find? (·.name == trackedDtorName) = some trackedDtor :=
  by subst p; rfl

end Theseus.Library.Mini.Source

/-! Run the destructor body on either a local or a dynamic tracked
object. The integer counter saturates at the maximum signed value.
The three plan slots are separate from the object being destroyed. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

structure Members (m : Memory) (q : Plan) (x : Item) : Prop where
  root : ∃ h, Method.Direct m x.loc h trackedCls ∧ h.fields = (x.header .live).fields
  payload : Slot m x.payload (OneField.member x.root 0 .int (.num x.value)) 0 .int .live (.num x.value)
  plan : Slot m x.plan (OneField.member x.root 8 (.ptr planTy) (.ptr q.loc))
    0 (.ptr planTy) .live (.ptr q.loc)

variable {p : Program} {m out : Memory} {x : Item} {q : Plan} {b : Budget}
  {phase : Phase} {arg : Method.Arg} {k : Code} {vs : Stack} {s : String}

theorem Members.dynamic (h : ItemAt m q x phase) : Members m q x :=
  ⟨⟨_,h.layout.direct,rfl⟩,h.payload,h.plan⟩

theorem Members.transport (h : Members m q x)
    (keep : ∀ j, x.owns j → Kept m out j) (rt : out.constantFloor = none) :
    Members out q x := by
  obtain ⟨hdr,root,fields⟩ := h.root
  refine ⟨⟨_,kept_direct root (keep _ ?_) rt,fields⟩,
    h.payload.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.payload.present).choose) rt,
    h.plan.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.plan.present).choose) rt⟩ <;>
    simp [Item.loc,Item.payload,Item.plan,Item.owns]

theorem Members.in_body (h : Members m q x) :
    Members (Method.body trackedCls x.loc arg m) q x :=
  h.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.plan.runtime)

def Receiver (m : Memory) (x : Item) :=
  ∃ a, m.lookup "this" = .ok (.loc a) ∧ m.load (.loc a) = .ok (.ptr x.loc)

theorem receiver (h : Members m q x) (distinct : arg.distinct) :
    Receiver (Method.body trackedCls x.loc arg m) x := by
  have small := (Array.getElem?_eq_some_iff.mp h.payload.present).choose
  exact Method.receiver distinct (by omega)

theorem Receiver.inner (h : Receiver m x) : Receiver m.enter x := by
  obtain ⟨a,look,read⟩ := h
  exact ⟨a,look,read⟩

theorem Members.self (h : Members m q x) (r : Receiver m x) :
    Eval p (Source.self s trackedTy) m (.loc x.loc) m := by
  obtain ⟨hdr,d,_⟩ := h.root
  obtain ⟨a,n,l⟩ := r
  exact Eval.dereference (Eval.cast (Eval.var n) (by decide) l) d.designate

theorem Members.plan_ptr (h : Members m q x) (r : Receiver m x) :
    Eval p (Source.load s Source.itemPlan trackedTy) m (.ptr q.loc) m := by
  obtain ⟨hdr,d,fields⟩ := h.root
  refine eval_read (Eval.member (h.self r) (d.member (f := ⟨"field:Tracked/plan",false,some x.plan,8⟩) ?_ rfl))
    h.plan (by simp)
  rw [fields]; rfl

theorem counter (h : Members m q x) (r : Receiver m x) (a : PlanAt m q b) :
    Eval p (Source.counter s) m (.loc q.destroyed) m :=
  Eval.member (Eval.dereference (h.plan_ptr r) a.layout.direct.designate)
    (a.layout.direct.member (f := ⟨"field:GrowthPlan/destroyed",false,some q.destroyed,8⟩) rfl rfl)

theorem test (h : Members m q x) (r : Receiver m x) (a : PlanAt m q b) :
    Eval p Source.belowMax m (boolean (b.destroyed < 2147483647)) m := by
  have max : Eval p (.lit (Source.info "40:27") 2147483647) m (.num 2147483647) m := Eval.lit
  exact Eval.binary (eval_read (counter h r a) a.destroyed (by simp)) max rfl rfl rfl rfl

def increase (m : Memory) (q : Plan) (b : Budget) :=
  put m q.destroyed (OneField.member q.root 8 .int (.num b.destroyed)) (.num (b.destroyed+1))
def counted (m : Memory) (q : Plan) (b : Budget) :=
  if b.destroyed < 2147483647 then increase m q b else m

theorem record (h : PlanAt m q b) :
    PlanAt (counted m q b) q b.record ∧ Changes m (counted m q b) 0 q.owns := by
  unfold counted Budget.record
  split
  · refine ⟨.build ?_ ?_ ?_ (h.destroyed.after (w := .num (b.destroyed+1)) trivial),
      Changes.write h.destroyed _ (by simp [Plan.destroyed,Plan.owns])⟩
    · exact h.layout.direct.transport (by simp [increase,put,Plan.destroyed,Plan.loc]) h.destroyed.runtime
    · exact h.allocations.transport (by simp [increase,put,Plan.destroyed,Plan.allocations]) h.destroyed.runtime
    · exact h.copies.transport (by simp [increase,put,Plan.destroyed,Plan.copies]) h.destroyed.runtime
  · exact ⟨h,Changes.refl _ _⟩

theorem bump (h : Members m q x) (r : Receiver m x) (a : PlanAt m q b)
    (legal : b.Legal) (ok : b.destroyed < 2147483647) :
    Exec p Source.bump m (increase m q b) := by
  intro k vs
  refine Arguments.block.trans ?_
  have rt : m.enter.constantFloor = none := a.destroyed.runtime
  have addr : Eval p (Source.counter "40:39") m.enter (.loc q.destroyed) m.enter :=
    counter (h.transport (fun _ _ _ => rfl) rt) r.inner (a.transport (fun _ _ _ => rfl) rt)
  have one : Eval p (.lit (Source.info "40:58") 1) m.enter (.num 1) m.enter := Eval.lit
  have slot := a.destroyed.transport (out := m.enter) rfl rt
  have fit := legal.2.2
  have inc := eval_increase (i := Source.info "40:39" .int .lvalue)
    rfl one addr slot (by unfold Fits at *; omega)
  exact (Exec.discard inc _ _).trans (To.leave rfl)

theorem body (h : Members m q x) (a : PlanAt m q b) (legal : b.Legal) :
    Exec p Source.trackedDtor.body (Method.frame trackedCls x.loc .none m)
      (Method.frame trackedCls x.loc .none (counted m q b)) := by
  intro k vs
  let mem := Method.body trackedCls x.loc .none m
  have here : Members mem q x := h.in_body
  have r : Receiver mem x := receiver h trivial
  have plan : PlanAt mem q b :=
    a.transport (fun _ _ lt => Method.prior lt) (Method.runtime a.destroyed.runtime)
  refine Arguments.seq.trans (Arguments.block.trans ((select (test here r plan)).trans ?_))
  by_cases ok : b.destroyed < 2147483647
  · simp only [counted,ok,decide_true,↓reduceIte]
    refine (bump here r plan legal ok _ _).trans ?_
    unfold increase mem
    rw [Method.put_body a.destroyed]
    exact To.leave rfl
  · simp only [counted,ok,decide_false,↓reduceIte]
    exact (Exec.skip _ _).trans (To.leave rfl)

end Theseus.Library.Mini.Tracked

/-! The library's scalar delete re-enters the imported Tracked destructor.
After the event, both members end and all three blocks are retired. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {q : Plan} {b : Budget} {x : Item}
  {k : Code} {vs : Stack} {i : Info} {e : Expr}

def during (m : Memory) (x : Item) (hdr : Block := x.header .live) :=
  Method.Direct.during m x.loc hdr
def done (m : Memory) (q : Plan) (b : Budget) (x : Item) (hdr : Block := x.header .live) :=
  Method.padded (counted (during m x hdr) q b) 1

theorem active (h : ItemAt m q x) : ItemAt (during m x) q x .destroying := by
  have v := h.payload.transport (out := during m x)
    (by simp [during,Method.Direct.during,OneField.replace,Item.loc,Item.payload]) h.payload.runtime
  have l := h.plan.transport (out := during m x)
    (by simp [during,Method.Direct.during,OneField.replace,Item.loc,Item.plan]) h.plan.runtime
  exact ⟨⟨h.layout.direct.destroying,⟨_,v.present⟩,⟨_,l.present⟩⟩,v,l⟩

theorem keep (outside : ¬x.owns j) (hdr : Block := x.header .live) : (during m x hdr).blocks[j]? = m.blocks[j]? := by
  have ne : x.root ≠ j := by rintro rfl; exact outside (by simp [Item.owns])
  simp [during,Method.Direct.during,OneField.replace,Item.loc,ne]

theorem during_plan (plan : PlanAt m q b) (apart : ∀ j, x.owns j → ¬q.owns j)
    (hdr : Block := x.header .live) :
    PlanAt (during m x hdr) q b :=
  plan.transport (fun j own _ => keep (fun h => apart j h own) hdr) plan.destroyed.runtime

theorem counted_plan (plan : PlanAt m q b) (apart : ∀ j, x.owns j → ¬q.owns j)
    (hdr : Block := x.header .live) :
    PlanAt (done m q b x hdr) q b.record ∧ Changes (during m x hdr) (done m q b x hdr) 1 q.owns := by
  obtain ⟨post,change⟩ := record (during_plan plan apart hdr)
  exact ⟨post.padded,change.trans (Changes.holes _ 1 _)⟩

theorem destroy_record {hdr : Block} (link : p = App.program) (h : Members m q x)
    (d : Method.Direct m x.loc hdr trackedCls) (live : hdr.phase = .live) (ok : hdr.owedAt = none)
    (shape : TwoFields.Shape hdr x.root "field:Tracked/value" "field:Tracked/plan" 0 8) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31) :
    Segment p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m)
      (.live k vs (TwoFields.erase (done m q b x hdr) x.root)) [.entered ⟨x.loc,hdr.generation,trackedDtorName⟩] := by
  have start := d.destroy (name := trackedDtorName) (code := Source.trackedDtor.body)
    (k := k) (vs := vs) rfl live ok rfl (Source.trackedDtor_def link) room
  have a : Members (during m x hdr) q x := by
    refine ⟨⟨_,d.destroying,shape.fields⟩,h.payload.transport ?_ d.runtime,
      h.plan.transport ?_ d.runtime⟩
    all_goals simp [during,Method.Direct.during,OneField.replace,Item.loc,Item.payload,Item.plan]
  have run := body (p := p) a (during_plan plan apart hdr) legal
  obtain ⟨after,changes⟩ := counted_plan plan apart hdr
  have endItem : Members (done m q b x hdr) q x :=
    a.transport (fun j mem lt => changes.same _ lt (apart j mem)) after.destroyed.runtime
  have endRoot := d.destroying.transport (out := done m q b x hdr)
    (changes.same _ (Array.getElem?_eq_some_iff.mp d.destroying.present).choose
      (apart _ (by simp [Item.owns,Item.loc]))) after.destroyed.runtime
  refine start.trans (w := []) ((run _ _).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: Method.Direct.cleanup x.loc k) (.unit :: vs)
    (Method.frame trackedCls x.loc .none (counted (during m x hdr) q b))) rfl rfl ?_
  refine Method.leave.trans ?_
  refine To.step (u := .live (Method.Direct.cleanup x.loc k) (.unit :: vs) (done m q b x hdr)) rfl rfl ?_
  refine To.step (u := .live (.destroyMembers (.loc x.loc) :: .barrier :: k) vs (done m q b x hdr))
    rfl rfl ?_
  have finalShape : TwoFields.Shape {hdr with phase := .destroying} x.root "field:Tracked/value" "field:Tracked/plan" 0 8 :=
    ⟨shape.complete,shape.whole,shape.elems,shape.pending,shape.fields⟩
  exact (TwoFields.teardown finalShape endRoot.present endItem.payload.present
    endItem.plan.present rfl rfl).trans (Segment.one rfl rfl)

theorem destroy (link : p = App.program) (h : ItemAt m q x) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31) :
    Segment p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m)
      (.live k vs (TwoFields.erase (done m q b x) x.root)) [.entered ⟨x.loc,0,trackedDtorName⟩] := by
  exact destroy_record link (Members.dynamic h) h.layout.direct rfl rfl
    ⟨by simp [Item.header],rfl,rfl,rfl,rfl⟩ plan apart legal room

theorem disposal (h : Members m q x) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (hdr : Block) :
    let out := TwoFields.erase (done m q b x hdr) x.root
    PlanAt out q b.record ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+1 ∧
    out.blocks[m.blocks.size]? = some none ∧ (∀ j, x.owns j → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?) := by
  dsimp only
  let mid := done m q b x hdr
  have size : (during m x hdr).blocks.size = m.blocks.size := by
    simp [during,Method.Direct.during,OneField.replace]
  have bound : x.root+2 < m.blocks.size := (Array.getElem?_eq_some_iff.mp h.plan.present).choose
  obtain ⟨after,change⟩ := counted_plan plan apart hdr
  have post : mid.blocks.size = m.blocks.size+1 := change.size.trans (by rw [size])
  refine ⟨?_,change.scopes,TwoFields.size.trans post,?_,?_,?_⟩
  · exact after.transport (fun j own _ => TwoFields.other (fun mem => apart j mem own))
      after.destroyed.runtime
  · rw [TwoFields.other (by unfold TwoFields.owns; omega)]
    exact change.retired _ (by omega) (by change _ < mid.blocks.size; omega)
  · exact fun _ mem => TwoFields.dead (by change _ < mid.blocks.size; omega) mem
  · intro j lt notItem notPlan
    exact (TwoFields.other notItem).trans ((change.same j (by omega) notPlan).trans (keep notItem hdr))

theorem delete (link : p = App.program) (h : ItemAt m q x) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31)
    (arg : Eval p e m (.ptr x.loc) m) :
    ∃ out, Segment p (.live (.eval (.deleteObj i false e) :: k) vs m)
        (.live k (.unit :: vs) out) [.entered ⟨x.loc,0,trackedDtorName⟩] ∧
      PlanAt out q b.record ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+1 ∧
      out.blocks[m.blocks.size]? = some none ∧ (∀ j, x.owns j → out.blocks[j]? = some none) ∧
      (∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?) := by
  refine ⟨_,?_,disposal (Members.dynamic h) plan apart (x.header .live)⟩
  have free := h.layout.direct.delete (p := p) (i := i) (name := trackedDtorName)
    (k := k) (vs := vs) rfl rfl rfl
  exact (Segment.one (w := []) (t := .live (.eval e :: .free i false :: k) vs m) rfl rfl).trans
    ((arg _ _).trans (free.trans (destroy link h plan apart legal room)))

end Theseus.Library.Mini.Tracked

/-! Automatic record declarations reserve a named destination before
the initializer. The last instruction checks both identity and liveness. -/
namespace Theseus.Library.RecordLocal
open Logic

variable {p : Program} {m mid : Memory} {id cls ctor : String} {i : Info}
    {k : Code} {vs : Stack} {a : Addr} {args : List Expr}

def binding (id cls : String) : Param := ⟨id,.record cls,false⟩

theorem beginCtor (reserve : m.reserveLocal (binding id cls) = .ok (mid,a)) :
    To p (.live (.exec (.seq [.decl (binding id cls) (.construct i ctor args)]) :: k) vs m)
      (.live (.eval (.construct i ctor args) :: .initLocal i (binding id cls) a :: k) vs mid) := by
  refine Arguments.seq.trans (Segment.one ?_ rfl)
  change [startLocal (binding id cls) (.construct i ctor args) k vs m] = _
  simp only [startLocal,reserve]
  rfl

theorem noArgs (ordinary : ctorCode i ctor [] = [.construct i ctor []]) :
    To p (.live (.eval (.construct i ctor []) :: k) vs m)
      (.live (.construct i ctor [] :: k) vs m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct =>
    simp only [List.zipIdx_nil,ordinary,List.cons_append,List.nil_append]
    exact .refl
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [ordinary,List.cons_append,List.nil_append]
    exact .refl

theorem finish (live : m.phaseAt a.block = some .live) :
    To p (.live (.initLocal i (binding id cls) a :: k) (.loc a :: vs) m)
      (.live k vs m) := by
  refine Segment.one ?_ rfl
  change [finishLocal i (binding id cls) a k (.loc a :: vs) m] = _
  have same : (Value.loc a == Value.loc a) = true := by
    change ((a.block == a.block) && (a.index == a.index)) = true
    simp
  simp only [finishLocal,pop,checked,live,same,binding,Bind.bind,Except.bind]
  rfl

end Theseus.Library.RecordLocal

namespace Theseus.Library
open Logic
theorem LocalRetire.set_holes (lt : j < bs.size) (v : Option Block) :
    (Object.holes bs n).setIfInBounds j v =
        Object.holes (bs.setIfInBounds j v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bound : j < (Object.holes bs n).size := by rw [Object.holes_size]; omega
    rw [Object.holes,Object.holes]
    simpa [Array.setIfInBounds,Array.set_push,bound,Nat.lt_succ_of_lt bound,lt] using
      congrArg (fun arr => arr.push none) ih

end Theseus.Library

/-! Constructor steps that are independent of class layout. A two-argument
call must account for both evaluation orders. Initializing a scalar field
cannot adopt a class subobject into the rollback trace. -/
namespace Theseus.Library.Initializer
open Logic

variable {p : Program} {m mid out : Memory} {e l r : Expr} {target v x y : Value}
    {t : Ty} {id ctor : String} {i : Info} {k code : Code} {vs stack : Stack}

theorem scalar (arg : Eval p e m v mid) (ty : Memory.scalarElement t = true)
    (simple : ∀ k vs, evalField none ⟨id,t,false⟩ e k vs m =
      .live (.eval e :: .initField e.info none ⟨id,t,false⟩ :: k) vs m)
    (receiver : fieldOwner mid none = .ok target)
    (write : mid.initField target ⟨id,t,false⟩ v = .ok out) :
    Exec p (.fieldInit ⟨id,t,false⟩ e) m out := by
  intro k vs
  let f : Param := ⟨id,t,false⟩
  refine To.step (u := .live (.evalField none f e :: k) vs m) ?_ rfl ?_
  · cases t <;> first | rfl | contradiction
  refine To.step (u := .live (.eval e :: .initField e.info none f :: k) vs m)
    (congrArg (fun s => [s]) (simple k vs)) rfl ?_
  refine (arg _ _).trans (Segment.one ?_ ?_)
  · change [initializeField e.info none ⟨id,t,false⟩ k (v :: vs) mid] = _
    simp [initializeField,pop,checked,receiver,write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · cases v <;> try rfl
    cases t <;> first | rfl | contradiction

theorem two (left : Eval p l m x m) (right : Eval p r m y m)
    (launch : ∀ order args, gather order args = ([x,y],vs) →
      launchCtor p i ctor order k args m false = .live code stack out) :
    To p (.live (.eval (.construct i ctor [l,r]) :: k) vs m) (.live code stack out) := by
  have both : ∀ xs, xs.Perm [l,r].zipIdx →
      To p (.live (ctorCode i ctor xs ++ k) vs m) (.live code stack out) := by
    intro xs perm
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(l,0),(r,1)],[(r,1),(l,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · refine (left _ _).trans ((right _ _).trans (Segment.one ?_ rfl))
      exact congrArg (fun s => [s]) (launch [0,1] (y :: x :: vs) rfl)
    · refine (right _ _).trans ((left _ _).trans (Segment.one ?_ rfl))
      exact congrArg (fun s => [s]) (launch [1,0] (x :: y :: vs) rfl)
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro t step
  cases step with
  | construct => exact both _ (.refl _)
  | ctorOrder _ _ perm => exact both _ perm

end Theseus.Library.Initializer
