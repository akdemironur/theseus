import M11Start

/-! A deletion changes the final item and its plan. Resetting the vacated
pointer slot completes the new prefix and preserves every earlier item. -/
namespace Theseus.Library.Mini.Pop
open Logic Logic.Indexed

def deleting (q : State) (x : Item) (j : Nat) := x.owns j ∨ q.plan.owns j
def during (s : Site) (q : State) (x : Item) (j : Nat) :=
  s.count.block = j ∨ deleting q x j

variable {m out : Memory} {s : Site} {q : State} {x y : Item} {b : Budget}
  {phase : Phase} {t : Block} {j : Nat}

theorem step (last : ItemAt m q.plan x) (plan : PlanAt m q.plan b)
    (scopes : out.scopes = m.scopes) (size : out.blocks.size = m.blocks.size+1)
    (retired : out.blocks[m.blocks.size]? = some none)
    (freed : ∀ j, x.owns j → out.blocks[j]? = some none)
    (other : ∀ j, j < m.blocks.size → ¬x.owns j → ¬q.plan.owns j → out.blocks[j]? = m.blocks[j]?) :
    Reclaim m out 1 (deleting q x) x.owns := by
  have rt : out.constantFloor = none := by
    simpa only [Memory.constantFloor,scopes] using plan.layout.direct.runtime
  refine ⟨scopes,rt,size,?_,?_,freed,?_⟩
  · intro j lo hi
    rw [show j = m.blocks.size by omega,retired]
  · intro j dead
    exact (other j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun hit => (last.occupied hit).live dead) (fun hit => (plan.layout.occupied hit).live dead)).trans dead
  · exact fun j lt no => other j lt (fun hit => no (.inl hit)) (fun hit => no (.inr hit))

theorem after (h : Ready m s (q.push x) phase)
    (deleted : Reclaim (lower m s q x) out 1 (deleting q x) x.owns) :
    Reclaim m out 1 (during s q x) x.owns := by
  have narrow : Reclaim m (lower m s q x) 0 (during s q x) (fun _ => False) :=
    (effect h).mono (fun _ eq => .inl eq) (fun _ a => a)
  exact (narrow.trans (deleted.mono (F := x.owns) (fun _ v => .inr v) (fun _ a => a))).mono
    (fun _ a => a) (fun _ a => .inr a)

theorem touched (q : State) {j : Nat} (hit : during s q x j) : (q.push x).touches s j := by
  rcases hit with rfl|item|plan
  · exact .inl (.inl s.ownsCount)
  · exact .inl (.inr (Ready.item_owns q item))
  · exact .inr plan

theorem kept (h : Ready m s (q.push x) phase) (mem : y ∈ q.items) (owned : y.owns j) :
    ¬during s q x j ∧ q.table ≠ j := by
  have inside : Mini.inside q.items j := ⟨y,mem,owned⟩
  have dyn : (q.push x).dynamic j := .inr (State.inside_push.mpr (.inl inside))
  refine ⟨?_,fun eq => h.layout.legal.before.distinct (eq.symm ▸ inside)⟩
  rintro (rfl|last|plan)
  · exact h.layout.distinct _ s.ownsCount dyn
  · exact h.layout.legal.fresh last inside
  · exact h.layout.external _ (.inr dyn) plan

theorem retained (h : Ready m s (q.push x) phase)
    (deleted : Reclaim (lower m s q x) out 1 (deleting q x) x.owns)
    (tab : LiveTable (lower m s q x) q.table t (q.items ++ [x]) q.cap) :
    VectorAt out s q phase ∧ LiveTable out q.table t (q.items ++ [x]) q.cap := by
  refine ⟨(vector h.vector).transport ?_ deleted.runtime,tab.positive,tab.legal,tab.space,
    tab.table.transport (deleted.same _ (Array.getElem?_eq_some_iff.mp tab.table.allocated.present).choose
      ?_) deleted.runtime⟩
  · intro j own lt
    exact deleted.same j lt (fun change => change.elim
      (fun last => h.layout.distinct j own (Ready.item_owns q last))
      (h.layout.external j (.inl own)))
  · rintro (item|plan)
    · exact h.tab_noitem item rfl
    · exact h.tab_noplan plan

theorem completed (h : Ready m s (q.push x) phase)
    (v : VectorAt out s q phase) (tab : LiveTable out q.table t (q.items ++ [x]) q.cap)
    (plan : PlanAt out q.plan b) (change : Reclaim m out 1 (during s q x) x.owns) :
    let result := reset out q t
    Reclaim m result 1 ((q.push x).touches s) x.owns ∧
      Ready result s q phase ∧ PlanAt result q.plan b := by
  have atIndex := slots_live (xs := q.items ++ [x]) (i := q.size) (x := x) (by simp [State.size]) q.cap
  have cell := tab.table.slot _ _ atIndex
  have rt : (reset out q t).constantFloor = none := change.runtime
  have broad := change.mono (V := (q.push x).touches s) (F := x.owns)
    (fun _ hit => touched q hit) (fun _ a => a)
  have same (j : Nat) (ne : q.table ≠ j) : (reset out q t).blocks[j]? = out.blocks[j]? := by
    simp [reset,put,ne]
  have plan' : PlanAt (reset out q t) q.plan b :=
    plan.transport (fun _ own _ => same _ (fun eq => h.tab_noplan (eq.symm ▸ own))) rt
  refine ⟨broad.then_write cell (.ptr .null) (.inl (.inr h.tab_owns)),?_,plan'⟩
  refine h.reduce (v.transport (fun j own _ => same j (Ne.symm (h.tab_ne own))) rt)
    plan'.layout (.live tab.pop) ?_
  intro y mem
  apply (h.items y (List.mem_append_left _ mem)).transport _ rt
  intro j own lt
  obtain ⟨kept,ne⟩ := kept h mem own
  exact (same j ne).trans (change.same _ lt kept)

end Theseus.Library.Mini.Pop

/-! Pop executes the imported subtraction, delete-expression and null
assignment in order. The destructor entry is an observed transition.
Both private receivers are retired and every old prefix block remains. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

section
variable {p : Program} {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {phase : Phase} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : p = App.program)

include link

theorem Pop.body (h : Ready m s (q.push x) phase) (ctx : Context m s (q.push x))
    (plan : PlanAt m q.plan b) (legal : b.Legal) (room : m.blocks.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (Source.popBody.map Instr.exec ++ k) vs m)
        (.live k vs out) [x.entry] ∧
      Reclaim m out 1 ((q.push x).touches s) x.owns ∧
      Ready out s q phase ∧ PlanAt out q.plan b.record := by
  obtain ⟨t,tab⟩ := h.fullTable
  obtain ⟨binding,last,charged,table⟩ := lowered h ctx tab plan
  have space : (lower m s q x).blocks.size + 1 ≤ 2^31 := by rw [(effect h).size]; exact room
  obtain ⟨out,run,post,scopes,size,retired,freed,other⟩ :=
    Tracked.delete (i := Source.info "150:5" .void) (k := .drop :: .exec Source.resetLast :: k)
      (vs := vs) link last charged (fun j hit => h.last_noplan j hit)
      legal space (pointer (vector h.vector) binding table)
  have deleted := step (q := q) last charged scopes size retired freed other
  have change := after h deleted
  obtain ⟨v,table'⟩ := retained h deleted table
  have binding' := ctx.keep (change.mono (V := (q.push x).touches s) (F := x.owns)
    (fun _ hit => touched q hit) (fun _ a => a)) (next := q.push x) (fun _ a => a)
  refine ⟨reset out q t,?_,completed h v table' post change⟩
  have start : To p (.live (Source.popBody.map Instr.exec ++ k) vs m)
      (.live (.eval Source.deleteLast :: .drop :: .exec Source.resetLast :: k) vs (lower m s q x)) :=
    (before h ctx _ _).trans (Segment.one rfl rfl)
  have stop : To p (.live (.drop :: .exec Source.resetLast :: k) (.unit :: vs) out)
      (.live k vs (reset out q t)) :=
    To.step rfl rfl (unbind v binding' table' _ _)
  exact start.trans (run.trans stop)

theorem pop (h : Ready m s (q.push x) phase) (plan : PlanAt m q.plan b)
    (legal : b.Legal) (ok : phase = .live ∨ phase = .destroying)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (room : m.blocks.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i popName order :: k) stack m)
        (.live k (.unit :: vs) out) [x.entry] ∧
      Reclaim m out 2 ((q.push x).touches s) x.owns ∧
      Ready out s q phase ∧ PlanAt out q.plan b.record := by
  have active := h.layout.vector.direct
  have start : To p (.live (.invoke i popName order :: k) stack m)
      (.live (Source.popBody.map Instr.exec ++ .leave :: .endCall popName .void ::
        .barrier :: k) vs (localMem s .none m)) := by
    refine (Method.enter_checked (arg := .none) (code := Source.pop.body) (cls := cls)
      (result := .void) (barrier := true) rfl (Source.pop_def link) dispatch h.runtime
      (by change m.blocks.size + 1 ≤ 2^31;omega) trivial active.mostDerived (active.checkCall ok)
      active.recordName hd).trans ?_
    exact Arguments.seq.trans Arguments.block
  obtain ⟨out,run,change,after,charged⟩ := Pop.body
    (k := .leave :: .endCall popName .void :: .barrier :: k) (vs := vs)
    link h.body h.context plan.vectorBody legal
    (by simpa [localMem,Memory.enter,Method.frame,Method.Arg.attach,Nat.add_assoc] using room)
  have untouched : ¬q.touches s m.blocks.size :=
    fun hit => h.outside (State.touches_push.mpr (.inl hit))
  refine ⟨Method.restored m out,?_,Method.restored_change change h.runtime,
    after.restore h.runtime untouched,charged.restore h.runtime (fun hit => untouched (.inr hit))⟩
  exact start.trans (run.trans (Method.finish_call change h.outside (by decide)))

end

/-! Pop is invoked with the current receiver from a new iteration scope.
Dispatch must be valid also for calls made during the vector destructor. -/
theorem State.fromLast {motive : State → Prop}
    (empty : ∀ r j c, motive ⟨r,j,[],c⟩)
    (push : ∀ q x, motive q → motive (q.push x)) : ∀ q, motive q := by
  rintro ⟨r,j,xs,c⟩
  have go : ∀ ys : List Item, motive ⟨r,j,ys.reverse,c⟩ := by
    intro ys
    induction ys with
    | nil => exact empty _ _ _
    | cons x ys ih =>
      rw [List.reverse_cons]
      exact push _ x ih
  simpa using go xs.reverse

def Dispatch (s : Site) (phase : Phase) (k : Code) : Prop :=
  ∀ {m}, Method.Direct m s.loc (s.header phase) cls →
    dispatchPhase m (.loc s.loc) k = .loc s.loc

theorem Dispatch.ordinary {s : Site} {phase : Phase} {k : Code}
    (h : Object.Ordinary k) : Dispatch s phase k := fun _ => h _ _

namespace Clear

abbrev test := loopTest Source.nonempty Source.iteration .skip
abbrev again := Instr.again Source.nonempty Source.iteration .skip

variable {p : Program} {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {phase : Phase} {k : Code} {vs : Stack}

theorem guard (h : Ready m s q phase) (ctx : Context m s q) :
    Eval p Source.nonempty m (boolean ((q.size : Int) > 0)) m := by
  have zero : Eval p (.lit (Source.info "155:16") 0) m (.num 0) m := Eval.lit
  exact Eval.binary ((ctx.inside h.vector).loadCount _) zero rfl rfl rfl rfl

theorem iteration (link : p = App.program) (h : Ready m s (q.push x) phase)
    (ctx : Context m s (q.push x)) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (ok : phase = .live ∨ phase = .destroying) (dispatch : Dispatch s phase k)
    (room : m.blocks.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.exec Source.iteration :: again :: k) vs m)
        (.live (test ++ k) vs out) [x.entry] ∧
      Reclaim m out 2 ((q.push x).touches s) x.owns ∧
      Ready out s q phase ∧ PlanAt out q.plan b.record := by
  let rest := Instr.drop :: .leave :: again :: k
  let i := Source.info "155:19" .void
  have recv : Eval p (Source.addr "155:19" ty (Source.self "155:19")) m.enter (.ptr s.loc) m.enter :=
    Object.addressOf ((ctx.enter.inside h.enter.vector).self _) h.enter.layout.vector.direct.address
  have start : To p (.live (.exec Source.iteration :: again :: k) vs m)
      (.live (.invoke i popName [0] :: rest) (.ptr s.loc :: vs) m.enter) := by
    refine Arguments.block.trans ?_
    refine To.step (u := .live (.eval Source.popCall :: rest) vs m.enter) rfl rfl ?_
    exact Arguments.call1.trans (recv _ _)
  obtain ⟨out,run,change,after,charged⟩ := pop (i := i) (order := [0]) (k := rest)
    (stack := .ptr s.loc :: vs) (vs := vs) link h.enter plan.enter legal ok rfl
    (dispatch h.enter.layout.vector.direct) room
  obtain ⟨leave,retired⟩ := change.block (p := p) (k := again :: k) (vs := vs) h.runtime
  let result := Memory.mk out.blocks m.scopes
  have stop : To p (.live rest (.unit :: vs) out) (.live (test ++ k) vs result) := by
    refine To.step rfl rfl (leave.trans ?_)
    exact To.step (u := .live (.exec .skip :: (test ++ k)) vs result) rfl rfl (Exec.skip _ _)
  exact ⟨result,start.trans (run.trans stop),retired,after.leaveBlock h.runtime,
    charged.leaveBlock h.runtime⟩

end Clear

/-! The remaining live prefix is the loop variant. Each successful
iteration releases its final allocation before continuation and changes
the plan once. The same proof applies during destruction. -/
theorem State.cleared_subset {q : State} {s : Site} {j : Nat}
    (hit : q.cleared.touches s j) : q.touches s j := by
  rcases hit with ((site | table | ⟨_,mem,_⟩) | plan)
  · exact .inl (.inl site)
  · exact .inl (.inr (.inl table))
  · cases mem
  · exact .inr plan

variable {p : Program} {m : Memory} {s : Site} {q : State} {b : Budget}
  {phase : Phase} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : p = App.program)

include link

theorem Clear.loop (h : Ready m s q phase) (ctx : Context m s q)
    (plan : PlanAt m q.plan b) (legal : b.Legal)
    (ok : phase = .live ∨ phase = .destroying) (dispatch : Dispatch s phase k)
    (room : m.blocks.size + 2*q.size ≤ 2^31) :
    ∃ out, Segment p (.live (test ++ k) vs m) (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size) (q.touches s) (inside q.items) ∧
      Ready out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) := by
  induction q using State.fromLast generalizing m b with
  | empty r j c =>
    refine ⟨m,?_,?_,h,plan⟩
    · exact (guard h ctx _ _).trans (To.choose (b := false) rfl)
    · exact (Reclaim.refl h.runtime).mono (fun _ a => a) (by simp [inside])
  | push q x ih =>
    have check := guard (p := p) h ctx
    rw [State.push_size,decide_eq_true (by omega : ((q.size+1 : Nat) : Int) > 0)] at check
    have start : To p (.live (test ++ k) vs m)
        (.live (.exec Source.iteration :: again :: k) vs m) :=
      (check _ _).trans (To.choose (b := true) rfl)
    rw [State.push_size] at room
    obtain ⟨mid,run,step,after,charged⟩ :=
      iteration (vs := vs) link h ctx plan legal ok dispatch (by omega)
    have subset : ∀ j, q.touches s j → (q.push x).touches s j :=
      fun _ hit => State.touches_push.mpr (.inl hit)
    obtain ⟨out,rest,suffix,done,final⟩ := ih after (ctx.keep step subset) charged legal.record
      (by rw [step.size]; omega)
    refine ⟨out,?_,?_,done,?_⟩
    · change Segment _ _ _ (releases (q.items ++ [x]))
      rw [releases_push]
      exact start.trans (run.trans rest)
    · rw [State.push_size,show 2*(q.size+1) = 2 + 2*q.size by omega]
      have tail := suffix.mono (F := inside q.items) subset (fun _ a => a)
      exact (step.trans tail).mono (fun _ a => a) (fun _ t => (State.inside_push.mp t).symm)
    · change PlanAt out q.plan (counted b (q.items ++ [x]))
      rw [counted_push]
      exact final

theorem clear (h : Ready m s q phase) (plan : PlanAt m q.plan b)
    (legal : b.Legal) (ok : phase = .live ∨ phase = .destroying)
    (hd : gather order stack = ([.ptr s.loc],vs)) (dispatch : Dispatch s phase k)
    (room : m.blocks.size + 2*q.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i clearName order :: k) stack m)
        (.live k (.unit :: vs) out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (q.touches s) (inside q.items) ∧
      Ready out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) := by
  let rest := Instr.leave :: .endCall clearName .void :: .barrier :: k
  have active := h.layout.vector.direct
  have start : To p (.live (.invoke i clearName order :: k) stack m)
      (.live (Clear.test ++ rest) vs (localMem s .none m)) := by
    refine (Method.enter_checked (arg := .none) (code := Source.clear.body) (cls := cls)
      (result := .void) (barrier := true) rfl (Source.clear_def link) (dispatch active) h.runtime
      (by change m.blocks.size + 1 ≤ 2^31; omega) trivial active.mostDerived (active.checkCall ok)
      active.recordName hd).trans ?_
    exact Arguments.seq.trans (Arguments.block.trans (Segment.one rfl rfl))
  obtain ⟨out,run,change,after,charged⟩ := Clear.loop (k := rest) (vs := vs)
    link h.body h.context plan.vectorBody legal ok dispatch
    (by simp only [localMem,Memory.enter,Method.frame,Method.Arg.attach,Array.size_push]; omega)
  refine ⟨Method.restored m out,?_,Method.restored_change change h.runtime,
    after.restore h.runtime (fun hit => h.outside (State.cleared_subset hit)),
    charged.restore h.runtime (fun hit => h.outside (.inr hit))⟩
  have finish : To p (.live rest vs out)
      (.live k (.unit :: vs) (Method.restored m out)) :=
    Method.finish_call change h.outside (by decide)
  simpa only [List.append_nil,List.nil_append] using start.trans (run.trans finish)

end Theseus.Library.Mini

/-! For both removal methods every disappearance is accounted for.
Original blocks of the capacity table, vector and shared plan stay
live even when every element has been removed. -/
namespace Theseus.Library.Mini

variable {s : Site} {q next : State} {m out : Memory} {phase : Phase}
  {cost j : Nat} {expired : Nat → Prop} {x : Item}

theorem Reclaimed.exact (before : Ready m s q phase) (after : Ready out s next phase)
    (step : Reclaim m out cost (q.touches s) expired)
    (split : ∀ j, q.touches s j ↔ next.touches s j ∨ expired j) :
    (Occupied m j ∧ out.blocks[j]? = some none) ↔ expired j := by
  constructor
  · rintro ⟨live,dead⟩
    have hit : q.touches s j := by
      apply Classical.byContradiction
      exact fun no => live.live ((step.same j live.lt no).symm.trans dead)
    exact ((split j).mp hit).resolve_left (fun kept => (after.occupied kept).live dead)
  · intro old
    exact ⟨before.occupied ((split j).mpr (.inr old)),step.freed j old⟩

theorem State.touches_cleared : q.touches s j ↔ q.cleared.touches s j ∨ inside q.items j := by
  constructor
  · rintro ((obj|table|elem)|plan)
    · exact .inl (.inl (.inl obj))
    · exact .inl (.inl (.inr (.inl table)))
    · exact .inr elem
    · exact .inl (.inr plan)
  · exact fun h => h.elim State.cleared_subset (fun elem => .inl (.inr (.inr elem)))

theorem Ready.clear_exact (h : Ready m s q phase) (next : Ready out s q.cleared phase)
    (step : Reclaim m out cost (q.touches s) (inside q.items)) :
    (Occupied m j ∧ out.blocks[j]? = some none) ↔ inside q.items j :=
  Reclaimed.exact h next step (fun _ => State.touches_cleared)

theorem Ready.pop_exact (h : Ready m s (q.push x) phase) (next : Ready out s q phase)
    (step : Reclaim m out cost ((q.push x).touches s) x.owns) :
    (Occupied m j ∧ out.blocks[j]? = some none) ↔ x.owns j :=
  Reclaimed.exact h next step (fun _ => State.touches_push)

end Theseus.Library.Mini

/-! Common prefix of move assignment and the destructor. First release
the live elements, then the empty table if non-null. The resulting raw
fields are usable for assignment or teardown, never element access. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic

variable {p : Program} {m : Memory} {s : Site} {q : State} {b : Budget}
  {phase : Phase} {k : Code} {vs : Stack} {j cap : Nat}

theorem Backing.dropTable (h : Backing m j [] cap) (rt : m.constantFloor = none)
    (pos arg : String) (ptr : Eval p (Source.load arg Source.data) m (.ptr ⟨j,0⟩) m) :
    ∃ out, Exec p (.eval (Source.freeSlots pos arg)) m out ∧
      Reclaim m out 0 (fun i => cap ≠ 0 ∧ j = i) (fun i => cap ≠ 0 ∧ j = i) := by
  cases h with
  | zero =>
    refine ⟨m,Exec.discard (delete_null (arr := true) ptr),?_⟩
    exact (Reclaim.refl rt).mono (fun _ a => a) (by simp)
  | live t =>
    have hit := t.table.allocated.present
    have size := released_size m j
    refine ⟨released m j,Exec.discard (t.deallocate pos arg ptr),rfl,rt,size,by omega,?_,?_,?_⟩
    · intro i dead
      refine (released_other _ ?_).trans dead
      rintro rfl
      cases hit.symm.trans dead
    · rintro i ⟨_,rfl⟩
      exact released_at hit
    · intro i _ outside
      exact released_other _ (fun eq => outside ⟨Nat.ne_of_gt t.positive,eq.symm⟩)

def Source.discard (callPos freePos arg : String) : List Stmt := [
  .eval (.call (Source.info callPos .void) clearName
    [Source.addr callPos ty (Source.self callPos)]),
  .eval (Source.freeSlots freePos arg)]

theorem discard (link : p = App.program) (h : Ready m s q phase)
    (ctx : Context m s q) (plan : PlanAt m q.plan b)
    (legal : b.Legal) (ok : phase = .live ∨ phase = .destroying)
    (dispatch : Dispatch s phase k) (room : m.blocks.size + 2*q.size + 1 ≤ 2^31)
    (callPos freePos arg : String) :
    ∃ out, Segment p (.live ((Source.discard callPos freePos arg).map Instr.exec ++ k) vs m)
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+1) (q.touches s) q.dynamic ∧
      VectorAt out s q.cleared phase ∧ PlanAt out q.plan (counted b q.items) := by
  let free := Stmt.eval (Source.freeSlots freePos arg)
  let rest := Instr.drop :: .exec free :: k
  let i := Source.info callPos .void
  let ptr := Source.addr callPos ty (Source.self callPos)
  have recv : Eval p ptr m (.ptr s.loc) m :=
    Object.addressOf ((ctx.inside h.vector).self _) h.layout.vector.direct.address
  have start : To p (.live ((Source.discard callPos freePos arg).map Instr.exec ++ k) vs m)
      (.live (.invoke i clearName [0] :: rest) (.ptr s.loc :: vs) m) := by
    refine To.step (u := .live (.eval (.call i clearName [ptr]) :: rest) vs m) rfl rfl ?_
    exact Arguments.call1.trans (recv _ _)
  obtain ⟨mid,run,change,after,charged⟩ := clear (i := i) (order := [0]) (k := rest)
    (stack := .ptr s.loc :: vs) (vs := vs) link h plan legal ok rfl dispatch room
  have bound := ctx.keep change (next := q.cleared) (fun _ => State.cleared_subset)
  obtain ⟨out,gone,released⟩ := Backing.dropTable (p := p) (j := q.table) (cap := q.cap)
    after.table after.runtime freePos arg ((bound.inside after.vector).loadData arg)
  have stop : To p (.live rest (.unit :: vs) mid) (.live k vs out) :=
    To.step rfl rfl (gone _ _)
  have tail := released.mono (V := q.touches s) (F := fun i => q.cap ≠ 0 ∧ q.table = i)
    (fun _ hit => .inl (.inr (.inl hit))) (fun _ a => a)
  refine ⟨out,?_,(change.trans tail).mono (fun _ a => a) (fun _ d => Or.symm d),?_,?_⟩
  · simpa only [List.append_nil,List.nil_append] using start.trans (run.trans stop)
  · exact after.vector.transport (fun j own lt => released.same j lt
      (fun hit => h.layout.distinct j own (.inl hit))) released.runtime
  · exact charged.transport (fun j own lt => released.same j lt
      (fun hit => h.layout.external j (.inr (.inl hit)) own)) released.runtime

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
theorem Site.entries_once (s : Site) {xs : List Item} (ok : separated xs) :
    (s.entry :: releases xs).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,releases_once ok⟩
  intro found
  obtain ⟨_,_,eq⟩ := List.mem_map.mp found
  have bad : trackedDtorName = dtorName :=
    congrArg RollbackTrace.Ticket.dtor (RollbackTrace.Event.entered.inj eq)
  exact (by decide : trackedDtorName ≠ dtorName) bad

end Theseus.Library.Mini

/-! Enter the imported destructor, release the live prefix and capacity
table, leave its receiver and end all four scalar members. The shared
budget is still live after the vector and its allocations have gone. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {q : State} {b : Budget}
  {k : Code} {vs : Stack} {j : Nat}

namespace Destruction

def during (m : Memory) (s : Site) := Method.Direct.during m s.loc (s.header .live)
def rest (s : Site) (k : Code) :=
  Instr.leave :: .endCall dtorName .void :: .barrier :: Method.Direct.cleanup s.loc k

theorem dispatch : Dispatch s .destroying (rest s k) := by
  intro m h
  have receiver : m.receiver (.loc s.loc) = .ok (s.loc,s.header .destroying) := h.recordAt
  have whole : m.mostDerived (.loc s.loc) = .ok (.loc s.loc) := by
    simp [Memory.mostDerived,receiver,Site.header,h.element,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have same : (Value.loc s.loc == .loc s.loc) = true := by
    change ((s.root == s.root) && true) = true
    simp
  simp only [dispatchPhase,rest,Method.Direct.cleanup,List.findSome?,whole,Except.toOption,
    same,Bind.bind,Option.bind]
  rfl

theorem other (ne : s.root ≠ j) : (during m s).blocks[j]? = m.blocks[j]? := by
  simp [during,Method.Direct.during,OneField.replace,Site.loc,ne]

theorem active (h : Ready m s q) (plan : PlanAt m q.plan b) :
    Ready (during m s) s q .destroying ∧ PlanAt (during m s) q.plan b := by
  have rt : (during m s).constantFloor = none := h.runtime
  have member : s.owns s.root := by simp [Site.owns]
  have p := h.vector.plan.transport (out := during m s) (other (by simp [Site.plan])) rt
  have d := h.vector.data.transport (out := during m s) (other (by simp [Site.data])) rt
  have n := h.vector.count.transport (out := during m s) (other (by simp [Site.count])) rt
  have c := h.vector.capacity.transport (out := during m s) (other (by simp [Site.capacity])) rt
  have v : VectorAt (during m s) s q .destroying :=
    ⟨⟨h.layout.vector.direct.destroying,⟨_,p.present⟩,⟨_,d.present⟩,
      ⟨_,n.present⟩,⟨_,c.present⟩⟩,p,d,n,c⟩
  have budget := plan.transport (out := during m s)
    (fun j hit _ => other (fun eq => h.layout.external j (.inl (eq ▸ member)) hit)) rt
  refine ⟨Ready.build v budget.layout (h.table.transport (other ?_) rt) ?_ h.layout.legal
    h.layout.external h.layout.distinct,budget⟩
  · intro eq
    by_cases zero : q.cap = 0
    · exact h.layout.vector.direct.nz (eq.trans (h.layout.zero zero))
    · exact h.layout.distinct _ member (.inl ⟨zero,eq.symm⟩)
  · intro x hx
    exact (h.items x hx).transport (fun j hit _ => other (fun eq =>
      h.layout.distinct j (eq ▸ member) (.inr ⟨x,hx,hit⟩))) rt

theorem restoreSite (h : Ready m s q .destroying) (v : VectorLayout out s .destroying) :
    VectorLayout (Method.restored m out) s .destroying := by
  refine v.transport ?_ h.runtime
  intro j member _
  have ne : m.blocks.size ≠ j := fun eq => h.outside (.inl (.inl (eq.symm ▸ member)))
  simp [Method.restored,ne]

theorem body (link : p = App.program) (h : Ready m s q .destroying)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (Source.destroyBody.map Instr.exec ++ rest s k)
          vs (localMem s .none m))
        (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) ∧
      PlanAt out q.plan (counted b q.items) := by
  obtain ⟨mid,run,change,v,charged⟩ := discard (vs := vs) (k := rest s k)
    link h.body h.context plan.vectorBody legal (.inr rfl) dispatch
    (by simp only [localMem,Memory.enter,Method.frame,Method.Arg.attach,Array.size_push]; omega)
    "159:5" "160:5" "160:14"
  let clean := Method.restored m mid
  have layout := restoreSite h v.layout
  have budget : PlanAt clean q.plan (counted b q.items) := charged.restore h.runtime
    (fun hit => h.outside (.inr hit))
  obtain ⟨out,step,release⟩ := layout.teardown (p := p) (k := .barrier :: k) (vs := vs)
  have finish : To p (.live (rest s k) vs mid) (.live k vs out) := by
    refine (Method.finish_call (fn := dtorName) change h.outside (by decide)).trans ?_
    exact To.step rfl rfl (step.trans (Segment.one rfl rfl))
  have before := Method.restored_change change h.runtime
  have last := release.mono (V := q.touches s) (F := s.owns)
    (fun _ hit => .inl (.inl hit)) (fun _ a => a)
  refine ⟨out,?_,(before.trans last).mono (fun _ a => a) (fun _ d => Or.symm d),?_⟩
  · have path := run.trans finish
    rw [List.append_nil] at path
    exact path
  · exact budget.transport (fun j own lt => release.same j lt
      (fun obj => h.layout.external j (.inl obj) own)) release.runtime

end Destruction

theorem destroy (link : p = App.program) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (room : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
        (.live k vs out) (s.entry :: releases q.items) ∧
      Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) ∧
      PlanAt out q.plan (counted b q.items) := by
  have start := h.layout.vector.direct.destroy (name := dtorName) (code := Source.destroy.body)
    (k := k) (vs := vs) rfl rfl rfl rfl (Source.destroy_def link) (by omega)
  have step := h.layout.vector.direct.during_change (W := q.touches s)
    (.inl (.inl (by simp [Site.owns,Site.loc])))
  obtain ⟨ready,current⟩ := Destruction.active h plan
  obtain ⟨out,run,change,charged⟩ := Destruction.body (k := k) (vs := vs)
    link ready current legal (by simpa [Destruction.during,Method.Direct.during,OneField.replace]
      using room)
  have beginBody : To p (.live (.exec Source.destroy.body :: .endCall dtorName .void ::
        .barrier :: Method.Direct.cleanup s.loc k) vs
        (Method.frame cls s.loc .none (Destruction.during m s)))
      (.live (Source.destroyBody.map Instr.exec ++ Destruction.rest s k)
        vs (localMem s .none (Destruction.during m s))) :=
    Arguments.seq.trans Arguments.block
  have final := step.trans change
  rw [Nat.zero_add] at final
  refine ⟨out,?_,final.mono (fun _ a => a) (fun _ a => .inr a),charged⟩
  exact start.trans (beginBody.trans run)

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
theorem Ready.destroy_exact {m out : Memory} {s : Site} {q : State}
    {b : Budget} {cost : Nat}
    (before : Ready m s q) (after : PlanAt out q.plan b)
    (step : Reclaim m out cost (q.touches s) (q.owns s)) :
    Expired m out (q.owns s) := by
  intro j
  constructor
  · rintro ⟨live,dead⟩
    have occupied : Occupied m j := live
    have hit : q.touches s j := by
      apply Classical.byContradiction
      exact fun no => occupied.live ((step.same j occupied.lt no).symm.trans dead)
    exact hit.resolve_right (fun plan => (after.layout.occupied plan).live dead)
  · intro old
    exact ⟨before.occupied (.inl old),step.freed j old⟩

end Theseus.Library.Mini
