import Theseus.Library.Mini.PopEffect
import Theseus.Library.Mini.TrackedDelete
import Theseus.Logic.ManyRules

/-! Pop executes the imported subtraction, delete-expression and null
assignment in order. The destructor entry is an observed transition.
Both private receivers are retired and every old prefix block remains. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

section
variable {p : Program} {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {phase : Phase} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked library p)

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

theorem iteration (link : Header.Linked library p) (h : Ready m s (q.push x) phase)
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
  (link : Header.Linked library p)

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
