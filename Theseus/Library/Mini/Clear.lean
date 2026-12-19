import Theseus.Library.Mini.ClearStep

/-! The remaining live prefix is the loop variant. Each successful
iteration releases its final allocation before continuation and changes
the plan once. The same proof applies during destruction. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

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
