import Theseus.Library.Mini.PopEffect
import Theseus.Library.Mini.TrackedDelete

/-! Pop executes the imported subtraction, delete-expression and null
assignment in order. The destructor entry is an observed transition.
Both private receivers are retired and every old prefix block remains. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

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

end Theseus.Library.Mini
