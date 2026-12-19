import Theseus.Library.Mini.Discard
import Theseus.Library.Mini.Members
import Theseus.Library.Mini.DestroyAPI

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

theorem body (link : Header.Linked library p) (h : Ready m s q .destroying)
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


theorem destroy (link : Header.Linked library p) (h : Ready m s q)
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
