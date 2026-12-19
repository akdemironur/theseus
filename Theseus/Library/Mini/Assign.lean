import Theseus.Library.Mini.MoveCall

/-! Move assignment with two independent vectors, including destruction
of the old destination. The source ends empty on the same shared plan. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

variable {m out : Memory} {s t : Site} {q r : State} {b : Budget}
  {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem distinct (apart : ∀ j, q.owns s j → ¬r.owns t j) : s.root ≠ t.root := by
  intro eq
  exact apart s.root (.inl (by simp [Site.owns])) (.inl (by simp [Site.owns,eq]))

theorem assign (link : Header.Linked library p) (target : Ready m s q)
    (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (hd : gather order stack = ([.ptr s.loc,.loc t.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i assignName order :: k) stack m)
        (.live k (.loc s.loc :: vs) out) (releases q.items) ∧
      Reclaim m out (2*q.size+2) (writes s t q) q.dynamic ∧
      Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan (counted b q.items) := by
  have enter := start (i := i) link target donor hd ordinary (by omega)
  rw [bne_iff_ne.mpr (distinct apart)] at enter
  have beginBranch : To p (.live (.invoke i assignName order :: k) stack m)
      (.live (.exec (.block Source.assignSteps) :: result k) vs (localAt m s t)) :=
    enter.trans (To.choose (b := true) rfl)
  have active : Ready (localAt m s t) t r :=
    donor.extend (fun _ lt => Method.prior lt) (Method.runtime target.runtime)
  have current : PlanAt (localAt m s t) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime target.runtime)
  obtain ⟨out,run,effect,left,right,budget⟩ := branch (vs := vs) (k := result k) link
    target.body active current legal shared apart (context target) rfl (fun m a => ordinary m a)
    (by simp only [localMem,arg,Memory.enter,Method.frame,Method.Arg.attach,
      Array.size_push]; omega)
  have free : ¬writes s t q m.blocks.size :=
    fun hit => hit.elim target.outside (fun own => donor.outside (.inl (.inl own)))
  obtain ⟨frame,change⟩ := Method.Returning.reclaimed effect target.runtime free
  have endCall := finish (p := p) (k := k) (vs := vs) target left frame
  refine ⟨Method.restored m out,?_,change,
    left.restore target.runtime (fun hit => (before shared hit).elim target.outside donor.outside),
    right.restore donor.runtime (fun hit => donor.outside (movedFrom hit)),
    budget.restore target.runtime (fun hit => target.outside (.inr hit))⟩
  have path := beginBranch.trans (run.trans endCall)
  rw [List.append_nil,List.nil_append] at path
  exact path

end Theseus.Library.Mini.Transfer
