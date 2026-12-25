import Theseus.Library.Mini.MoveBody
import Theseus.Library.ReferenceExit
import Theseus.Library.Comparison

/-! Compare complete-object pointers in both evaluation orders. A
self-move skips all writes and still returns the original reference. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

def arg (t : Site) := Method.Arg.record "d24" cls t.loc
abbrev localAt (m : Memory) (s t : Site) := localMem s (arg t) m
def result (k : Code) : Code :=
  .exec Source.vectorReturn :: .leave :: .endCall assignName ty :: .barrier :: k

variable {m out : Memory} {s t : Site} {q r : State} {b : Budget}
  {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem roots (h : Ready m s q) : Root m s.root ty :=
  ⟨_,h.layout.vector.direct.present,rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem context (h : Ready m s q) : Context (localAt m s t) s q := by
  have positive := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,
    by simp [localAt,localMem,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩

theorem readSelf (h : Inside m s q) (pos : String) :
    Eval p (Source.readVar pos "this" (.ptr ty)) m (.ptr s.loc) m := by
  obtain ⟨_,look,load⟩ := h.receiver
  exact Eval.cast (Eval.var look) (by decide) load

theorem start (link : Header.Linked library p) (target : Ready m s q)
    (donor : Ready m t r) (hd : gather order stack = ([.ptr s.loc,.loc t.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live (.choose Source.compare.info [.exec (.block Source.assignSteps)] [.exec .skip] ::
        result k) (boolean (s.root != t.root) :: vs) (localAt m s t)) := by
  have dst := target.layout.vector.direct
  have enter := Method.enter_checked (barrier := true) (i := i) (arg := arg t) (cls := cls) (code := Source.assign.body)
    (result := ty) rfl (Source.assign_def link) (ordinary _ _) target.runtime space
    ⟨_,donor.layout.vector.direct.element⟩ dst.mostDerived (dst.checkCall (.inl rfl)) dst.recordName hd
  have left : Ready (localAt m s t) s q := target.body
  have right : Ready (localAt m s t) t r :=
    donor.extend (fun _ lt => Method.prior lt) (Method.runtime target.runtime)
  have look : (localAt m s t).lookup "d24" = .ok (.loc t.loc) := rfl
  have guard : Eval p Source.compare (localAt m s t) (boolean (s.root != t.root)) (localAt m s t) :=
    (roots left).eval_ne (roots right) rfl (fun _ _ => rfl)
      (readSelf ((context target).inside left.vector) "89:9")
      (Object.addressOf (Eval.var look) right.layout.vector.direct.address)
  refine enter.trans (Arguments.seq.trans (Arguments.block.trans ?_))
  refine To.step (u := .live (.eval Source.compare :: .choose Source.compare.info
    [.exec (.block Source.assignSteps)] [.exec .skip] :: result k) vs (localAt m s t)) rfl rfl ?_
  exact guard _ _

theorem finish (target : Ready m s q) (after : Ready out s r)
    (h : Method.Returning m out cls s.loc (arg t)) :
    To p (.live (result k) vs out) (.live k (.loc s.loc :: vs) (Method.restored m out)) := by
  have look : out.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩) := by
    simp only [Memory.lookup,h.scopes];rfl
  have load : out.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr s.loc) := by
    have lt := (Array.getElem?_eq_some_iff.mp target.layout.vector.direct.present).choose
    have nz : m.blocks.size ≠ 0 := by omega
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,h.receiver,↓reduceIte]
    rfl
  have inside : Inside out s r := ⟨after.vector,_,look,load⟩
  exact h.returnValue (Eval.dereference (readSelf inside "100:13") after.layout.vector.direct.designate)

theorem self (link : Header.Linked library p) (target : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.loc s.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live k (.loc s.loc :: vs) (Method.padded m 1)) := by
  have enter := start (i := i) link target target hd ordinary space
  rw [bne_self_eq_false] at enter
  refine enter.trans ((To.choose (b := false) rfl).trans ((Exec.skip _ _).trans ?_))
  have inside : Ready (localAt m s s) s q := target.body
  let cur := localAt m s s
  have h : Method.Returning m cur cls s.loc (arg s) :=
    ⟨rfl,rfl,by simp [cur,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩
  have back : Method.restored m cur = Method.padded m 1 := by
    simp [Method.restored,cur,Method.frame,Method.Arg.attach,arg,Memory.enter,
      Array.setIfInBounds,Array.set_push,Method.padded,Object.holes]
  rw [← back]
  exact finish target inside h

/-! Move assignment with two independent vectors, including destruction
of the old destination. The source ends empty on the same shared plan. -/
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
