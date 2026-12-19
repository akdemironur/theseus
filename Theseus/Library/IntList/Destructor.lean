import Theseus.Library.IntList.Automatic
import Theseus.Library.IntList.Clear

/-! The destructor calls the linked clear method during destruction.
Its pending destroyMembers instruction controls dispatch, independent
of the caller tail. -/
namespace Theseus.Library.IntList.Destructor
open Logic

def single (s : Site) : OneField.Site := ⟨cls,s.id,"d4",s.root,s.root+1⟩
def during (m : Memory) (s : Site) := OneField.ending m (single s)
def after (m : Memory) (s : Site) (xs : List Node) :=
  Method.padded (drain (during m s) s xs) (xs.length+1+1)
def tail (s : Site) (k : Code) := OneField.tail (single s) k

variable {p : Program} {m : Memory} {s : Site} {xs : List Node} {k : Code} {vs : Stack}

@[simp] theorem during_size : (during m s).blocks.size = m.blocks.size := by
  simp [during,OneField.ending,OneField.replace]

theorem ready (h : Ready m s xs) : Ready (during m s) s xs .destroying := by
  have lt : s.root < m.blocks.size := Nat.lt_trans (Nat.lt_succ_self _) h.layout.bound
  refine ⟨h.nz,?_,h.field.transport ?_ h.runtime,h.chain.transport ?_ h.runtime,h.sep,h.distinct⟩
  · simp [during,OneField.ending,OneField.replace,single,lt]
    rfl
  · simp [during,OneField.ending,OneField.replace,single,Site.field]
  · intro j hj
    have ne : s.root ≠ j := by
      rintro rfl
      exact h.distinct _ (by simp [Site.owns]) hj
    simp [during,OneField.ending,OneField.replace,single,ne]

theorem guarded (h : Ready m s xs) (g : Guarded m) : Guarded (during m s) := by
  simpa only [Guarded,during,OneField.ending,OneField.replace,single,
    Array.getElem?_setIfInBounds_ne h.nz] using g

private theorem drain_frame (h : Ready m s xs .destroying) :
    drain (localMem s .none m) s xs = localMem s .none (drain m s xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons n xs ih =>
    have step : detach (localMem s .none m) s n xs = localMem s .none (detach m s n xs) := by
      unfold detach advance localMem Method.body
      rw [put_enter,put_frame h.headSlot,erase_enter]
      exact congrArg Memory.enter (erase_frame h.held.layout.bound rfl)
    rw [drain,drain,step]
    exact ih h.detach

private theorem dispatch (h : Active m s .destroying) :
    dispatchPhase m (.loc s.loc) (.drop :: exitCode dtorName .void (tail s k)) = .loc s.loc := by
  have receiver : m.receiver (.loc s.loc) = .ok (s.loc,s.header .destroying) := h.recordAt
  have whole : m.mostDerived (.loc s.loc) = .ok (.loc s.loc) := by
    simp [Memory.mostDerived,receiver,Site.header,h.element,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have same : (Value.loc s.loc == .loc s.loc) = true := by
    change ((s.root == s.root) && true) = true
    simp
  simp only [dispatchPhase,exitCode,tail,OneField.tail,show (single s).loc = s.loc from rfl,
    ↓reduceIte,List.findSome?,whole,Except.toOption,same,Bind.bind,Option.bind]
  rfl

theorem run (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s xs))
      [.entered ⟨s.loc,0,dtorName⟩] := by
  have first := OneField.enter (s := single s) (body := Source.destroy.body) (name := dtorName)
    (p := p) (k := k) (vs := vs) (Source.destroy_def link) rfl h.nz h.header h.runtime (by omega)
  let cur := localMem s .none (during m s)
  let rest := exitCode dtorName .void (tail s k)
  have active := ready h
  have env := (Environment.frame (arg := .none) active trivial).enter
  have src : Ready cur s xs .destroying := env.ready active
  have obs := env.inside active (.inr rfl)
  have bound : cur.blocks.size + 1 + xs.length ≤ 2^31 := by
    simpa [cur,localMem,Method.body,Method.Arg.cost,Nat.add_assoc] using space
  refine first.trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval (.call (Source.info "44:25" .void) clearName
    [.unary (Source.info "44:25" (.ptr ty)) "&" false (Source.objectAt "44:25")])
    :: .drop :: rest) vs cur) rfl rfl ?_
  refine Arguments.call1.trans ?_
  refine ((Object.addressOf (obs.obj _) obs.active.address) _ _).trans ?_
  refine (clear (vs := vs) link src (.inr rfl) (env.guard (guarded h g)) rfl
    (dispatch obs.active) bound).trans ?_
  refine To.step (u := .live rest vs (cleared cur s xs)) rfl rfl ?_
  have eq : cleared cur s xs = (Method.padded
      (Method.frame cls s.loc .none (drain (during m s) s xs)) (xs.length+1)).enter := by
    unfold cleared cur
    rw [drain_frame active]
    rfl
  rw [eq]
  refine (Arguments.leave rfl).trans ?_
  refine (finish_void (s := s) (m := drain (during m s) s xs) (fn := dtorName)
    (n := xs.length+1) (by decide)).trans ?_
  exact Segment.one rfl rfl

end Theseus.Library.IntList.Destructor
