import Theseus.Applications.ChainClear
import Theseus.Library.IntList.Closing
import Theseus.Framework.FinalCall

namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed IntList.Destructor

variable {m : Memory} {s : Site} {xs : List Node} {k : Code} {vs : Stack} {p : Program}

def endDecl := cpp_select% (definition library dtorName)

theorem framedDrain (h : Ready m s xs .destroying) :
    drain (Method.body cls s.loc .none m) s xs = Method.body cls s.loc .none (drain m s xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons n xs ih =>
    have go : detach (Method.body cls s.loc .none m) s n xs =
        Method.body cls s.loc .none (detach m s n xs) := by
      unfold detach IntList.advance Method.body
      rw [put_enter,put_frame h.headSlot,erase_enter]
      exact congrArg Memory.enter (erase_frame h.held.layout.bound rfl)
    rw [drain,drain,go]
    exact ih h.detach

theorem destructorPhase (h : Active m s .destroying) :
    dispatchPhase m (.loc s.loc) (reclaimTail (single s) dtorName k) = .loc s.loc := by
  have receiver : m.receiver (.loc s.loc) = .ok (s.loc,s.header .destroying) := h.recordAt
  have whole : m.mostDerived (.loc s.loc) = .ok (.loc s.loc) := by
    simp [Memory.mostDerived,receiver,Site.header,h.element,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have same : (Value.loc s.loc == .loc s.loc) = true := by
    change ((s.root == s.root) && true) = true
    simp
  have ready : (do
      let v ← (m.mostDerived (.loc s.loc)).toOption
      guard (v == Value.loc s.loc)
      pure (Value.loc s.loc)) = some (.loc s.loc) := by
    rw [whole]
    simp [Except.toOption,same]
    rfl
  have found (f : Instr → Option Value) (x : f .drop = none)
      (y : f .leave = none) (z : f (.endCall dtorName .void) = none)
      (b : f .barrier = none) (a : f (.destroyMembers (.loc s.loc)) = some (.loc s.loc)) :
      ((reclaimTail (single s) dtorName k).findSome? f).getD (.loc s.loc) = .loc s.loc := by
    simp [reclaimTail,OneField.tail,show (single s).loc = s.loc from rfl,List.findSome?,x,y,z,b,a]
  unfold dispatchPhase
  apply found _ rfl rfl rfl rfl
  exact ready

theorem endPath (link : Header.Linked library p) (h : Ready m s xs) (g : Guarded m)
    (space : m.blocks.size + 2 + xs.length ≤ 2^31) :
    ∃ last, Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live k vs last) [.entered ⟨s.loc,0,dtorName⟩] ∧ Destroyed s xs m last ∧ Guarded last := by
  have active := Destructor.ready h
  have env := (Environment.frame (arg := .none) active trivial).enter
  have obs := env.inside active (.inr rfl)
  have call : Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s xs))
      [.entered ⟨s.loc,0,dtorName⟩] := by
    apply Definition.finalCall (d := endDecl.link link) (s := single s)
      rfl rfl (show dtorName ≠ "main" by decide) h.nz h.header h.runtime (by omega)
    · exact Object.addressOf (receiver obs).stableSelf.plain obs.active.address
    have bound : (Method.body cls s.loc .none (during m s)).blocks.size + 1 + xs.length ≤ 2^31 := by
      simpa [Method.body,Method.Arg.cost,Nat.add_assoc] using space
    have path (i : Info) := clearPath (i := i) (args := .ptr s.loc :: vs) (order := [0]) (vs := vs)
      (k := reclaimTail (single s) dtorName k) link (env.ready active) (.inr rfl)
      (env.guard (Destructor.guarded h g)) rfl (destructorPhase obs.active) bound
    unfold cleared at path
    erw [framedDrain active] at path
    exact path _
  refine ⟨_,call.trans ?_,Destructor.effects h g⟩
  have current : Ready (after m s xs) s [] .destroying :=
    active.drain.transport (fun _ own => Object.holes_at (active.drain.layout.owned own) _) active.drain.runtime
  exact (OneField.teardown (s := single s) (t := ptrTy) (v := .ptr .null)
    (Nat.lt_succ_self _) current.header current.field.present rfl).trans (Segment.one rfl rfl)

end Theseus.Applications.Nodes
