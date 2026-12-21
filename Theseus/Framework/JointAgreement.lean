import Theseus.Framework.JointLoop

/-! Uniqueness within the admitted local plan. Every tested cursor fixes
    both physical endpoints, even if its cost also occurs on other edges.
    The operation proofs still have to establish all machine choices. -/
namespace Theseus.Framework.JointLoop.Model
open Logic.Indexed Iris

variable {σ α β : Type} {D : Model σ α β} {z t t' : Cursor σ α}
  {u v w u' v' w' : Memory} {p : Program} {site : Site p} {γ : GName}

/-- The same cursor fixes the entire next cursor, including the saved
    representation state and its paid count. -/
theorem Move.unique (first : D.Move z t) (second : D.Move z t') : t = t' := by
  cases first with
  | step left =>
    cases second with
    | step right =>
      cases left.symm.trans right
      rfl

theorem sameTest {b b' : Bool} (x : D.plan.Seen z u b v) (y : D.plan.Seen z u' b' v') :
    b = b' ∧ u = u' ∧ v = v' :=
  ⟨x.checked.1.symm.trans y.checked.1, x.holds.2.trans y.holds.2.symm,
    x.checked.2.trans y.checked.2.symm⟩

/-- No equality of charges, extents or lengths is assumed. Two independently
    certified projections at a common source must describe the same edge. -/
theorem Charge.agrees (x : D.Charge z u v t w) (y : D.Ownership γ z u' v' t' w') :
    u = u' ∧ v = v' ∧ t = t' ∧ w = w' := by
  have same := (sameTest x.seen.toSeen y.seen.toSeen).2
  have eq := Move.unique (D := D) x.seen.change.1 y.seen.change.1
  exact ⟨same.1, same.2, eq,
    x.seen.change.2.trans ((congrArg D.store eq).trans y.seen.change.2.symm)⟩

/-- A total, disjoint split on the *input* cursor. The negative side
    quantifies over every proposed guard store and outgoing edge. -/
theorem Laws.splitAt (laws : D.Laws γ site) (live : D.plan.Live z u) :
    (∃ v, D.Stop γ site z u v ∧ ∀ v' t' w', ¬D.plan.Advanced z u v' t' w') ∨
    (∃ v t w, D.Joint γ site z u v t w ∧ (∀ v', ¬D.plan.Seen z u false v') ∧
      ∀ v' t' w', D.plan.Advanced z u v' t' w' → v = v' ∧ t = t' ∧ w = w') := by
  cases h : (D.turn z).flag with
  | false =>
    have no : D.plan.Seen z u false (D.tested z) := ⟨live,h,rfl⟩
    refine .inl ⟨_,laws.stop no,?_⟩
    intro v' t' w' edge
    cases (sameTest (D := D) no edge.toSeen).1
  | true =>
    have yes : D.plan.Seen z u true (D.tested z) := ⟨live,h,rfl⟩
    obtain ⟨t,w,joint⟩ := laws.continueFrom yes
    refine .inr ⟨_,_,_,joint,?_,?_⟩
    · intro v' no
      cases (sameTest (D := D) yes no).1
    · intro v' t' w' edge
      exact (joint.charge.agrees (laws.advance edge).ownership).2

end Theseus.Framework.JointLoop.Model
