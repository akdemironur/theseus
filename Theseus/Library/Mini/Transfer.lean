import Theseus.Library.Mini.MoveFields
import Theseus.Library.Mini.MoveModel

/-! Disjoint vectors with one common plan can exchange ownership by
transferring the complete fields and resetting the donor. No member
write can overwrite an element or change the table contents. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

variable {m mid out : Memory} {s t : Site} {q r : State} {b : Budget}

theorem empty (v : VectorAt m t (State.empty q.plan)) (plan : PlanLayout m q.plan)
    (external : ∀ j, t.owns j → ¬q.plan.owns j) : Ready m t (State.empty q.plan) := by
  refine Ready.build v plan .zero (by simp [State.empty]) (State.empty_legal _) ?_ ?_
  · rintro j (obj|⟨pos,_⟩|⟨_,hx,_⟩)
    · exact external _ obj
    · exact (pos rfl).elim
    · cases hx
  · simp [State.empty,State.dynamic,Mini.inside]

theorem adopt (donor : Ready m t r) (v : VectorAt out s r) (plan : PlanLayout out r.plan)
    (keep : ∀ j, r.dynamic j → Kept m out j) (external : ∀ j, s.owns j → ¬r.plan.owns j)
    (distinct : ∀ j, s.owns j → ¬r.dynamic j) : Ready out s r := by
  have rt := v.data.runtime
  refine Ready.build v plan ?_ (fun x hx => (donor.items _ hx).transport
    (fun j hit => keep j (.inr ⟨x,hx,hit⟩)) rt) donor.layout.legal ?_ distinct
  · have saved : r.cap ≠ 0 → out.blocks[r.table]? = m.blocks[r.table]? := by
      intro nz
      have hit : r.dynamic r.table := .inl ⟨nz,rfl⟩
      exact keep _ hit (donor.present (.inl (.inr hit)))
    have table := donor.table
    rcases r with ⟨p,j,xs,cap⟩
    cases table with
    | zero => exact .zero
    | live tab => exact Backing.transport (.live tab) (saved (Nat.ne_of_gt tab.positive)) rt
  · rintro j (site|dyn)
    · exact external j site
    · exact donor.layout.external _ (.inr dyn)


theorem updates (target : ∀ j, s.owns j → ¬q.plan.owns j) (donor : Ready m t r)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (change : Changes m out 0 (fun j => s.owns j ∨ t.owns j))
    (left : VectorAt out s r) (right : VectorAt out t (State.empty r.plan))
    (plan : PlanAt m q.plan b) :
    Ready out s r ∧ Ready out t (State.empty r.plan) ∧ PlanAt out q.plan b := by
  have external (j : Nat) (hit : s.owns j) : ¬r.plan.owns j :=
    shared.symm ▸ target j hit
  have distinct (j : Nat) (hit : s.owns j) : ¬r.dynamic j :=
    fun dyn => apart j (.inl hit) (.inr dyn)
  have keep (j : Nat) (dyn : r.dynamic j) : Kept m out j :=
    fun lt => change.same j lt (fun hit => hit.elim
      (fun member => distinct _ member dyn) (fun member => donor.layout.distinct _ member dyn))
  have live := plan.transport (out := out) (fun j owns lt => change.same j lt
    (fun hit => hit.elim (fun member => target j member owns)
      (fun member => donor.layout.external j (.inl member) (shared.symm ▸ owns)))) left.data.runtime
  have now : PlanLayout out r.plan := shared.symm ▸ live.layout
  exact ⟨adopt donor left now keep external distinct,
    empty (q := r) right now (fun j member => donor.layout.external j (.inl member)),live⟩

end Theseus.Library.Mini.Transfer
