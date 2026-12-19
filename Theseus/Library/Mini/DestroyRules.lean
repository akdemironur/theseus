import Theseus.Library.Mini.Destruction
import Theseus.Library.Mini.Exchange

/-! Exchange the vector and plan permissions for the updated budget
alone. The physical footprint proof rules out dropping live elements
or silently consuming an unrelated framing allocation. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem Ready.destroy_exact {m out : Memory} {s : Site} {q : State}
    {b : Budget} {cost : Nat}
    (before : Ready m s q) (after : PlanAt out q.plan b)
    (step : Reclaim m out cost (q.touches s) (q.owns s)) :
    Expired m out (q.owns s) := by
  intro j
  constructor
  · rintro ⟨live,dead⟩
    have occupied : Occupied m j := live
    have hit : q.touches s j := by
      apply Classical.byContradiction
      exact fun no => occupied.live ((step.same j occupied.lt no).symm.trans dead)
    exact hit.resolve_right (fun plan => (after.layout.occupied plan).live dead)
  · intro old
    exact ⟨before.occupied (.inl old),step.freed j old⟩

theorem destructor {p : Program} (link : Header.Linked library p) :
    Destructor p concrete concretePlan := by
  intro γ m s q b k vs live valid legal room
  refine Rule.inspect (usingPlan.read (s := s) (q := q) (m := m) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  obtain ⟨out,path,step,charged⟩ := destroy (k := k) (vs := vs) link h plan legal room
  refine Rule.lift (out := out) (exit := .fall) (word := s.entry :: releases q.items) path ?_
  unfold destroyed
  rw [show concretePlan.own = budget from rfl]
  iintro ⟨W,V⟩
  imod usingPlan.retire h plan charged step.same $$ [$W $V] with ⟨W,B⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,s.entries_once h.layout.legal.separate,step,h.destroy_exact charged step,
    charged.layout⟩

theorem planDestructor (p : Program) : PlanDestructor p concretePlan := by
  intro γ m r b k vs live
  change PlanLayout m r at live
  rw [show concretePlan.own = budget from rfl]
  refine Rule.inspect (budget.read (b := b) live) ?_
  intro h
  obtain ⟨out,path,step⟩ := live.destroy (p := p) (k := k) (vs := vs)
  refine Rule.lift (out := out) (exit := .fall) (word := []) path ?_
  have consume := heap.exchange (γ := γ) (ys := []) (planBatch.covers h)
    (by simp) (by simp) (by simp) step.same step.runtime
  unfold budget
  iintro ⟨W,B⟩
  imod consume $$ [$W $B] with ⟨W,-⟩
  imodintro
  iframe
  ipureintro
  refine ⟨rfl,rfl,step,?_⟩
  intro j
  constructor
  · rintro ⟨occupied,dead⟩
    have prior : Occupied m j := occupied
    apply Classical.byContradiction
    exact fun no => prior.live ((step.same j prior.lt no).symm.trans dead)
  · intro old
    exact ⟨live.occupied old,step.freed j old⟩

end Theseus.Library.Mini
