import Theseus.Library.Mini.GrowRun

/-! Public reserve and full-capacity push both add two private blocks
before calling copy_and_grow. One has a value parameter and the other
a local capacity. The footprint proof needs only their positions. -/
namespace Theseus.Library.Mini.Wrapper
open Logic Logic.Indexed

structure Frame (m inner : Memory) : Prop where
  size : inner.blocks.size = m.blocks.size + 2
  prior : ∀ j, Kept m inner j
  runtime : inner.constantFloor = none

def close (m out : Memory) : Memory :=
  ⟨(out.blocks.setIfInBounds (m.blocks.size+1) none).setIfInBounds m.blocks.size none,m.scopes⟩

structure Intact (m inner out : Memory) : Prop where
  scopes : out.scopes = inner.scopes
  kept : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+2 → out.blocks[j]? = inner.blocks[j]?

variable {m inner out : Memory} {s : Site} {q v : State} {b : Budget}
  {j d : Nat} {W A : Nat → Prop} {code : Int}

@[simp] theorem close_size : (close m out).blocks.size = out.blocks.size := by simp [close]

theorem close_other (free : j < m.blocks.size ∨ m.blocks.size+2 ≤ j) :
    (close m out).blocks[j]? = out.blocks[j]? := by
  simp (disch := omega) [close,Array.getElem?_setIfInBounds_ne]

theorem close_dead (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+2)
    (lt : j < out.blocks.size) : (close m out).blocks[j]? = some none := by
  rcases show j = m.blocks.size ∨ j = m.blocks.size+1 by omega with eq|eq
  all_goals
    subst j
    simp only [close,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,ite_true]
    repeat' first | rfl | omega | split

theorem close_preserves (dead : out.blocks[j]? = some none) :
    (close m out).blocks[j]? = some none := by
  rcases Nat.lt_or_ge j m.blocks.size with lt|lo
  · exact (close_other (.inl lt)).trans dead
  rcases Nat.lt_or_ge j (m.blocks.size+2) with hi|ge
  · exact close_dead lo hi (Array.getElem?_eq_some_iff.mp dead).choose
  · exact (close_other (.inr ge)).trans dead

theorem Frame.intact (f : Frame m inner) (step : Added inner out d W A)
    (contained : ∀ j, W j → j < m.blocks.size) : Intact m inner out :=
  ⟨step.scopes, fun j lo hi => step.same _ (f.size.symm ▸ hi)
    (fun hit => Nat.not_lt_of_ge lo (contained j hit))⟩

theorem Frame.added (f : Frame m inner) (step : Added inner out d W A) :
    Added m (close m out) (2+d) W A := by
  have size := f.size
  refine ⟨rfl,by rw [close_size,step.size,size,Nat.add_assoc],?_,?_,?_⟩
  · intro j dead
    exact close_preserves (step.dead _ ((f.prior j (Array.getElem?_eq_some_iff.mp dead).choose).trans dead))
  · intro j lt no
    exact (close_other (.inl lt)).trans ((step.same j (by omega) no).trans (f.prior _ lt))
  · intro j lo hi no
    rw [close_size] at hi
    rcases Nat.lt_or_ge j (m.blocks.size+2) with lt|ge
    · exact close_dead lo lt hi
    · exact close_preserves (step.holes _ (by omega) hi no)

theorem close_plan (h : Ready m s q)
    (charge : PlanAt out q.plan b) : PlanAt (close m out) q.plan b :=
  charge.transport (fun _ owned _ => close_other (.inl (h.present (.inr owned)))) h.runtime

theorem Frame.rollback (f : Frame m inner) (h : Ready m s q)
    (step : Grow.RolledBack inner out q.plan d j code)
    (old : Ready out s q) : Intact m inner out ∧
    Grow.RolledBack m (close m out) q.plan (2+d) j code ∧ Ready (close m out) s q := by
  have ge := step.fresh
  rw [f.size] at ge
  exact ⟨f.intact step.effect (fun _ hit => h.present (.inr hit)),
    ⟨f.added step.effect,by omega,(close_other (.inr ge)).trans step.error⟩,
    old.transport (fun _ owned _ => close_other (.inl (h.present owned))) h.runtime⟩

theorem Frame.success (f : Frame m inner) (h : Ready m s q)
    (step : Grow.Completed inner out s q v d)
    (next : Ready out s v) : Intact m inner out ∧
    Grow.Completed m (close m out) s q v (2+d) ∧ Ready (close m out) s v := by
  have fresh (j : Nat) (dyn : v.dynamic j) : m.blocks.size+2 ≤ j := f.size ▸ step.fresh j dyn
  have current : Ready (close m out) s v := by
    refine next.transport (fun j owned _ => close_other ?_) h.runtime
    rcases owned with (obj|dyn)|pl
    · exact .inl (h.present (.inl (.inl obj)))
    · exact .inr (fresh _ dyn)
    · exact .inl (h.present (.inr (step.shared ▸ pl)))
  have effect := f.added step.effect
  exact ⟨f.intact step.effect (fun _ hit => h.present hit),
    ⟨effect,fun j dyn => Nat.le_trans (by omega) (fresh j dyn),
      Grow.Completed.exact h current step.shared effect.same
        (fun j dyn => close_preserves ((step.expired j).mpr dyn).2),step.shared⟩,current⟩

end Theseus.Library.Mini.Wrapper
