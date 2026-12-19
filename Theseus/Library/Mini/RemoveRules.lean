import Theseus.Library.Mini.Exchange
import Theseus.Library.Mini.ExactRemoval

/-! Lift both shrinking methods using a single resource exchange.
The implementation supplies a full source segment. The public rules
require no member names or knowledge of the physical representation. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

private theorem liftRemoval {m out : Memory} {s : Site} {q next : State}
    {b : Budget} {xs : List Item} {cost : Nat} {γ : GName} {k : Code}
    {vs : Stack} {p : Program} {start : Theseus.State}
    (h : Ready m s q) (plan : PlanAt m q.plan b)
    (run : Segment p start (.live k (.unit :: vs) out) (releases xs))
    (step : Reclaim m out cost (q.touches s) (inside xs))
    (after : Ready out s next) (charged : PlanAt out next.plan (counted b xs))
    (split : ∀ j, q.touches s j ↔ next.touches s j ∨ inside xs j)
    (sep : separated xs) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b) k vs
      (removed concrete concretePlan γ m s q next b xs cost) := by
  refine Rule.lift (out := out) (exit := .value .unit) (word := releases xs) run ?_
  unfold removed
  iintro ⟨W,V⟩
  imod usingPlan.exchange h plan after charged
    (fun j hit => .inl ((split j).mpr (.inl hit))) step.same $$ [$W $V] with ⟨W,V⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,releases_once sep,step,fun _ => Reclaimed.exact h after step split,
    after.layout,charged.layout⟩

theorem removals {p : Program} (link : Header.Linked library p) :
    Removals p concrete concretePlan := by
  constructor
  · intro q x γ m s b k vs live valid legal ordinary room i order stack hd
    refine Rule.inspect (usingPlan.read (s := s) (q := q.push x) (m := m) (b := b) live valid) ?_
    rintro ⟨h,plan⟩
    obtain ⟨out,run,change,after,charged⟩ := pop (i := i) (k := k)
      link h plan legal (.inl rfl) hd (ordinary _ _) room
    have single : inside [x] = x.owns := by funext j; simp [inside]
    refine liftRemoval h plan run ?_ after charged ?_ (by simp [separated])
    · rw [single]; exact change
    · intro j; rw [single]; exact State.touches_push
  · intro q γ m s b k vs live valid legal ordinary room i order stack hd
    refine Rule.inspect (usingPlan.read (s := s) (q := q) (m := m) (b := b) live valid) ?_
    rintro ⟨h,plan⟩
    obtain ⟨out,run,change,after,charged⟩ := clear (i := i) (k := k)
      link h plan legal (.inl rfl) hd (Dispatch.ordinary ordinary)
      (by rw [← Nat.add_assoc] at room; exact room)
    exact liftRemoval h plan run change after charged
      (fun _ => State.touches_cleared) h.layout.legal.separate

end Theseus.Library.Mini
