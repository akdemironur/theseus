import Theseus.Library.Mini.HistoryModel

/-! The footprint accounting for a complete history never assumes that
the initial vector is the caller's only live object. Only the live dynamic
part of the final vector may remain in fresh slots. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed

structure Effect (m out : Memory) (s : Site) (q u : State) (d : Nat) : Prop where
  shared : u.plan = q.plan
  added : Added m out d (q.touches s) u.dynamic
  fresh : ∀ j, u.dynamic j → ¬q.dynamic j → m.blocks.size ≤ j
  expired : ∀ j, q.dynamic j → ¬u.dynamic j → out.blocks[j]? = some none

variable {m mid out : Memory} {s : Site} {q u v : State} {d n : Nat}

theorem Effect.refl (m : Memory) (s : Site) (q : State) : Effect m m s q q 0 :=
  ⟨rfl,Added.changes (.refl _ _),fun _ pos neg => (neg pos).elim,
    fun _ pos neg => (neg pos).elim⟩

theorem Effect.previous (a : Effect m mid s q u d) {j : Nat}
    (lt : j < m.blocks.size) (owns : u.touches s j) : q.touches s j := by
  rcases owns with (site|dyn)|plan
  · exact .inl (.inl site)
  · exact .inl (.inr (Classical.byContradiction (fun no => Nat.not_le_of_lt lt (a.fresh _ dyn no))))
  · exact .inr (a.shared ▸ plan)

theorem Effect.trans (a : Effect m mid s q u d) (b : Effect mid out s u v n) :
    Effect m out s q v (d+n) := by
  have sz := a.added.size
  refine ⟨b.shared.trans a.shared,
    ⟨b.added.scopes.trans a.added.scopes,by rw [b.added.size,sz,Nat.add_assoc],
      fun j dead => b.added.dead j (a.added.dead _ dead),?_,?_⟩,?_,?_⟩
  · intro j lt away
    exact (b.added.same j (by omega) (fun hit => away (a.previous lt hit))).trans
      (a.added.same j lt away)
  · intro j lo hi no
    by_cases lt : j < mid.blocks.size
    · by_cases former : u.dynamic j
      · exact b.expired j former no
      · exact b.added.dead j (a.added.holes j lo lt former)
    · exact b.added.holes j (by omega) hi no
  · intro j live no
    by_cases old : u.dynamic j
    · exact a.fresh _ old no
    · exact Nat.le_trans (by omega) (b.fresh _ live old)
  · intro j old no
    by_cases active : u.dynamic j
    · exact b.expired j active no
    · exact b.added.dead j (a.expired j old active)

theorem Effect.cover (h : Effect m out s q u d) {j : Nat} {b : Block}
    (live : out.blocks[j]? = some (some b)) :
    u.touches s j ∨ (m.blocks[j]? = some (some b) ∧ ¬q.touches s j) := by
  by_cases now : u.dynamic j
  · exact .inl (.inl (.inr now))
  have lt : j < m.blocks.size := by
    apply Nat.lt_of_not_ge
    intro lo
    cases (h.added.holes j lo (Array.getElem?_eq_some_iff.mp live).choose now).symm.trans live
  by_cases old : q.touches s j
  · rcases old with (site|dyn)|plan
    · exact .inl (.inl (.inl site))
    · cases (h.expired j dyn now).symm.trans live
    · exact .inl (.inr (h.shared.symm ▸ plan))
  · exact .inr ⟨(h.added.same j lt old).symm.trans live,old⟩

theorem Effect.drop (step : Effect m.enter out s q u d) :
    Effect m ⟨out.blocks,m.scopes⟩ s q u d :=
  ⟨step.shared,⟨rfl,step.added.size,step.added.dead,step.added.same,step.added.holes⟩,
    step.fresh,step.expired⟩

theorem Effect.read (step : Changes m out d (fun _ => False)) : Effect m out s q q d :=
  ⟨rfl,Added.changes (step.widen (fun _ no => no.elim)),fun _ hit no => (no hit).elim,
    fun _ hit no => (no hit).elim⟩

theorem Effect.replaced (step : Grow.Completed m out s q u d) : Effect m out s q u d :=
  ⟨step.shared,step.effect,fun j live _ => step.fresh j live,
    fun j old _ => ((step.expired j).mpr old).2⟩

theorem Effect.snoc {x : Item} (step : Added m out d (q.touches s) x.owns)
    (fresh : m.blocks.size ≤ x.root) : Effect m out s q (q.push x) d := by
  have same (j) : (q.push x).dynamic j ↔ q.dynamic j ∨ x.owns j := by
    simp only [State.dynamic,State.inside_push,or_assoc];rfl
  refine ⟨rfl,⟨step.scopes,step.size,step.dead,step.same,?_⟩,?_,?_⟩
  · exact fun j lo hi no => step.holes j lo hi (fun hit => no ((same j).mpr (.inr hit)))
  · intro j hit no
    exact Nat.le_trans fresh (((same j).mp hit).resolve_left no).1
  · exact fun j old no => (no ((same j).mpr (.inl old))).elim

theorem Effect.shrink {E : Nat → Prop}
    (step : Reclaim m out d (q.touches s) E) (plan : u.plan = q.plan)
    (subset : ∀ j, u.dynamic j → q.dynamic j)
    (gone : ∀ j, q.dynamic j → ¬u.dynamic j → E j) :
    Effect m out s q u d :=
  ⟨plan,⟨step.scopes,step.size,step.dead,step.same,fun j lo hi _ => step.holes j lo hi⟩,
    fun j live no => (no (subset j live)).elim,fun j old no => step.freed _ (gone j old no)⟩

end Theseus.Library.Mini.History
