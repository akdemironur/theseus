import Theseus.Memory

namespace Theseus.Memory

/-- Agreement on one set of blocks, together with the scope stack that
    records declarations and destructor responsibilities. -/
structure SameBlocks (s : Nat → Prop) (m n : Memory) : Prop where
  scopes : n.scopes = m.scopes
  keep : ∀ j, s j → n.blocks[j]? = m.blocks[j]?

theorem SameBlocks.refl (s : Nat → Prop) (m : Memory) : SameBlocks s m m :=
  ⟨rfl, fun _ _ => rfl⟩

theorem SameBlocks.trans (a : SameBlocks s m n) (b : SameBlocks s n u) : SameBlocks s m u :=
  ⟨b.scopes.trans a.scopes, fun j h => (b.keep j h).trans (a.keep j h)⟩

theorem SameBlocks.restrict (same : SameBlocks s m n) (contained : ∀ j, t j → s j) :
    SameBlocks t m n := ⟨same.scopes, fun j h => same.keep j (contained j h)⟩

/-- An edit reads only these blocks and the common bindings. Replaying
    on an agreeing store produces the same changes here and leaves the
    rest of that store intact. A rejected edit preserves its exact fault.
    This property is local to a starting store and can use its invariants. -/
structure LocalEdit (s : Nat → Prop) (m : Memory) (edit : Memory → Except Fault Memory) : Prop where
  success : ∀ {n out}, SameBlocks s m n → edit m = .ok out →
    ∃ after, edit n = .ok after ∧ SameBlocks s out after ∧ SameBlocks (fun j => ¬s j) n after
  failure : ∀ {n f}, SameBlocks s m n → edit m = .error f → edit n = .error f

theorem LocalEdit.pure (s : Nat → Prop) (m : Memory) :
    LocalEdit s m (fun n => .ok n) := by
  constructor
  · rintro n out same h
    cases h
    exact ⟨_, rfl, same, .refl _ _⟩
  · intro n f same h; contradiction

/-- Locality is closed under sequencing. The second proof need only
    cover actual successful intermediate stores. -/
theorem LocalEdit.bind {s : Nat → Prop} {m : Memory} {first next : Memory → Except Fault Memory}
    (a : LocalEdit s m first) (b : ∀ mid, first m = .ok mid → LocalEdit s mid next) :
    LocalEdit s m (fun n => first n >>= next) := by
  constructor
  · intro n out same ok
    cases start : first m with
    | error f => rw [start] at ok; contradiction
    | ok mid =>
      rw [start] at ok
      obtain ⟨mid', start', inside, outside⟩ := a.success same start
      obtain ⟨after, finish, result, frame⟩ := (b mid start).success inside ok
      exact ⟨_, by rw [start']; exact finish, result, outside.trans frame⟩
  · intro n f same bad
    cases start : first m with
    | error g =>
      rw [start] at bad
      rw [a.failure same start]
      exact bad
    | ok mid =>
      rw [start] at bad
      obtain ⟨mid', start', inside, _⟩ := a.success same start
      rw [start']
      exact (b mid start).failure inside bad

theorem LocalEdit.frame (edit : LocalEdit s m action) (ok : action m = .ok out) :
    SameBlocks (fun j => ¬s j) m out := by
  obtain ⟨after, result, _, frame⟩ := edit.success (.refl _ _) ok
  rw [ok] at result
  cases result
  exact frame

end Theseus.Memory
