import Theseus.Library.Ring.IteratorLifetime
import Theseus.Library.Padding

/-! A temporary full-expression restores all previous storage exactly
when the only writes were to the iterator. This result also applies to
a named iterator's implicit inner scope. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed

variable {f : IteratorResult} {initial m out : Memory} {cost : Nat}
  {p : Program} {k : Code} {vs : Stack}

theorem fresh {j : Nat} (owned : f.owns j) : f.bs.size ≤ j := by
  unfold owns root start at owned
  omega

theorem restored (made : f.Constructed initial) (change : Changes initial m cost f.owns)
    (gone : f.Destroyed m out) :
    out.blocks = Object.holes f.bs (f.dest.cost + cost) := by
  have size : out.blocks.size = f.bs.size + (f.dest.cost + cost) := by
    rw [gone.size,change.size,made.size,Nat.add_assoc]
  apply Array.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i f.bs.size with old|new
  · have outside : ¬ f.owns i := fun h => (Nat.not_lt_of_le (fresh h)) old
    rw [gone.same _ outside,change.same _ (by rw [made.size]; omega) outside,
      made.prior _ old,Object.holes_at old]
  rcases Nat.lt_or_ge i out.blocks.size with live|past
  · have holes := Changes.holes f.before (f.dest.cost + cost) f.owns
    have dead := holes.retired i new (by rw [holes.size]; exact size ▸ live)
    refine Eq.trans ?_ dead.symm
    by_cases own : f.owns i
    · exact gone.retired i own
    rw [gone.same i own]
    rcases Nat.lt_or_ge i initial.blocks.size with lt|ge
    · exact change.dead i (made.other i new lt own)
    · exact change.retired i ge (gone.size ▸ live)
  rw [Array.getElem?_eq_none past,Array.getElem?_eq_none (by rw [Object.holes_size]; omega)]

theorem expire (made : f.Constructed initial) (change : Changes initial m cost f.owns)
    (gone : f.Destroyed m out) :
    out.leave = Method.padded f.before (f.dest.cost + cost) := by
  have scopes := gone.scopes.trans (change.scopes.trans made.scopes)
  have dead := gone.retired f.root (.inl rfl)
  simp only [Memory.leave,scopes,scheduled,List.foldl_cons,List.foldl_nil,dead,Memory.expire]
  have same : Memory.retire out.blocks.size out.blocks f.root = out.blocks := by
    cases out.blocks.size with
    | zero => rfl
    | succ n => rw [Memory.retire,dead]
  rw [same,restored made change gone]
  rfl

theorem actions (scope : m.scopes = f.scheduled :: f.rest)
    (active : ∃ b, m.blocks[f.root]? = some (some b) ∧ b.phase = .live) :
    m.actions = [("",.loc f.site.loc)] := by
  obtain ⟨b,hb,live⟩ := active
  simp only [Memory.actions,scope,scheduled,site,List.filter_cons,hb]
  simp [live,Memory.interleaveExits,show (Phase.live != Phase.ended) = true by rfl]
  change (f.root == f.root && ((0 : Nat) == 0)) = true
  simp

theorem leave (scope : m.scopes = f.scheduled :: f.rest)
    (active : ∃ b, m.blocks[f.root]? = some (some b) ∧ b.phase = .live) :
    To p (.live (.leave :: k) vs m)
      (.live (.destroy "" (.loc f.site.loc) :: .expire :: k) vs m) := by
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode m ++ k) vs m] = _
  simp only [cleanupCode,actions scope active]
  rfl

end Theseus.Library.Ring.IteratorResult
