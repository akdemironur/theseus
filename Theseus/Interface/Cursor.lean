import Theseus.Interface.Induction

/-! When is a summary of the input enough for an invariant? For scans
with a cancellable update and a unique successful exit, all valid
invariants agree on every in-range head. The summary must determine the
whole canonical head at a given position, even before correctness is known. -/
namespace Theseus.Induction

variable {X S K : Type} {p : Problem X S}

structure Cursor (p : Problem X S) where
  index : S → Nat
  size : X → Nat
  first : ∀ x, index (p.start x) = 0
  test : ∀ x s, p.guard x s ↔ index s < size x
  step : ∀ x s, index s < size x → index (p.next x s) = index s + 1

/-- The mathematical state after i updates. Used only for i ≤ size. -/
def position (p : Problem X S) (x : X) : Nat → S
  | 0 => p.start x
  | i+1 => p.next x (position p x i)

namespace Cursor
variable (c : Cursor p)

structure Cancellable : Prop where
  cancel : ∀ x s t, p.allowed x → c.index s = c.index t → c.index s < c.size x →
    p.next x s = p.next x t → s = t
  unique : ∀ x s t, p.allowed x → c.index s = c.size x → c.index t = c.size x →
    p.post x s → p.post x t → s = t

theorem index_position (x : X) (i : Nat) (h : i ≤ c.size x) :
    c.index (position p x i) = i := by
  induction i with
  | zero => exact c.first x
  | succ i ih =>
    have atI := ih (by omega)
    rw [position, c.step _ _ (by omega), atI]

theorem reached {j : Candidate X S} (ok : Valid p j) (x : X) (hx : p.allowed x)
    (i : Nat) (h : i ≤ c.size x) : j x (position p x i) := by
  induction i with
  | zero => exact ok.entry _ hx
  | succ i ih =>
    apply ok.step _ _ hx (ih (by omega))
    rw [c.test, c.index_position _ _ (by omega)]
    omega

/-- Equal indices and equal residual outputs force equal heads. The
validity hypotheses force the outputs. No correctness premise is needed. -/
theorem determined (rev : c.Cancellable) {j : Candidate X S} (ok : Valid p j)
    (x : X) (hx : p.allowed x) (s t : S) (hs : j x s) (ht : j x t)
    (eq : c.index s = c.index t) (le : c.index s ≤ c.size x) : s = t := by
  induction gap : c.size x - c.index s generalizing s t with
  | zero =>
    have last (y : S) (h : j x y) (endAt : c.index y = c.size x) : p.post x y :=
      ok.exit x y hx h (by simp [← Bool.not_eq_true, c.test, endAt])
    exact rev.unique x s t hx (by omega) (by omega) (last _ hs (by omega)) (last _ ht (by omega))
  | succ n ih =>
    have ls : c.index s < c.size x := by omega
    have lt : c.index t < c.size x := by omega
    have a := c.step x s ls
    have b := c.step x t lt
    exact rev.cancel x s t hx eq ls <| ih _ _
      (ok.step _ _ hx hs ((c.test x s).mpr ls))
      (ok.step _ _ hx ht ((c.test x t).mpr lt)) (by omega) (by omega) (by omega)

theorem forced (rev : c.Cancellable) {j : Candidate X S} (ok : Valid p j)
    (x : X) (hx : p.allowed x) (s : S) (le : c.index s ≤ c.size x) :
    j x s ↔ s = position p x (c.index s) := by
  have reachable := c.reached ok x hx (c.index s) le
  constructor
  · exact fun hs => c.determined rev ok x hx s _ hs reachable (c.index_position _ _ le).symm le
  · intro eq
    exact eq.symm ▸ reachable

/-- The summary can depend on the position but cannot inspect the
accumulator that the invariant will test. Compare only shared legal cuts. -/
def Uses (key : X → Nat → K) (j : Candidate X S) : Prop :=
  ∀ x y s, p.allowed x → p.allowed y → c.index s ≤ c.size x → c.index s ≤ c.size y →
    key x (c.index s) = key y (c.index s) → j x s = j y s

def Determines (key : X → Nat → K) : Prop :=
  ∀ x y i, p.allowed x → p.allowed y → i ≤ c.size x → i ≤ c.size y →
    key x i = key y i → position p x i = position p y i

theorem uses_iff (rev : c.Cancellable) (key : X → Nat → K) {j : Candidate X S}
    (ok : Valid p j) : c.Uses key j ↔ c.Determines key := by
  constructor
  · intro uses x y i hx hy lx ly same
    have h := c.index_position x i lx
    have accept := c.reached ok x hx i lx
    rw [uses x y _ hx hy (by omega) (by omega) (by rwa [h])] at accept
    simpa only [h] using (c.forced rev ok y hy _ (by omega)).mp accept
  · intro summary x y s hx hy lx ly same
    apply Bool.eq_iff_iff.mpr
    rw [c.forced rev ok x hx s lx, c.forced rev ok y hy s ly,
      summary x y _ hx hy lx ly same]

/-- Construct an invariant from a symbolic solution of the recurrence.
The two obligations are separate so information lower bounds can be
proved without first settling the exit obligation. -/
theorem realize {j : Candidate X S} (exactAt : ∀ x s, p.allowed x →
    (j x s ↔ c.index s ≤ c.size x ∧ s = position p x (c.index s)))
    (finish : ∀ x, p.allowed x → p.post x (position p x (c.size x))) : Valid p j := by
  constructor
  · intro x hx
    rw [exactAt _ _ hx, c.first]
    exact ⟨Nat.zero_le _, rfl⟩
  · intro x s hx valid guard
    have lt := (c.test _ _).mp guard
    obtain ⟨_,e⟩ := (exactAt _ _ hx).mp valid
    rw [exactAt _ _ hx, c.step _ _ lt, position]
    exact ⟨lt, congrArg (p.next x) e⟩
  · intro x s hx valid done
    obtain ⟨le,e⟩ := (exactAt _ _ hx).mp valid
    have ge : ¬ c.index s < c.size x := by rw [← c.test, done]; decide
    rw [show c.index s = c.size x by omega] at e
    rw [e]
    exact finish _ hx

theorem adequate_iff (rev : c.Cancellable) (key : X → Nat → K) :
    (∃ j, Valid p j ∧ c.Uses key j) ↔ c.Determines key ∧
      ∀ x, p.allowed x → p.post x (position p x (c.size x)) := by
  classical
  constructor
  · rintro ⟨j,h,u⟩
    refine ⟨(c.uses_iff rev key h).mp u, fun x hx =>
      h.exit _ _ hx (c.reached h x hx _ (Nat.le_refl _)) ?_⟩
    simp [← Bool.not_eq_true, c.test, c.index_position x _ (Nat.le_refl _)]
  · rintro ⟨summary,finish⟩
    let j : Candidate X S := fun x s =>
      decide (c.index s ≤ c.size x ∧ s = position p x (c.index s))
    have ok : Valid p j := c.realize (by intros; simp [j]) finish
    exact ⟨j,ok,(c.uses_iff rev key ok).mpr summary⟩

end Cursor
end Theseus.Induction
