import Theseus.RunTrace
import Theseus.Explore

/-! Universal certificates for observable rollback histories. The relation
is over the original unrestricted Step, with no reference to successors or
the executable traversal. Fuel bounds the height of the entire derivation,
including transitions inside destructor bodies. -/

namespace Theseus.RollbackTrace

abbrev Test := List Event → Outcome → Bool

inductive Bounded (p : Program) (test : Test) : Nat → State → List Event → Prop where
  | stop : test seen o = true → Bounded p test n (.final o) seen
  | more : (∀ t, Step p .all (.live k vs m) t →
      Bounded p test n t (seen ++ observe (.live k vs m) t)) →
      Bounded p test (n+1) (.live k vs m) seen

/-- Failure to certify is deliberately inconclusive. In particular, an
arity limit cannot certify a universal claim by omitting children. -/
def certify (p : Program) (arity : Nat) (test : Test) : Nat → State → List Event → Bool
  | _, .final o, seen => test seen o
  | 0, .live .., _ => false
  | n+1, s@(.live ..), seen =>
    let children := successors p arity s
    children.2 && children.1.all (fun t => certify p arity test n t (seen ++ observe s t))

variable {p : Program} {test : Test} {s t : State} {seen w : List Event} {n arity : Nat}

theorem certify_sound (ok : certify p arity test n s seen = true) :
    Bounded p test n s seen := by
  induction n generalizing s seen with
  | zero =>
    cases s with
    | final => exact .stop ok
    | live => contradiction
  | succ n ih =>
    cases s with
    | final => exact .stop ok
    | live =>
      simp only [certify, Bool.and_eq_true, List.all_eq_true] at ok
      exact .more fun t h => ih (ok.2 t (successors_complete _ _ _ _ ok.1 h))

/-- Completeness for a height bound when arity covers each reachable
expansion. The premise is about branching, never about accepted words. -/
theorem certify_complete (h : Bounded p test n s seen)
    (enough : ∀ u, Reaches p .all s u → (successors p arity u).2 = true) :
    certify p arity test n s seen = true := by
  induction h with
  | stop ok => simpa only [certify] using ok
  | more _ ih =>
    simp only [certify, Bool.and_eq_true, List.all_eq_true]
    refine ⟨enough _ .refl, fun t ht => ?_⟩
    have st := successors_sound _ _ _ _ ht
    exact ih _ st fun u hu => enough u (.cons st hu)

theorem Bounded.after (h : Bounded p test n s seen) (path : Walk p .all s w t) :
    ∃ k, Bounded p test k t (seen ++ w) := by
  induction path generalizing n seen with
  | refl => exact ⟨n, by simpa⟩
  | cons st _ ih =>
    cases h with
    | stop => cases st
    | more next =>
      rw [← List.append_assoc]
      exact ih (next _ st)

/-- A reached prefix always has an accepting continuation. The witness
is obtained by ordinary machine progress, even when more than one
successor is permitted. -/
theorem Bounded.extend (h : Bounded p test n s seen) :
    ∃ rest o, Walk p .all s rest (.final o) ∧ test (seen ++ rest) o = true := by
  induction h with
  | stop ok => exact ⟨[], _, .refl, by simpa⟩
  | @more k vs m _ _ _ ih =>
    rcases progress p (.live k vs m) with ⟨_, final⟩ | ⟨_, _, hs⟩
    · cases final
    have step : Step p .all _ _ := step_sound hs
    obtain ⟨rest, o, walk, pass⟩ := ih _ step
    exact ⟨_, o, .cons step walk, by simpa only [List.append_assoc] using pass⟩

variable [DecidableEq Outcome]

def exactWord (word : List Event) (o : Outcome) : Test :=
  fun w a => decide (w = word ∧ a = o)

theorem Bounded.prefix {word : List Event} {o : Outcome}
    (bound : Bounded p (exactWord word o) n s []) (path : Walk p .all s w t) :
    ∃ rest, word = w ++ rest ∧ Walk p .all t rest (.final o) := by
  obtain ⟨_, after⟩ := bound.after path
  obtain ⟨rest, a, walk, pass⟩ := after.extend
  simp [exactWord] at pass
  exact ⟨rest, pass.1.symm, pass.2 ▸ walk⟩

theorem Bounded.exact {word : List Event} {o a : Outcome}
    (bound : Bounded p (exactWord word o) n s []) :
    Walk p .all s w (.final a) ↔ w = word ∧ a = o := by
  constructor
  · intro path
    obtain ⟨_, h⟩ := bound.after path
    cases h with
    | stop pass => simpa [exactWord] using pass
  · rintro ⟨rfl, rfl⟩
    obtain ⟨rest, eq, walk⟩ := bound.prefix Walk.refl
    simpa [eq] using walk

end Theseus.RollbackTrace
