import Theseus.Interface.Exact

/-! Decision procedures can submit a depth for a closed universal proof or a
single path for a refutation. Depth and search order never enter the claim. -/
namespace Theseus.Interface
open Behavior Logic CoreLife

/-- The entry state is part of the specification. It may be a call, main,
or an internal cut with an existing stack and memory. -/
structure Test where
  start : State
  expected : Int

def Test.Holds (q : Test) (p : Program) :=
  MustReach p q.start (.final (.normal q.expected)) Quiet

def Claim (p : Program) (qs : List Test) := ∀ q ∈ qs, q.Holds p

/-- Use the arity bound *before* generating permutations. Exceeding it
prevents a universal proof even when the selected evaluation happens to pass. -/
def closes (p : Program) (arity : Nat) (want : Int) : Nat → State → Bool
  | _, .final (.normal n) => n == want
  | _, .final _ => false
  | 0, .live .. => false
  | n+1, s@(.live ..) =>
    let branches := successors p arity s
    branches.2 && branches.1.all fun t =>
      (RollbackTrace.observe s t).isEmpty && closes p arity want n t

theorem closes_sound {p : Program} {s : State} {arity fuel : Nat} {z : Int}
    (h : closes p arity z fuel s = true) : To p s (.final (.normal z)) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | final o => cases o <;> simp [closes] at h; subst_vars; exact .refl
    | live => contradiction
  | succ n ih =>
    cases s with
    | final o => cases o <;> simp [closes] at h; subst_vars; exact .refl
    | live k vs m =>
      simp only [closes, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
      exact Segment.next (w := []) (v := [])
        (fun t ht => (h.2 t (successors_complete _ _ _ _ h.1 ht)).1)
        (fun t ht => ih ((h.2 t (successors_complete _ _ _ _ h.1 ht)).2))

def verify (p : Program) (qs : List Test) (arity fuel : Nat) : Bool :=
  qs.all fun q => closes p arity q.expected fuel q.start

theorem verified {p : Program} {qs : List Test} {arity fuel : Nat}
    (h : verify p qs arity fuel = true) : Claim p qs :=
  fun q hq => (closes_sound (List.all_eq_true.mp h q hq)).sound

/-- For a final target a segment excludes every other reachable outcome.
There is no obligation after a nonterminal cut, hence the final restriction. -/
theorem onlyFinal {p : Program} {s : State} {a b : Outcome}
    (path : Reaches p .all s (.final a)) (h : To p s (.final b)) : a = b := by
  generalize ht : State.final a = t at path
  unfold To at h
  generalize ([] : List RollbackTrace.Event) = w at h
  induction path generalizing w with
  | refl => subst_vars; cases h; rfl
  | cons step _ ih =>
    cases h with
    | refl => cases step
    | next _ tail => exact ih ht _ (tail _ step)

def wrong (want : Int) : Outcome → Bool
  | .normal n => n != want
  | .fault (.unsupported _) => false
  | .fault _ | .terminated _ => true

/-- An index at each step into the list of permitted successors. Refuting
one run does not need completeness of the successor list. -/
def follow (p : Program) (arity : Nat) : State → List Nat → Option Outcome
  | .final o, [] => some o
  | .live .., [] => none
  | s, i :: is => (successors p arity s).1[i]?.bind fun t => follow p arity t is

theorem follow_sound {p : Program} {s : State} {arity : Nat} {path : List Nat}
    {o : Outcome} (h : follow p arity s path = some o) : Reaches p .all s (.final o) := by
  induction path generalizing s with
  | nil => cases s <;> simp [follow] at h; subst_vars; exact .refl
  | cons i is ih =>
    rw [follow, Option.bind_eq_some_iff] at h
    obtain ⟨t,mem,ok⟩ := h
    exact .cons (successors_sound _ _ _ _ (List.mem_of_getElem? mem)) (ih ok)

private local instance : DecidableEq Outcome := by
  intro x y
  cases x <;> cases y <;> try (apply isFalse; intro h; contradiction)
  all_goals
    rename_i a b
    exact decidable_of_iff (a = b) ⟨by rintro rfl; rfl, by intro h; cases h; rfl⟩

def disproves (p : Program) (qs : List Test) (arity idx : Nat)
    (path : List Nat) (o : Outcome) : Bool :=
  match qs[idx]? with
  | none => false
  | some q => wrong q.expected o && decide (follow p arity q.start path = some o)

theorem counterexample {p : Program} {qs : List Test} {arity idx : Nat}
    {path : List Nat} {o : Outcome} (h : disproves p qs arity idx path o = true) :
    (∃ q, qs[idx]? = some q ∧ Reaches p .all q.start (.final o) ∧ wrong q.expected o = true)
      ∧ ¬ Claim p qs := by
  unfold disproves at h
  cases e : qs[idx]? with
  | none => simp [e] at h
  | some q =>
    rw [e, Bool.and_eq_true] at h
    have run := follow_sound (of_decide_eq_true h.2)
    refine ⟨⟨q,rfl,run,h.1⟩,fun good => ?_⟩
    have eq := onlyFinal run (complete (good q (List.mem_of_getElem? e)))
    have bad := h.1
    simp [eq,wrong] at bad

end Theseus.Interface
