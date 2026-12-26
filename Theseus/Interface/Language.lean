import Theseus.Interface.Induction

/-! The comparison language and two kinds of negative certificates. -/
namespace Theseus.Induction

variable {X S A : Type}

structure Measure (X S : Type) where
  label : String
  read : X → S → Nat

/-- Mutate the input of an existing postcondition at each candidate cut. -/
def segments (name : String) (data : X → List A) (score : X → List A → Nat)
    (cuts : List (Measure X S)) : List (Measure X S) :=
  ⟨name, fun x _ => score x (data x)⟩ :: cuts.flatMap fun c =>
    [⟨s!"{name}(take {c.label})", fun x s => score x ((data x).take (c.read x s))⟩,
     ⟨s!"{name}(drop {c.label})", fun x s => score x ((data x).drop (c.read x s))⟩]

namespace Learn

structure Atom where
  left : Nat
  right : Nat
  eq : Bool
  deriving DecidableEq, Repr, Lean.ToJson

def language (n : Nat) : List Atom := (List.range n).flatMap fun i =>
  (List.range n).flatMap fun j =>
    if i < j then [⟨i,j,true⟩, ⟨i,j,false⟩, ⟨j,i,false⟩] else []

def Atom.test (a : Atom) (l r : Nat) : Bool :=
  if a.eq then decide (l = r) else decide (l ≤ r)

def Atom.eval (a : Atom) (ms : List (Measure X S)) (x : X) (s : S) : Bool :=
  match ms[a.left]?, ms[a.right]? with
  | some l, some r => a.test (l.read x s) (r.read x s)
  | _, _ => false

def strengthen (base : Candidate X S) (ms : List (Measure X S))
    (parts : List Atom) : Candidate X S := fun x s =>
  base x s && parts.all fun a => a.eval ms x s

theorem keeps (base : Candidate X S) (ms : List (Measure X S))
    (parts : List Atom) (x : X) (s : S) (h : strengthen base ms parts x s) :
    base x s := (Bool.and_eq_true _ _ |>.mp h).1

/-- An independent lower bound. A few counterexamples can rule out every
shorter conjunction even for the full, infinite induction problem. -/
def shorter (atoms : List Atom) : Nat → List (List Atom)
  | 0 => []
  | n+1 => [] :: atoms.flatMap fun a => (shorter atoms n).map (a :: ·)

theorem short_iff (atoms : List Atom) (n : Nat) (xs : List Atom) :
    xs ∈ shorter atoms n ↔ xs.length < n ∧ ∀ x ∈ xs, x ∈ atoms := by
  induction n generalizing xs with
  | zero => simp [shorter]
  | succ n ih =>
    cases xs with
    | nil => simp [shorter]
    | cons a rest => simp [shorter, ih, and_left_comm, and_comm, and_assoc]

def RulesOut (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (n : Nat) : Prop :=
  ∀ parts : List Atom, parts.length < n → (∀ a ∈ parts, a ∈ language ms.length) →
    ¬ Valid p (strengthen base ms parts)

theorem lower (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (n : Nat) (examples : List (X × S))
    (kills : (shorter (language ms.length) n).all (fun parts =>
      examples.any fun r => (failure p (strengthen base ms parts) r.1 r.2).isSome)) :
    RulesOut p base ms n := by
  intro parts small wellFormed
  have h := List.all_eq_true.mp kills parts ((short_iff _ _ _).mpr ⟨small,wellFormed⟩)
  obtain ⟨⟨x,s⟩, _, hit⟩ := List.any_eq_true.mp h
  obtain ⟨phase,bad⟩ := Option.isSome_iff_exists.mp hit
  exact refute _ _ x s phase bad

/-- Retain only tests that hold at a head forced by entry or preservation.
A required head outside the base makes any strengthening impossible. -/
def requireAt (base : Candidate X S) (ms : List (Measure X S)) (pool : List Atom)
    (x : X) (s : S) : Option (List Atom) :=
  if base x s then some (pool.filter (fun a => a.eval ms x s)) else none

def pruneRow (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (pool : List Atom) (x : X) (s : S) : Option (List Atom) :=
  let test := strengthen base ms pool
  if !p.allowed x then some pool
  else if !test x (p.start x) then requireAt base ms pool x (p.start x)
  else if !test x s then some pool
  else if p.guard x s then requireAt base ms pool x (p.next x s)
  else if p.post x s then some pool else none

/-- A lesson is just an input and a head. The checker computes the phase,
the tests eliminated by this row and the final contradiction itself. -/
def obstruction (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (pool : List Atom) : List (X × S) → Bool
  | [] => false
  | (x,s) :: rest =>
    match pruneRow p base ms pool x s with
    | none => true
    | some reduced => obstruction p base ms reduced rest

theorem weaken {base : Candidate X S} {ms : List (Measure X S)} {parts pool : List Atom}
    (sub : parts ⊆ pool) {x : X} {s : S} (h : strengthen base ms pool x s) :
    strengthen base ms parts x s := by
  simp only [strengthen, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1,fun _ ha => h.2 _ (sub ha)⟩

/-- Every valid conjunction must remain a subset of the surviving tests.
There is no bound on its length, and it may contain repeated literals. -/
theorem survive {p : Problem X S} {base : Candidate X S} {ms : List (Measure X S)}
    {parts pool : List Atom} (ok : Valid p (strengthen base ms parts))
    (sub : parts ⊆ pool) (x : X) (s : S) :
    ∃ rest, pruneRow p base ms pool x s = some rest ∧ parts ⊆ rest := by
  have keep (t : S) (h : strengthen base ms parts x t) :
      ∃ rest, requireAt base ms pool x t = some rest ∧ parts ⊆ rest := by
    simp only [strengthen, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨pool.filter (fun a => a.eval ms x t),by simp only [requireAt, h.1, ↓reduceIte], ?_⟩
    exact fun _ ha => List.mem_filter.mpr ⟨sub ha, h.2 _ ha⟩
  have same : ∃ rest, some pool = some rest ∧ parts ⊆ rest := ⟨pool,rfl,sub⟩
  unfold pruneRow
  dsimp only
  cases allowed : p.allowed x with
  | false => exact same
  | true =>
    cases entry : strengthen base ms pool x (p.start x) with
    | false => exact keep _ (ok.entry _ allowed)
    | true =>
      cases holds : strengthen base ms pool x s with
      | false => exact same
      | true =>
        have h := weaken sub holds
        cases guard : p.guard x s with
        | true => exact keep _ (ok.step _ _ allowed h guard)
        | false => rw [ok.exit _ _ allowed h guard]; exact same

def NoConjunction (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S)) :=
  ∀ parts : List Atom, parts ⊆ language ms.length → ¬ Valid p (strengthen base ms parts)

theorem excluded (p : Problem X S) (base : Candidate X S) (ms : List (Measure X S))
    (rows : List (X × S)) (bad : obstruction p base ms (language ms.length) rows) :
    NoConjunction p base ms := by
  intro parts sub ok
  generalize language ms.length = pool at sub bad
  induction rows generalizing pool with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨x,s⟩ := a
    obtain ⟨xs,h,kept⟩ := survive ok sub x s
    have tail : obstruction p base ms xs rest := by simpa [obstruction,h] using bad
    exact ih xs kept tail

end Learn

/-- Extend a vocabulary with unordered sums, for conservation laws such
as work done plus work remaining equals total work. -/
def withSums (ms : List (Measure X S)) : List (Measure X S) :=
  ms ++ ms.zipIdx.flatMap fun (a,i) =>
    (ms.drop (i+1)).map fun b => ⟨a.label ++ " + " ++ b.label, fun x s => a.read x s + b.read x s⟩

end Theseus.Induction
