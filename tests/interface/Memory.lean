import Theseus.Interface.Portfolio

/-!
A concrete, deliberately small experiment at a C++ machine cut.
We vary four independent inputs of a single load. These are machine states,
not a claim that each is reachable from a particular translated function.
-/
namespace Theseus.Interface.Load
open Theseus Theseus.Behavior Theseus.Logic

private theorem stay {p : Program} {s : State} {ρ : Nat → State} (run : Run p s ρ)
    {i : Nat} {o : Outcome} (hit : ρ i = .final o) (j : Nat) (le : i ≤ j) :
    ρ j = .final o := by
  induction le with
  | refl => exact hit
  | @step k _ ih =>
    have h := run.2 k
    rw [ih] at h
    rcases h with edge | ⟨_, same⟩
    · cases edge
    · exact same

theorem uniqueFinal {p : Program} {s : State} {a b : Outcome}
    (ha : MustReach p s (.final a) Quiet) (hb : MustReach p s (.final b) Quiet) :
    a = b := by
  obtain ⟨ρ,run⟩ := ha.1
  obtain ⟨i,hi,_⟩ := ha.2 ρ run
  obtain ⟨j,hj,_⟩ := hb.2 ρ run
  exact State.final.inj ((stay run hi (max i j) (Nat.le_max_left _ _)).symm.trans
    (stay run hj (max i j) (Nat.le_max_right _ _)))

structure Sample where
  live : Bool
  initialized : Bool
  bit : Bool
  generation : Nat

def mem (x : Sample) : Memory :=
  let cell : Block := {
    storage := .auto
    phase := if x.live then .live else .ended
    ty := some .int
    size := 1
    cells := {}
    fill := if x.initialized then .num (if x.bit then 1 else 0) else .uninit
    generation := x.generation }
  { blocks := #[none, some cell] }

def src (x : Sample) : State :=
  .live [.cast ⟨.int,.prvalue,"cut"⟩ "LValueToRValue"] [.loc ⟨1,0⟩] (mem x)

def answer (x : Sample) : Outcome :=
  if !x.live then .fault (.ub "cut: object outside its lifetime")
  else if !x.initialized then .fault (.ub "cut: read of indeterminate value")
  else .normal (if x.bit then 1 else 0)

/-- Symbolic proof for every generation and every program. -/
theorem loadRule (p : Program) (x : Sample) : To p (src x) (.final (answer x)) := by
  rcases x with ⟨alive,init,b,g⟩
  cases alive
  · exact Segment.one rfl rfl
  cases init
  · exact Segment.one rfl rfl
  cases b
  · exact To.step (u := .live [] [.num 0] (mem ⟨true,true,false,g⟩))
      rfl rfl (Segment.one rfl rfl)
  · exact To.step (u := .live [] [.num 1] (mem ⟨true,true,true,g⟩))
      rfl rfl (Segment.one rfl rfl)

/-- Exact elimination of a machine obligation, including the two errors. -/
theorem normalize (p : Program) (x : Sample) (o : Outcome) :
    MustReach p (src x) (.final o) Quiet ↔ o = answer x := by
  constructor
  · exact fun h => uniqueFinal h (loadRule p x).sound
  · rintro rfl
    exact (loadRule p x).sound

structure Mask where
  lifetime : Bool
  init : Bool
  value : Bool
  gen : Bool

def see (m : Mask) (x : Sample) : Sample :=
  ⟨m.lifetime && x.live, m.init && x.initialized, m.value && x.bit,
    if m.gen then x.generation else 0⟩

def predicts (p : Program) (x : Sample) (o : Outcome) :=
  MustReach p (src x) (.final o) Quiet

theorem lower {p : Program} {m : Mask} (ok : Feasible (see m) (predicts p)) :
    m.lifetime = true ∧ m.init = true ∧ m.value = true := by
  obtain ⟨d,h⟩ := ok
  have agree (x y : Sample) (heq : see m x = see m y) : answer x = answer y := by
    rw [← (normalize p x _).mp (h x), ← (normalize p y _).mp (h y), heq]
  refine ⟨?_,?_,?_⟩
  · cases v : m.lifetime with
    | true => rfl
    | false =>
      have bad := agree ⟨false,true,false,0⟩ ⟨true,true,false,0⟩ (by simp [see,v])
      contradiction
  · cases v : m.init with
    | true => rfl
    | false =>
      have bad := agree ⟨true,false,false,0⟩ ⟨true,true,false,0⟩ (by simp [see,v])
      contradiction
  · cases v : m.value with
    | true => rfl
    | false =>
      have bad := agree ⟨true,true,false,0⟩ ⟨true,true,true,0⟩ (by simp [see,v])
      exact False.elim ((by decide : (0 : Int) ≠ 1) (Outcome.normal.inj bad))

/-- Exactly two of the 16 masks suffice. The minimum unit-cost mask drops
generation. This is entirely relative to the chosen four features and goal. -/
theorem exactMasks (p : Program) (m : Mask) :
    Feasible (see m) (predicts p) ↔ m.lifetime = true ∧ m.init = true ∧ m.value = true := by
  refine ⟨lower, ?_⟩
  rintro ⟨l,i,b⟩
  refine ⟨answer, fun x => (normalize p x _).mpr ?_⟩
  simp [answer,see,l,i,b]

/-- Same transition family with a parametric rule instead of a requirement
to predict a concrete outcome. The proof can be chosen with no observation. -/
theorem oneRule (p : Program) :
    Feasible (fun _ : Sample => ()) (fun x (_ : Unit) => predicts p x (answer x)) :=
  ⟨fun _ => (), fun x => (loadRule p x).sound⟩

#print axioms normalize
#print axioms exactMasks
#print axioms oneRule
end Theseus.Interface.Load

/-! Two ways to choose outputs for the *same* machine query. A fixed
answer is always available. The symbolic rule is an optional capability.
Introducing the rule transfers computation into a checked lemma. -/
namespace Theseus.Interface.Load
open Theseus

inductive Feature where
  | lifetime | init | value | gen

def visible (m : Mask) : Feature → Prop
  | .lifetime => m.lifetime = true
  | .init => m.init = true
  | .value => m.value = true
  | .gen => m.gen = true

def observation (f : Feature) (x : Sample) : Nat :=
  match f with
  | .lifetime => x.live.toNat
  | .init => x.initialized.toNat
  | .value => x.bit.toNat
  | .gen => x.generation

/-- none invokes the preproved symbolic expression. some o emits a constant. -/
def available (symbolic : Bool) : Option Outcome → Prop
  | none => symbolic = true
  | some _ => True

def works (p : Program) (x : Sample) (a : Option Outcome) :=
  predicts p x (a.getD (answer x))

private theorem hides (m : Mask) (x : Sample) :
    project observation (visible m) (see m x) = project observation (visible m) x := by
  funext ⟨f,h⟩
  cases f <;> simp only [visible] at h <;> simp [project, observation, see, h]

theorem frontier (p : Program) (m : Mask) (sym : Bool) :
    Enough observation (works p) (visible m) (available sym) ↔
    sym = true ∨ (m.lifetime = true ∧ m.init = true ∧ m.value = true) := by
  constructor
  · intro h
    by_cases yes : sym = true
    · exact .inl yes
    obtain ⟨d,proof⟩ := h
    right
    apply lower (p := p)
    refine ⟨fun y => (d (project observation (visible m) y)).getD (.normal 0), ?_⟩
    intro x
    simp only [hides]
    obtain ⟨allowed,pred⟩ := proof x
    cases eq : d (project observation (visible m) x) with
    | none =>
      rw [eq] at allowed
      exact (yes allowed).elim
    | some o =>
      rw [eq] at pred
      exact pred
  · rintro (yes | ⟨l,i,b⟩)
    · exact ⟨fun _ => none, fun x => ⟨yes,(loadRule p x).sound⟩⟩
    · let read (o : {f // visible m f} → Nat) : Sample :=
        ⟨o ⟨.lifetime,l⟩ == 1, o ⟨.init,i⟩ == 1, o ⟨.value,b⟩ == 1, 0⟩
      refine ⟨fun o => some (answer (read o)), fun x => ⟨trivial, ?_⟩⟩
      apply (normalize p x _).mpr
      rcases x with ⟨a,c,v,g⟩
      cases a <;> cases c <;> cases v <;> rfl

/-- Three pairs of inputs give lower bounds for all 32 configurations.
This corollary also checks the generic duality on an actual Step goal. -/
theorem exclusions (p : Program) (m : Mask) (sym : Bool) :
    (∀ e : Exclusion (works p), e.hit observation (visible m) (available sym)) ↔
    sym = true ∨ (m.lifetime = true ∧ m.init = true ∧ m.value = true) :=
  (duality observation (works p) (visible m) (available sym)).symm.trans (frontier p m sym)

#print axioms frontier
#print axioms exclusions
end Theseus.Interface.Load
