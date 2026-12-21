import Theseus.Framework.Reference
import Theseus.Library.Dynamic.Events

/-! Specification questions over a selected definition of a real executable.
The contract and the independent observation are inputs. In particular a
feasible post-state need not be an execution. Only the execution predicates
below mention the machine. They start at the actual program entry. -/

namespace Theseus.Framework.SpecCheck
open AllocationTrace

structure Contract (I O : Type) where
  intended : I → Prop
  resources : I → Prop
  pre : I → Prop
  feasible : I → O → Prop
  post : I → O → Prop
  observe : I → O → Prop

/-- The adapter supplies the input binding and the projection of outputs.
    Keeping the program here makes it impossible to substitute a proof
    about another executable for the machine path. -/
structure Source (I O : Type) where
  program : Program
  selected : Definition program
  index : Nat
  bound : I → Prop
  result : O → Int
  history : O → List Event → Prop

variable {I O : Type}

def Source.site (s : Source I O) : String :=
  match s.selected.fn.body with
  | .block xs => (xs[s.index]?.map statementSite).getD ""
  | _ => ""

def Contract.Legal (c : Contract I O) (x : I) :=
  c.intended x ∧ c.resources x ∧ c.pre x

def Contract.Allows (c : Contract I O) (x : I) (y : O) :=
  c.Legal x ∧ c.feasible x y ∧ c.post x y

def Source.Actual (s : Source I O) (x : I) (y : O) :=
  s.bound x ∧ ∃ w, s.history y w ∧ Projection s.program .all (initial s.program) w
    (.final (.normal (s.result y)))

theorem Source.Actual.outcome {s : Source I O} {x : I} {y : O} (h : s.Actual x y) :
    OutcomeOf s.program (.normal (s.result y)) := by
  obtain ⟨_,_,_,path⟩ := h
  exact ⟨_,path.reaches,.done⟩

theorem Source.actualOfOutcome (s : Source I O) {x : I} {y : O}
    (input : s.bound x) (ignored : ∀ w, s.history y w)
    (witness : OutcomeOf s.program (.normal (s.result y))) : s.Actual x y := by
  obtain ⟨t,path,final⟩ := witness
  cases final
  obtain ⟨w,steps⟩ := projection_iff.mp path
  exact ⟨input,w,ignored w,steps⟩

/-- A sibling witness includes a real choice edge at the selected C++
    site. The unreachability side is about the explicit input predicate.
    Applications bind this predicate to their imported guard. -/
def Source.Took (s : Source I O) (b : Bool) : Prop :=
  ∃ (i : Info) (yes no k : Code) (v : Value) (vs : Stack) (m : Memory),
    i.atLoc = s.site ∧ truth v = .ok b ∧
    Reaches s.program .all (initial s.program) (.live (.choose i yes no :: k) (v :: vs) m) ∧
    Step s.program .all (.live (.choose i yes no :: k) (v :: vs) m)
      (.live ((if b then yes else no) ++ k) vs m)

inductive Test (I O : Type) where
  | inconsistent
  | excluded (input admitted : I)
  | unreachable (dead : Bool) (branch : I → Prop) (sibling : I) (reply : O)
  | permission (input : I) (reply : O)
  | witness (input : I) (reply : O)
  | counterexample (input : I) (reply : O)
  | survival (input : I) (reply : O)
  | equivalent (observation : I → O → Prop)

inductive Status where
  | inconsistencyProved
  | excludedInput
  | unreachableWithSibling
  | permissionOnly
  | executionWitness
  | contractCounterexample
  | survivedInput
  | equivalentObservations
  deriving Repr, DecidableEq

inductive Notice where
  | unknownEquivalence
  | unsupported
  | incompleteSearch
  | timeout
  | heuristicWarning
  deriving Repr, DecidableEq

def Test.status : Test I O → Status
  | .inconsistent => .inconsistencyProved
  | .excluded .. => .excludedInput
  | .unreachable .. => .unreachableWithSibling
  | .permission .. => .permissionOnly
  | .witness .. => .executionWitness
  | .counterexample .. => .contractCounterexample
  | .survival .. => .survivedInput
  | .equivalent .. => .equivalentObservations

/-- A claim classified as a counterexample refutes an actual contract.
    Permission, survival on one input and equality of named observations
    have distinct conclusions. A notice has no proof type here. -/
def Checks (s : Source I O) (c : Contract I O) : Test I O → Prop
  | .inconsistent => ∀ i, ¬c.pre i
  | .excluded i j => c.intended i ∧ c.resources i ∧ ¬c.pre i ∧ c.Legal j
  | .unreachable dead branch i y =>
    (∀ j, c.pre j → ¬branch j) ∧ c.Legal i ∧ ¬branch i ∧ s.Took (!dead) ∧ s.Actual i y
  | .permission i y => c.Allows i y ∧ ¬c.observe i y
  | .witness i y => c.Allows i y ∧ c.observe i y ∧ s.Actual i y
  | .counterexample i y => c.Legal i ∧ c.feasible i y ∧ s.Actual i y ∧ ¬c.post i y
  | .survival i y => c.Allows i y ∧ s.Actual i y
  | .equivalent alternative => ∀ i, c.Legal i → ∀ y, c.observe i y ↔ alternative i y

def Correct (s : Source I O) (c : Contract I O) :=
  ∀ i y, c.Legal i → s.Actual i y → c.post i y

theorem refuted {s : Source I O} {c : Contract I O} {i : I} {y : O}
    (h : Checks s c (.counterexample i y)) : ¬Correct s c :=
  fun all => h.2.2.2 (all i y h.1 h.2.2.1)

end Theseus.Framework.SpecCheck
