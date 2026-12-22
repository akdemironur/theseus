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

/-- The leading branch of a function with one signed reference. Use the
    machine's literal conversion. Reject other formals and preceding code. -/
def Source.threshold (s : Source Int O) : Option Int :=
  match s.index, s.selected.fn.params, s.selected.fn.body with
  | 0, [⟨id,.int,true⟩], .block (.branch
      (.binary ⟨.bool,.prvalue,_⟩ "<"
        (.cast ⟨.int,.prvalue,_⟩ "LValueToRValue" (.var ⟨.int,.lvalue,_⟩ arg))
        (.lit i@⟨.int,.prvalue,_⟩ n)) _ _ :: _) =>
    if id == arg then
      match literal i n with
      | .num k => some k
      | _ => none
    else none
  | _, _, _ => none

/-- Bind the actual input, selected function and entire body at entry to
    the pending choice, including both arms and the caller continuation. -/
def Source.pending (s : Source Int O) (b : Bool) (x : Int) (entry edge : State) : Prop :=
  match s.index, s.selected.fn.params, s.selected.fn.body, entry, edge with
  | 0, [param], .block (.branch test yes no :: rest),
      .live (.exec body :: .endCall name result :: k) vs m,
      .live (.choose info left right :: tail) (v :: stack) out =>
      name = s.selected.key ∧ result = s.selected.fn.result ∧ body = s.selected.fn.body ∧
      (m.lookup param.id >>= m.load) = .ok (.num x) ∧ info = test.info ∧
      left = [.exec yes] ∧ right = [.exec no] ∧
      tail = rest.map Instr.exec ++ .leave :: .endCall name result :: k ∧
      stack = vs ∧ out = m.enter ∧ truth v = .ok b
  | _, _, _, _, _ => False

def Source.Reached (s : Source Int O) (b : Bool) (x : Int) : Prop :=
  ∃ entry edge, Reaches s.program .all (initial s.program) entry ∧
    Reaches s.program .all entry edge ∧ s.pending b x entry edge

/-- Each admitted guard has a checked interpretation on every abstract
    input and a concrete sibling. This rule covers both directions of
    the leading signed comparison. -/
inductive Guard : {I : Type} → Source I O → Bool → (I → Prop) → I → Prop where
  | lt {s : Source Int O} {dead : Bool} {branch : Int → Prop} {input : Int} (n : Int)
      (selected : s.threshold = some n)
      (agrees : ∀ x, branch x ↔ decide (x < n) = dead)
      (sibling : s.Reached (!dead) input) :
      Guard s dead branch input

theorem Guard.operation {s : Source Int O} {b pred i}
    (h : Guard s b pred i) (x : Int) (m : Memory) :
    ∃ n, s.threshold = some n ∧
      (pred x ↔ binaryOp m .bool "<" (.num x) (.num n) = .ok (m,boolean b)) := by
  cases h with
  | lt n sel agrees _ =>
    refine ⟨n,sel,?_⟩
    rw [agrees]
    change _ ↔ Except.ok (ε := Fault) (m,boolean (decide (x < n))) = .ok (m,boolean b)
    cases b <;> cases decide (x < n) <;> simp [boolean]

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
    (∀ j, c.pre j → ¬branch j) ∧ c.Legal i ∧ ¬branch i ∧ s.Took (!dead) ∧ s.Actual i y ∧
    Guard s dead branch i ∧ ¬s.Took dead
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
