import Theseus.Framework.Recurrence

/-! Opt-in, finite search on the typed recurrence pair. Candidate
elimination produces counterexamples in the supplied mathematical model.
Survival gives no authority to run an operation. The separate induction
checker replays the entire surviving conjunction on arbitrary inputs. -/
namespace Theseus.Framework.Invariant
open Recurrence

inductive Form
  | interval
  | reverse
  deriving DecidableEq, Repr

structure Task where
  form : Form
  pair : Pair

/-- Recognize the arithmetic and guard only. The source equality and
the effect of every retained pointer statement are checked separately. -/
def task (c : Candidate) : Except (List String) Task := do
  let form ← match ← c.rank with
    | .interval _ => pure Form.interval
    | .suffix .. => pure Form.reverse
  return ⟨form,c.pair⟩

structure View (α : Type) where
  point : Point
  tick : Nat
  limit : Nat
  original : List α
  todo : List α
  done : List α
  deriving Repr

def scalar (n k : Nat) (v : Point) : View α := ⟨v,k,n,[],[],[]⟩

/-- One processed prefix, held in reverse order. The count is a
projection of it rather than a second independently guessed ghost. -/
def chains (all todo done : List α) (v : Point) : View α :=
  ⟨v,done.length,all.length,all,todo,done⟩

def Task.enabled (d : Task) (a : View α) : Bool := match d.form with
  | .interval => decide (a.point.x < (a.limit : Int))
  | .reverse => !a.todo.isEmpty

def Task.next (d : Task) (a : View α) : View α :=
  let v := d.pair.step a.point
  match d.form with
  | .interval => scalar a.limit (a.tick+1) v
  | .reverse =>
    match a.todo with
    | [] => a
    | x::xs => chains a.original xs (x::a.done) v

inductive Var
  | x | y
  deriving Repr, DecidableEq

def Var.read (p : Point) : Var → Int
  | .x => p.x
  | .y => p.y

inductive Atom
  | nonneg (v : Var)
  | positive (v : Var)
  | upper (v : Var)
  | tight
  | split
  | append
  | forward
  | reverse
  | overshoot
  | linear (v : Var) (c : Int)
  | curve (c : Int)
  deriving Repr, DecidableEq

/-- The source coefficients fix the leading terms. Search the linear
coefficient of a conservation law in x and y, independent of tick. -/
def Atom.test [DecidableEq α] (d : Task) (a : View α) : Atom → Bool
  | .nonneg v => decide (0 ≤ v.read a.point)
  | .positive v => decide (0 < v.read a.point)
  | .upper v => decide (v.read a.point ≤ (a.limit : Int))
  | .tight => d.enabled a || decide (a.point.x = (a.limit : Int))
  | .split => decide (a.todo.length + a.done.length = a.original.length)
  | .append => decide (a.todo ++ a.done = a.original)
  | .forward => d.enabled a || decide (a.done = a.original)
  | .reverse => decide (a.todo.reverse ++ a.done = a.original.reverse)
  | .overshoot => decide (a.point.x ≤ (a.limit : Int) + d.pair.d - 1)
  | .linear v c => decide (v.read a.point = c * a.tick)
  | .curve c => decide (2*d.pair.d*a.point.y =
      d.pair.input.a*a.point.x*a.point.x + c*a.point.x)

def Atom.finalOnly : Atom → Bool
  | .tight | .forward => true
  | _ => false

inductive Rank
  | fixed | value (v : Var) | elapsed | distance | remaining
  deriving Repr, DecidableEq

def Rank.eval (a : View α) : Rank → Nat
  | .fixed => a.limit
  | .value v => (v.read a.point).toNat
  | .elapsed => a.tick
  | .distance => intervalRank a.limit a.point
  | .remaining => a.todo.length

/-- Source literals in syntactic order, following the short coefficient
list fixed in the public matrix. Duplicate elimination keeps the first. -/
def coefficients (w : Pair) : List Int :=
  let literals := match w.timing with
    | .old => [w.input.a,w.input.b,w.d]
    | .updated => [w.d,w.input.a,w.input.b]
  ([0,1,-1,2,-2,3,-3,4,-4] ++ literals).eraseDups

/-- Each group is in increasing term size, then fixed constructor
order. Variables are in declaration order, then coefficients in the
frozen order. The deepest term here is the degree-two equality. -/
def pool (d : Task) : List Atom :=
  let coefficients := coefficients d.pair
  let vars := [Var.x,.y]
  let bounds := vars.map Atom.nonneg ++ vars.map Atom.positive ++ vars.map Atom.upper
  let model : List Atom := match d.form with
    | .interval => [.tight,.overshoot]
    | .reverse => [.split,.append,.forward,.reverse]
  bounds ++ model ++ vars.flatMap (fun v => coefficients.map (Atom.linear v)) ++
    coefficients.map Atom.curve

def ranks (d : Task) : List Rank :=
  [.fixed,.value .x,.value .y,.elapsed,match d.form with
    | .interval => .distance
    | .reverse => .remaining]

inductive Event
  | enter (start : View Nat)
  | move (before after : View Nat)
  | leave (last : View Nat)
  deriving Repr

def Event.point : Event → View Nat
  | .enter a | .move _ a | .leave a => a

def Event.bad (d : Task) (atom : Atom) (e : Event) : Bool :=
  let check := match e with
    | .leave _ => atom.finalOnly
    | _ => !atom.finalOnly
  check && !atom.test d e.point

def Event.stuck (r : Rank) : Event → Bool
  | .move a b => decide (r.eval a ≤ r.eval b)
  | _ => false

/-- A three-element input can distinguish the two prefix orders, two
successive accumulator increments and the final odd interval bound.
The node labels are abstract identities, not machine pointers. -/
def seed (d : Task) : View Nat := match d.form with
  | .interval => scalar 3 0 ⟨0,0⟩
  | .reverse => chains [10,20,30] [10,20,30] [] ⟨0,0⟩

def walk (d : Task) : Nat → View Nat → List Event
  | 0, _ => []
  | fuel+1, a =>
    if d.enabled a then .move a (d.next a) :: walk d fuel (d.next a)
    else [.leave a]

def probes (d : Task) : List Event := .enter (seed d) :: walk d 4 (seed d)

/-- Every discarded atom has an actual reachable witness. Each step
must be justified under the guard and all runtime arithmetic checks. -/
inductive Reach (d : Task) : View Nat → Prop
  | start : Reach d (seed d)
  | more {a : View Nat} (there : Reach d a) (go : d.enabled a = true)
      (fits : d.pair.Safe a.point) : Reach d (d.next a)

def Event.Legal (d : Task) : Event → Prop
  | .enter a => a = seed d
  | .move a b => Reach d a ∧ d.enabled a = true ∧ d.pair.Safe a.point ∧ b = d.next a
  | .leave a => Reach d a ∧ d.enabled a = false

def Supported (d : Task) : Prop := ∀ e ∈ probes d, e.Legal d

theorem witness {d : Task} {atom : Atom} {e : Event} (safe : Supported d)
    (found : (probes d).find? (Event.bad d atom) = some e) :
    e.Legal d ∧ atom.test d e.point = false := by
  have bad := List.find?_some found
  exact ⟨safe _ (List.mem_of_find?_eq_some found),
    by simpa using (Bool.and_eq_true_iff.mp bad).2⟩

theorem blocked {d : Task} {rank : Rank} {e : Event} (safe : Supported d)
    (found : (probes d).find? (Event.stuck rank) = some e) :
    ∃ a b, e = .move a b ∧ e.Legal d ∧ ¬ rank.eval b < rank.eval a := by
  have bad := List.find?_some found
  have legal := safe e (List.mem_of_find?_eq_some found)
  cases e with
  | enter | leave => contradiction
  | move a b => exact ⟨_,_,rfl,legal,Nat.not_lt_of_le (of_decide_eq_true bad)⟩

structure Budget where
  atoms : Nat := 128
  ranks : Nat := 32
  deriving DecidableEq, Repr

def Budget.allowed (b : Budget) : Bool := b.atoms ≤ 128 && b.ranks ≤ 32

/-- Delete only when the current row supplies a violation. Filtering
can only weaken the optional conjunction. Even when no atom fails,
each recursive call consumes an event from the fixed finite trace. -/
def prune (d : Task) (xs : List Atom) : List Event → List Atom
  | [] => xs
  | e::es => prune d (xs.filter (fun a => !e.bad d a)) es

theorem shrinking (d : Task) (xs : List Atom) (es : List Event) : List.Sublist (prune d xs es) xs := by
  induction es generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons _ _ ih => exact (ih _).trans (List.filter_sublist)

theorem survives {d : Task} {xs : List Atom} {a : Atom} {es : List Event} :
    a ∈ prune d xs es ↔ a ∈ xs ∧ ∀ e ∈ es, e.bad d a = false := by
  induction es generalizing xs with
  | nil => simp [prune]
  | cons e es ih => simp [prune,ih,and_assoc]

theorem refuted {d : Task} {atom : Atom} {xs : List Atom} (safe : Supported d)
    (tried : atom ∈ xs) (gone : atom ∉ prune d xs (probes d)) :
    ∃ e ∈ probes d, e.Legal d ∧ atom.test d e.point = false := by
  have bad : ¬ ∀ e ∈ probes d, e.bad d atom = false := fun pass =>
    gone (survives.mpr ⟨tried,pass⟩)
  simp only [Classical.not_forall,Bool.not_eq_false] at bad
  obtain ⟨e,mem,miss⟩ := bad
  exact ⟨_,mem,safe _ mem,by simpa using (Bool.and_eq_true_iff.mp miss).2⟩

structure Script where
  atoms : List Atom
  rank : Option Rank
  deriving Repr, DecidableEq

/-- A proposal can retain false relations. Every consumer needs a
universal certificate for the exact weakened predicate and selected rank. -/
def suggest (d : Task) (b : Budget := {}) : Script :=
  let tests := probes d
  ⟨prune d ((pool d).take (min b.atoms 128)) tests,
    ((ranks d).take (min b.ranks 32)).find? fun r => !tests.any (Event.stuck r)⟩

def Script.Holds [DecidableEq α] (script : Script) (d : Task) (a : View α) : Prop :=
  ∀ atom ∈ script.atoms, atom.test d a = true

def Script.measure (script : Script) (a : View α) : Nat :=
  (script.rank.map (Rank.eval a)).getD 0

end Theseus.Framework.Invariant
