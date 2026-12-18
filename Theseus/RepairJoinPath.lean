import Theseus.RepairChoicePath

/-! In the outer handler, each statement tries to place X(i++, (throw,0)).
The nearer handler resets i. Both orders therefore reach the same next
statement, although they disagree on i at the catch. Braces force i++ first.
The tail of the handler is left symbolic throughout this proof. -/
namespace Theseus.CoreLife.Repair.Join
open Ledger Choice
open scoped Theseus.CoreLife.Repair Theseus.CoreLife.Repair.Choice

set_option maxHeartbeats 15000000
set_option maxRecDepth 32768

def reset : Stmt := .eval (.binary lvalue "=" (.var lvalue "i") (.lit num 0))
def spelling (braces : Bool) := if braces then "{}" ++ name else name
def initArgs (braces : Bool) := Expr.construct obj (spelling braces) [inc,arg]
def retry (braces : Bool) : Stmt :=
  .attempt (.eval (.placeClass ptr "alias" "X" (initArgs braces))) [(none,reset)]

def chain : List Bool → Stmt
  | [] => choose
  | b :: bs => .seq [retry b,chain bs]

def exampleProgram (xs : List Bool) := withHandler (chain xs)

theorem flow_chain (body : Stmt) (bs : List Bool) :
    flow (withHandler body) locals gap (chain bs) = some none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have one : flow (withHandler body) locals gap (retry b) = some gap := by cases b <;> rfl
    rw [chain,flow,sequenceFlow] <;> try simp [retry]
    simp only [retry] at one ⊢
    rw [one]
    cases bs with
    | nil => rfl
    | cons c cs =>
      change (do
        let h ← flow (withHandler body) locals gap (chain (c :: cs))
        sequenceFlow (withHandler body) locals h []) = some none
      rw [ih]
      rfl

def pending (tail : Stmt) : Code :=
  [.commitClass ptr ⟨address,"x","X","~X"⟩, .drop, .handler [(none,reset)] [],.exec tail] ++
    continuation

def splitPoint (g : Nat) (b : Bool) (tail : Stmt) : Point :=
  ⟨.live (.eval (initArgs b) :: pending tail) [] (heap g .reserved),root g .reserved⟩

def order (g : Nat) (b : Bool) (tail : Stmt) (first : Bool) : Point :=
  let args := if first then [(inc,0),(arg,1)] else [(arg,1),(inc,0)]
  ⟨.live (ctorCode obj (spelling b) args ++ pending tail) [] (heap g .reserved),root g .reserved⟩

def catchHeap (g : Nat) (first : Bool) : Memory :=
  let value := if first then 1 else 0
  let i := {counterBlock with cells := Std.TreeMap.ofList [(0,Value.num value)]}
  ⟨#[none,some (object g .ended),some i,none,some exceptionBlock],[{},{},lexicalScope,{}]⟩

def caught (g : Nat) (tail : Stmt) (first : Bool) : Point :=
  ⟨.live (.exec reset :: .leave :: .endCatch ⟨.int,.loc outerEx⟩ :: .exec tail :: continuation)
    [] (catchHeap g first),root g .ended⟩

theorem begin_attempt (body : Stmt) (g : Nat) (b : Bool) (tail : Stmt) :
    Straight (withHandler body) (enter g (.seq [retry b,tail]))
      [.reserved address (g+1)] (splitPoint (g+1) b tail) := by
  unfold enter
  repeat choiceSilent
  refine Straight.front (u := [.reserved address (g+1)]) (d := root (g+1) .reserved)
    (w := []) (by local_eq) (by local_eq) (atRoot (by local_eq))
    (by local_eq) (by local_eq) (by local_eq) (reserve _) ?_
  exact arrived (by local_eq) (by local_eq)

theorem orders (body : Stmt) (g : Nat) (b : Bool) (tail : Stmt) :
    outgoing (withHandler body) (splitPoint g b tail).state =
      (order g b tail true).state :: if b then [] else [(order g b tail false).state] := by
  cases b <;> local_eq

theorem failed_arg (body : Stmt) (g : Nat) (b : Bool) (tail : Stmt) (first : Bool) :
    Straight (withHandler body) (order (g+1) b tail first)
      [.retired address (g+1)] (caught (g+1) tail first) := by
  unfold order
  cases first <;> (
    repeat choiceSilent
    refine Straight.front (u := [.retired address (g+1)]) (d := root (g+1) .ended)
      (w := []) (by local_eq) (by local_eq)
      (atRoot (by local_eq)) (by local_eq) (by local_eq)
      (by local_eq) (retire _ _ (.inl rfl)) ?_
    repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent)

theorem restore (body : Stmt) (g : Nat) (tail : Stmt) (first : Bool) :
    Straight (withHandler body) (caught g tail first) [] (enter g tail) := by
  unfold caught
  cases first <;> (repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent)

end Theseus.CoreLife.Repair.Join
