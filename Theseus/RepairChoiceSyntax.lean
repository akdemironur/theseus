import Theseus.RepairAttempts

/-! Each item in the syntax chooses parentheses or braces for a
rethrowing placement initializer. After that list, two increments compete
in the arguments to a single replacement constructor. The left parameter
controls whether the constructor throws and a nested handler repairs x. -/

namespace Theseus.CoreLife.Repair.Choice

def counter : Param := ⟨"i",.int,false⟩
def lvalue : Info := ⟨.int,.lvalue,"i"⟩
def inc : Expr := .unary num "++" true (.var lvalue "i")
def name := "X(int,int)"
def competing : Expr := .construct obj name [inc,inc]

def repair : Stmt :=
  .seq [.eval (.placeClass ptr "alias" "X" init), .ret (some (.lit num 1))]

def choose : Stmt :=
  .attempt (.eval (.placeClass ptr "alias" "X" competing)) [(none,repair)]

def steps : List Bool → Stmt
  | [] => choose
  | b :: bs => .seq [attempt b, steps bs]

def locals : Env := counter :: env

def mainBody (xs : List Bool) : Stmt :=
  .block [
    .decl ⟨"x",ty,false⟩ init,
    .decl ⟨"alias",ty,true⟩ (.var ⟨ty,.lvalue,"x"⟩ "x"),
    .decl counter (.lit num 0),
    .eval (.endClass voidInfo "alias" "X"),
    .attempt (.eval (.raise voidInfo (some (.lit num 7)))) [(none,steps xs)]]

def ctor : Func :=
  ⟨name,[receiver "X",⟨"a",.int,false⟩,⟨"b",.int,false⟩],.void,
    .branch (.cast num "LValueToRValue" (.var lvalue "a"))
      (.eval (.raise voidInfo (some (.lit num 9)))) .skip,
    false⟩

def input (xs : List Bool) : Program :=
  { records := (program xs).records
    funcs := [⟨"main",[],.int,mainBody xs,false⟩, ctor] ++ (program xs).funcs.tail }

theorem flow_steps (xs bs : List Bool) :
    flow (input xs) locals gap (steps bs) = some none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have one : flow (input xs) locals gap (attempt b) = some gap := by cases b <;> rfl
    rw [steps,flow,sequenceFlow] <;> try simp [attempt]
    simp only [attempt] at one ⊢
    rw [one]
    cases bs with
    | nil => rfl
    | cons c cs =>
      change (do
        let h ← flow (input xs) locals gap (steps (c :: cs))
        sequenceFlow (input xs) locals h []) = some none
      rw [ih]
      rfl

theorem syntax_ok (xs : List Bool) : screen (input xs) = true := by
  have h := flow_steps xs xs
  have handler : flow (input xs) locals gap
      (.attempt (.eval (.raise voidInfo (some (.lit num 7)))) [(none,steps xs)]) =
      some none := by
    change (do
      let b ← flow (input xs) locals gap (steps xs)
      guard (gap == b || true)
      return b) = some none
    rw [h]
    rfl
  have main : flow (input xs) [] none (mainBody xs) = some none := by
    change (do
      let b ← flow (input xs) locals gap
        (.attempt (.eval (.raise voidInfo (some (.lit num 7)))) [(none,steps xs)])
      sequenceFlow (input xs) locals b []) = some none
    rw [handler]
    rfl
  change ((flow (input xs) [] none (mainBody xs) == some none) && true) = true
  rw [main]
  rfl

end Theseus.CoreLife.Repair.Choice
