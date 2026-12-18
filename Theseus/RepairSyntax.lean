import Theseus.CoreProfile

/-! The number of failed attempts is a syntax parameter. Each item
chooses the constructor argument-list form. While handling an integer,
an initializer can rethrow it. A nearer handler catches that exception
and the next statement retries. The outer handler keeps the original
exception alive until successful reconstruction. -/
namespace Theseus.CoreLife.Repair

def ty := Ty.record "X"
def num : Info := ⟨.int,.prvalue,"i"⟩
def voidInfo : Info := ⟨.void,.prvalue,"throw"⟩
def obj : Info := ⟨ty,.prvalue,"X"⟩
def ptr : Info := ⟨.ptr ty,.prvalue,"placement"⟩
def init := Expr.construct obj "" []
def arg := Expr.binary num "," (.raise voidInfo none) (.lit num 0)

def attempt (braced : Bool) : Stmt :=
  let f := if braced then "{}X(int)" else "X(int)"
  .attempt (.eval (.placeClass ptr "alias" "X" (.construct obj f [arg]))) [(none,.skip)]

def attempts : List Bool → Stmt
  | [] => .eval (.placeClass ptr "alias" "X" init)
  | b :: bs => .seq [attempt b, attempts bs]

def env : Env := [⟨"alias",ty,true⟩,⟨"x",ty,false⟩]
def gap : Gap := some ("alias","X")

def body (xs : List Bool) : Stmt :=
  .block [
    .decl ⟨"x",ty,false⟩ init,
    .decl ⟨"alias",ty,true⟩ (.var ⟨ty,.lvalue,"x"⟩ "x"),
    .eval (.endClass voidInfo "alias" "X"),
    .attempt (.eval (.raise voidInfo (some (.lit num 7)))) [(none,attempts xs)]]

def program (xs : List Bool) : Program :=
  { records := [{name := "X",fields := [],dtor := some "~X"}]
    funcs := [
      ⟨"main",[],.int,body xs,false⟩,
      ⟨"~X",[receiver "X"],.void,.block [],true⟩,
      ⟨"X(int)",[receiver "X",⟨"n",.int,false⟩],.void,.block [],false⟩] }

theorem flow_attempts (xs bs : List Bool) :
    flow (program xs) env gap (attempts bs) = some none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have one : flow (program xs) env gap (attempt b) = some gap := by cases b <;> rfl
    rw [attempts,flow,sequenceFlow] <;> try simp [attempt]
    simp only [attempt] at one ⊢
    rw [one]
    cases bs with
    | nil => rfl
    | cons c cs =>
      change (do
        let h ← flow (program xs) env gap (attempts (c :: cs))
        sequenceFlow (program xs) env h []) = some none
      rw [ih]
      rfl

theorem screened (xs : List Bool) : screen (program xs) = true := by
  have h := flow_attempts xs xs
  have handler : flow (program xs) env gap
      (.attempt (.eval (.raise voidInfo (some (.lit num 7)))) [(none,attempts xs)]) =
      some none := by
    change (do
      let b ← flow (program xs) env gap (attempts xs)
      guard (gap == b || true)
      return b) = some none
    rw [h]
    rfl
  have main : flow (program xs) [] none (body xs) = some none := by
    change (do
      let b ← flow (program xs) env gap
        (.attempt (.eval (.raise voidInfo (some (.lit num 7)))) [(none,attempts xs)])
      sequenceFlow (program xs) env b []) = some none
    rw [handler]
    rfl
  change ((flow (program xs) [] none (body xs) == some none) && true) = true
  rw [main]
  rfl

end Theseus.CoreLife.Repair
