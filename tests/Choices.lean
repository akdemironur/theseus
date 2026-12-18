import Theseus.Examples

/-! Exercises the rules which are deliberately absent from the fixed CLI trace. -/
open Theseus

private def intInfo : Info := ⟨.int, .prvalue, "choice.cpp:1:1"⟩
private def refInfo : Info := {intInfo with cat := .lvalue}
private def load (x : String) := Expr.cast intInfo "LValueToRValue" (.var refInfo x)
private def post := Expr.unary intInfo "++" true (.var refInfo "i")
private def pairFn : Func :=
  ⟨"pair", [⟨"a", .int, false⟩, ⟨"b", .int, false⟩], .int,
    .ret (some (.binary intInfo "+"
      (.binary intInfo "*" (load "a") (.lit intInfo 10)) (load "b"))), false⟩
private def program : Program := {funcs := [pairFn]}
private def mem : Memory := (({} : Memory).bind "i" false (.num 0)).toOption.getD {}
private def before : State := .live [.eval (.call intInfo "pair" [post, post])] [] mem
private def backwards : State :=
  .live (callCode intInfo "pair" [(post, 1), (post, 0)]) [] mem

private theorem reverseCall : Step program .all before backwards := by
  apply Step.callOrder (xs := [(post, 1), (post, 0)]) rfl
  exact ⟨List.Perm.swap _ _ [], by intro h; contradiction⟩

-- From the same state, f(i++, i++) admits both results. Only the
-- first step of the second derivation needs a different schedule.
example : ∃ t, Reaches program .all before t ∧ Final t (.normal 1) :=
  run_sound (fuel := 100) (by decide +kernel)

example : ∃ t, Reaches program .all before t ∧ Final t (.normal 10) := by
  have h : run program 100 backwards = some (.normal 10) := by decide +kernel
  obtain ⟨t, hr, hf⟩ := run_sound (mode := .all) h
  exact ⟨t, .cons reverseCall hr, hf⟩

example (a b : Expr) :
    Step program .all (.live [.eval (.binary intInfo "+" a b)] [] {})
      (.live [.eval b, .eval a, .binary intInfo "+" true] [] {}) :=
  .rightFirst rfl (by decide)

private def recordInfo : Info := {intInfo with ty := .record "C"}

example (a b : Expr) :
    Step program .all (.live [.eval (.construct recordInfo "c" [a, b])] [] {})
      (.live (ctorCode recordInfo "c" [(b, 1), (a, 0)]) [] {}) :=
  Step.ctorOrder (f := "c") (xs := [(b, 1), (a, 0)]) rfl (by decide) (List.Perm.swap _ _ [])

private def pairMem : Memory :=
  (mem.bind "j" false (.num 0)).toOption.getD {}
private def cmp : Info := {intInfo with ty := .bool}
private def eqState : State :=
  .live [.binary cmp "==" false] [.ptr ⟨2, 0⟩, .ptr ⟨1, 1⟩] pairMem

example : Step program .all eqState (.live [] [.num 1] pairMem) := by
  apply Step.onePastEq rfl (Or.inl rfl)
  decide

example : ∃ t, Reaches program .fixed eqState t ∧ Final t (.normal 0) :=
  run_sound (fuel := 3) (by decide +kernel)

-- A malformed hand-built array AST can omit its required filler. Clang
-- supplies a filler or rejects the source, so this is a core-only guard.
example (i : Info) (arr : Value) (vs : Stack) (m : Memory) (k : Code) :
    Step program .fixed (.live (.arrayNext i arr 1 [] none :: k) vs m)
      (checked i (.error (.unsupported "missing record array initializer"))) :=
  .arrayMissing
