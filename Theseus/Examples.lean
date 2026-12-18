import Theseus.Run

namespace Theseus.Examples
deriving instance DecidableEq for Outcome

private def intInfo : Info := ⟨.int, .prvalue, "example"⟩
private def locInfo : Info := {intInfo with cat := .lvalue}
private def literal (n : Int) := Expr.lit intInfo n
private def var (x : String) := Expr.var locInfo x
private def read (x : String) := Expr.cast intInfo "LValueToRValue" (var x)
private def add (x y : Expr) := Expr.binary intInfo "+" x y

def tiny : Program :=
  { funcs := [⟨"main", [], .int, .block [.ret (some (literal 42))]⟩] }

/-- Declaration IDs for the parameter and the caller's x are distinct. -/
def aliasProgram (ref : Bool) : Program :=
  let bump : Func := ⟨"bump", [⟨"arg", .int, ref⟩], .int, .block [
    .eval (.binary locInfo "=" (var "arg") (add (read "arg") (literal 1))),
    .ret (some (read "arg"))]⟩
  let actual := if ref then var "x" else read "x"
  let entry : Func := ⟨"main", [], .int, .block [
    .seq [.decl ⟨"x", .int, false⟩ (literal 40)],
    .seq [.decl ⟨"y", .int, false⟩ (.call intInfo "bump" [actual])],
    .ret (some (add (read "x") (read "y")))]⟩
  { funcs := [bump, entry] }


theorem returns42 : OutcomeOf tiny (.normal 42) :=
  initial_sound (fuel := 9) (by decide +kernel)

theorem byReference : OutcomeOf (aliasProgram true) (.normal 82) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem byValue : OutcomeOf (aliasProgram false) (.normal 81) :=
  initial_sound (fuel := 64) (by decide +kernel)

end Theseus.Examples
