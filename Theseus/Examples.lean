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
  { funcs := [⟨"main", [], .int, .block [.ret (some (literal 42))], false⟩] }

/-- Declaration IDs for the parameter and the caller's x are distinct. -/
def aliasProgram (ref : Bool) : Program :=
  let bump : Func := ⟨"bump", [⟨"arg", .int, ref⟩], .int, .block [
    .eval (.binary locInfo "=" (var "arg") (add (read "arg") (literal 1))),
    .ret (some (read "arg"))], false⟩
  let actual := if ref then var "x" else read "x"
  let entry : Func := ⟨"main", [], .int, .block [
    .seq [.decl ⟨"x", .int, false⟩ (literal 40)],
    .seq [.decl ⟨"y", .int, false⟩ (.call intInfo "bump" [actual])],
    .ret (some (add (read "x") (read "y")))], false⟩
  { funcs := [bump, entry] }


theorem returns42 : OutcomeOf tiny (.normal 42) :=
  initial_sound (fuel := 10) (by decide +kernel)

theorem byReference : OutcomeOf (aliasProgram true) (.normal 82) :=
  initial_sound (fuel := 64) (by decide +kernel)

theorem byValue : OutcomeOf (aliasProgram false) (.normal 81) :=
  initial_sound (fuel := 64) (by decide +kernel)


private def objInfo (name : String) : Info := { intInfo with ty := .record name }

private def programWith (stmts : List Stmt) (records : List Record := []) : Program :=
  { funcs := [{ name := "main", params := [], result := .int, body := .block stmts }], records }

/-- The last value is read through two independently allocated member slots. -/
def nestedMember : Program :=
  let leaf := objInfo "Leaf"
  let owner := objInfo "Owner"
  let inner := Expr.construct leaf "{}@aggregate" [literal 42]
  let outer := Expr.construct owner "{}@aggregate" [inner]
  let part := Expr.member {leaf with cat := .lvalue} (.var {owner with cat := .lvalue} "o") "part"
  programWith [
    .decl ⟨"o", owner.ty, false⟩ outer,
    .ret (some (.cast intInfo "LValueToRValue" (.member locInfo part "n")))] [
      { name := "Leaf", fields := [⟨"n", .int, false⟩] },
      { name := "Owner", fields := [⟨"part", leaf.ty, false⟩] }]

def recordArray : Program :=
  let leaf := objInfo "Leaf"
  let arr := { intInfo with ty := Ty.array leaf.ty 2 }
  let elem := Expr.construct leaf "" []
  programWith [
    .block [.decl ⟨"a", arr.ty, false⟩ (.recordArray arr [elem] (some elem))],
    .ret (some (literal 42))] [{ name := "Leaf", fields := [] }]

def caught : Program :=
  let i := { intInfo with ty := Ty.void }
  let inner := Stmt.attempt (.block [.eval (.raise i (some (literal 42)))])
    [(some ⟨"ref", .int, true⟩, .block [.eval (.raise i none)])]
  programWith [.attempt (.block [inner])
    [(some ⟨"code", .int, false⟩, .block [.ret (some (read "code"))])]]

set_option maxRecDepth 8192 in
theorem nestedMember42 : OutcomeOf nestedMember (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem recordArray42 : OutcomeOf recordArray (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

theorem caught42 : OutcomeOf caught (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)


/-- A base pointer designates the base subobject. Virtual dispatch adjusts the
    receiver back to the enclosing derived object for the selected body. -/
def virtualProgram : Program :=
  let b := objInfo "Base"
  let d := objInfo "Derived"
  let recv : Param := ⟨"this", .ptr d.ty, false⟩
  let make := Expr.construct d "{}@aggregate" [.construct b "" []]
  let loc := Expr.var {d with cat := .lvalue} "obj"
  let base := Expr.baseCast {b with cat := .lvalue} [("Base", false)] loc
  let ptr := Expr.unary {b with ty := .ptr b.ty} "&" false base
  let call := Expr.call intInfo "virtual:base_f" [ptr]
  let prog := programWith [.decl ⟨"obj", d.ty, false⟩ make, .ret (some call)] [
    { name := "Base", fields := [], virtuals := [("f()", "base_f")] },
    { name := "Derived", fields := [⟨"base:Base", b.ty, false⟩], virtuals := [("f()", "derived_f")] }]
  let method : Func := ⟨"derived_f", [recv], .int, .ret (some (literal 42)), false⟩
  { prog with funcs := method :: prog.funcs }

set_option maxRecDepth 8192 in
theorem virtual42 : OutcomeOf virtualProgram (.normal 42) :=
  initial_sound (fuel := 96) (by decide +kernel)

end Theseus.Examples
