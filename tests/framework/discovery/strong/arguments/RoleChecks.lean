import Theseus.Framework.MutableInfer
import Theseus.Framework.DiscoverSearch

namespace ScalarInputControls
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable.Flow Framework.Buffer.Discovery

def ip : Info := ⟨.int,.prvalue,"sample"⟩
def il : Info := ⟨.int,.lvalue,"sample"⟩
def num (n : Int) := Expr.lit ip n
def cell (id : String) := Expr.cast ip "LValueToRValue" (.var il id)
def test (x y : Expr) := Expr.binary ⟨.bool,.prvalue,"sample"⟩ "<" x y
def bump (id : String) := Stmt.eval (.unary il "++" false (.var il id))
def param (id : String) : Param := ⟨id,.int,false⟩
def ptr : Param := ⟨"a",.ptr .int,false⟩
def fn (args : List Param) (rhs : Expr := cell "n") (step : Stmt := bump "i") : Func :=
  ⟨"f", args, .int, .block [
    .decl (param "i") (num 0), .decl (param "hi") rhs,
    .loop (test (cell "i") (cell "hi")) step .skip true,
    .ret (some (cell "i"))], false⟩

def wide := fn [param "x", ptr, param "z", param "n", param "w"]
def selected : Definition {funcs := [wide]} := ⟨"f",wide,rfl⟩

run_cmd do
  let p ← analyzeScalars "synthetic" (Lean.mkIdent ``selected)
  unless p.params == ["x","a","z","n","w"] && p.ptr == "a" && p.len == "n" &&
    p.scalarIds == ["x","z","w"] && p.arg == some "x" && p.slots == 7 &&
    p.locals.map Prod.fst == ["i","hi"] && p.paths.all (·.values.length == 2) do
    throwError "physical ABI order or role assignment"
  let s := Space.ofScalars p
  unless s.ids == ["n","x","i","hi","z","w"] && s.signed == ["x","z","w"] &&
      s.plan.slots == p.slots && s.plan.params == p.params do
    throwError "virtual coordinate placement"
  let .ok edges := s.edges | throwError "expected affine edges"
  unless edges.length == 1 do throwError "unexpected branch count"
  for i in [0,1,4,5] do
    unless (s.images s.plan.locals)[i]? == some (some (s.axis i)) &&
      edges.all (fun e => e.next[i]? == some (some (s.axis i))) do
      throwError "moving formal at {i}"

def wrong (value : Except String Plan) (expected : String) : Bool :=
  match value with
  | .ok _ => false
  | .error msg => msg == expected

#guard wrong (discover wide) "expected one or two integer arguments alongside the pointer"
#guard wrong (discoverScalars (fn wide.params (.binary ip "+" (cell "n") (cell "z"))))
  "expected a unique length argument in the loop comparison"
#guard wrong (discoverScalars (fn wide.params (num 12)))
  "expected a unique length argument in the loop comparison"
#guard wrong (discoverScalars (fn wide.params (cell "n") (bump "z"))) "unknown local z"
#guard wrong (discoverScalars (fn (ptr :: wide.params))) "expected distinct by-value parameters"

def assignment := Stmt.eval (.binary il "=" (.var il "z") (cell "w"))
#guard wrong (discoverScalars (fn wide.params (cell "n") assignment)) "write outside loop locals z"

def write := Stmt.eval (.binary il "="
  (.binary il "[]" (.cast ⟨.ptr .int,.prvalue,""⟩ "LValueToRValue"
    (.var ⟨.ptr .int,.lvalue,""⟩ "a")) (cell "i")) (cell "x"))
#guard wrong (discoverScalars (fn wide.params (cell "n") write)) "array write in read-only body"

def oldSame (params : List Param) : Bool := Id.run do
  let .ok p := discover (fn params) | return false
  let .ok q := discoverScalars (fn params) | return false
  let old := (Space.ofPlan p).classify
  let next := Space.ofScalars q
  return p == q && old.plan == next.plan && old.ids == next.ids && old.signed == next.signed

#guard oldSame [param "n",ptr]
#guard oldSame [param "x",ptr,param "n"]
#guard oldSame [param "n",param "x",ptr]

-- A seeded signed value stays signed even when the initialization is nonlinear.
def linked : Func :=
  {wide with body := .block [
    .decl (param "i") (num 0),
    .decl (param "m") (.binary ip "*" (cell "z") (cell "w")),
    .decl (param "t") (num 0),
    .loop (test (cell "i") (cell "n"))
      (.block [.eval (.binary il "=" (.var il "t") (cell "m")), bump "i"]) .skip true,
    .ret (some (cell "t"))]}

#guard (Id.run do
  let .ok p := discoverScalars linked | return false
  let s := Space.ofScalars p
  return ["m","t","x","z","w"].all (s.signed.contains ·) && !s.signed.contains "i")

-- Arity does not relax the existing search budget.
#guard (Id.run do
  let .ok p := discoverScalars (fn (wide.params ++ [param "u",param "v",param "s"])) | return false
  let .error notes := suggest (Space.ofScalars p) | return false
  return notes == #["discovery supports one to five integer locals"])

#guard (Id.run do
  let .ok p := discoverScalars (fn [param "x",ptr,param "n",param "z"]) | return false
  let s := Space.ofScalars p
  let .ok verdict := suggest s | return false
  return verdict.rank.coeffs.length == 5)

end ScalarInputControls
