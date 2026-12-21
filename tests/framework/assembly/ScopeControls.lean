import ScopePair

/-! Keep the imported declarations and isolate lexical mistakes. Passing
    this filter alone gives no permission to execute a statement. -/
namespace Pair.ScopeTest
open Theseus Framework.Assembly
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def intInfo : Info := ⟨.int,.prvalue,""⟩
def intVar (x : String) := Expr.var {intInfo with cat := .lvalue} x
def localInt (x : String) := Stmt.decl ⟨x,.int,false⟩ (.lit intInfo 0)
def block (ss : List Stmt) : Program := {funcs := [⟨"f",[],.void,.block ss,false⟩]}

theorem visibility :
    eligible (block [.seq [localInt "x"],.eval (intVar "x")]) = true ∧
    eligible (block [.seq [localInt "x"],.block [.eval (intVar "x")]]) = true ∧
    eligible (block [.block [localInt "x"],.eval (intVar "x")]) = false ∧
    eligible (block [.decl ⟨"x",.int,false⟩ (intVar "x")]) = false ∧
    eligible (block [.eval (intVar "x"),localInt "x"]) = false ∧
    eligible (block [.eval (intVar "free")]) = false := by decide +kernel

theorem branches :
    let inner := Stmt.block [localInt "x",.eval (intVar "x")]
    let use := Stmt.eval (intVar "x")
    let test := Expr.lit ⟨.bool,.prvalue,""⟩ 1
    eligible (block [.branch test inner .skip]) = true ∧
    eligible (block [.branch test inner use]) = false ∧
    eligible (block [.branch test inner .skip,use]) = false ∧
    eligible (block [.branch test inner inner]) = false ∧
    eligible (block [.loop test inner .skip true]) = true ∧
    eligible (block [.loop test inner use true]) = false ∧
    eligible (block [.loop test inner .skip false,use]) = false ∧
    eligible (block [.loop test (localInt "x") .skip true]) = false := by decide +kernel

/-- Append to the imported reset after its inner block. The parameter
    remains live, the local retiring does not, and neither the field id
    nor an unrelated method's parameter belongs to the local environment. -/
def appendReset (s : Stmt) : Program :=
  { Pair.b with funcs := Pair.b.funcs.map fun f =>
    if f.name == "_ZN9OwnerCell5resetEPi" then {f with body := .seq [f.body,s]} else f }

def readAs (t : Ty) (name : String) := Stmt.eval (.var ⟨t,.lvalue,""⟩ name)

theorem reset :
    eligible (appendReset (readAs (.ptr .int) "d3")) = true ∧
    eligible (appendReset (readAs (.record "OwnerCell") "d4")) = false ∧
    eligible (appendReset (readAs (.ptr .int) "d0")) = false ∧
    eligible (appendReset (readAs (.ptr .int) "d1")) = false ∧
    eligible (appendReset (readAs .int "d3")) = false ∧
    eligible (appendReset (readAs (.ptr (.record "OwnerCell")) "this")) = true := by decide +kernel

theorem capture :
    eligible (appendReset (localInt "this")) = false ∧
    eligible (appendReset (localInt "d3")) = false ∧
    eligible (appendReset (localInt "d1")) = false ∧
    eligible (appendReset (localInt "d4")) = false ∧
    eligible (block [.eval (intVar "this")]) = false ∧
    eligible {funcs := [⟨"f",[⟨"this",.int,false⟩],.void,.skip,false⟩]} = false := by decide +kernel

def without (p : Program) (i : Nat) := {p with funcs := p.funcs.eraseIdx i}

/-- Removal in order of a direct call target, a specialization,
    the constructor used by reset, and the destructor in the record. -/
theorem missing :
    eligible (without Pair.a 3) = false ∧ eligible (without Pair.a 9) = false ∧
    eligible (without Pair.b 0) = false ∧ eligible (without Pair.b 1) = false := by decide +kernel

def asField (id : String) : Stmt :=
  let r := Ty.record "OwnerCell"
  let self := Expr.var ⟨.ptr r,.lvalue,""⟩ "this"
  .eval (.member ⟨.ptr .int,.lvalue,""⟩
    (.unary ⟨r,.lvalue,""⟩ "*" false (.cast ⟨.ptr r,.prvalue,""⟩ "LValueToRValue" self)) id)

theorem fieldReference :
    eligible (appendReset (asField "d1")) = true ∧
    eligible (appendReset (asField "d3")) = false ∧
    eligible (appendReset (asField "missing")) = false ∧
    eligible (appendReset (.fieldInit ⟨"d3",.ptr .int,false⟩ (.lit intInfo 0))) = false ∧
    ids (appendReset (.fieldInit ⟨"d3",.ptr .int,false⟩ (.lit intInfo 0))) = ids Pair.b :=
  by decide +kernel

theorem unsupported :
    eligible (block [.attempt .skip []]) = false ∧
    eligible (block [.eval (.raise intInfo none)]) = false ∧
    eligible (block [.eval (.unary intInfo "unknown" false (.lit intInfo 0))]) = false ∧
    eligible {Pair.b with constantFns := ["_ZNK9OwnerCell3getEv"]} = false := by decide +kernel

#print axioms visibility
#print axioms branches
#print axioms reset
#print axioms capture
#print axioms missing
#print axioms fieldReference
#print axioms unsupported
#print axioms Theseus.Framework.Assembly.Scope.distinct
#print axioms Theseus.Framework.Assembly.Scope.noReceiver
#print axioms Theseus.Framework.Assembly.Scope.checked
end Pair.ScopeTest
