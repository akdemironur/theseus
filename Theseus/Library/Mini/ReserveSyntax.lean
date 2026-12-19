import Theseus.Library.Mini.Syntax

/-! Both reserve methods first reject excessive requests. An in-capacity
copy request falls through and a move request returns explicitly. -/
namespace Theseus.Library.Mini.Source

def countTest (pos op id : String) (rhs : Expr) :=
  Expr.binary (info pos .bool) op (readVar pos id) rhs

def sizeCheck (pos literal raise arg id : String) :=
  Stmt.branch (countTest pos ">" id (.lit (info literal) 1048576))
    (.block [.eval (.raise (info raise .void) (some (.lit (info arg) 73)))]) .skip

def copyCheck := sizeCheck "122:9" "122:13" "122:22" "122:28" "d28"
def copyTest := countTest "123:9" ">" "d28" (load "123:13" capacity)
def copyCall := Expr.call (info "123:18" .void) growName [
  addr "123:18" ty (self "123:18"),readVar "123:32" "d28",null "123:35" ptrTy]
def reserveBody := [copyCheck,Stmt.branch copyTest (.block [.eval copyCall]) .skip]
def reserve : Func := ⟨reserveName,[receiver ty,⟨"d28",.int,false⟩],.void,
  .seq [.block reserveBody],false⟩

def moveCheck := sizeCheck "128:9" "128:13" "128:22" "128:28" "d29"
def moveTest := countTest "129:9" "<=" "d29" (load "129:14" capacity)
def movePrefix := [moveCheck,Stmt.branch moveTest (.block [.ret none]) .skip]
def reserveMove (rest : List Stmt) : Func := ⟨reserveMoveName,[receiver ty,⟨"d29",.int,false⟩],
  .void,.seq [.block (movePrefix ++ rest)],false⟩

variable {p : Program} (link : Header.Linked library p)
include link

theorem reserve_def : p.funcs.find? (·.name == reserveName) = some reserve := link.function rfl

/-- The rest of the linked body is bypassed by return for every request
in the no-growth domain. No property of those statements is needed. -/
theorem reserveMove_prefix :
    ∃ rest, p.funcs.find? (·.name == reserveMoveName) = some (reserveMove rest) := by
  let rest := match library.funcs.find? (·.name == reserveMoveName) with
    | some {body := .seq [.block ss],..} => ss.drop 2
    | _ => []
  exact ⟨rest,link.function rfl⟩

end Theseus.Library.Mini.Source
