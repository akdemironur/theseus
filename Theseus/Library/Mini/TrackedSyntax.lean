import Theseus.Library.Mini.Syntax

/-! The selected nontrivial tracked type. The constructor and assignment
overloads have independent identities. The copy hook follows field
initialization, while a move clears its source. -/
namespace Theseus.Library.Mini.Source

def trackedCtor : Func :=
  ⟨trackedCtorName,[receiver trackedTy,⟨"d3",.int,false⟩,⟨"d4",planTy,true⟩],.void,.seq [
    .fieldInit value (readVar "25:50" "d3"),
    .fieldInit itemPlan (addr "25:59" planTy (variableAt "25:60" "d4" planTy)),.block []],true⟩

def sourceField (pos id : String) (f : Param) :=
  Expr.member (info pos f.ty .lvalue) (variableAt pos id trackedTy) f.id

def sourceLoad (pos id : String) (f : Param) := read pos f.ty (sourceField pos id f)

def checkCopy := Stmt.eval (.call (info "27:5" .void) copyName [
  addr "27:5" planTy (deref "27:5" planTy (load "27:5" itemPlan trackedTy))])

def trackedCopy : Func :=
  ⟨trackedCopyName,[receiver trackedTy,⟨"d7",trackedTy,true⟩],.void,.seq [
    .fieldInit value (sourceLoad "26:37" "d7" value),
    .fieldInit itemPlan (sourceLoad "26:52" "d7" itemPlan),.block [checkCopy]],false⟩

def resetSource (pos rhs id : String) := Stmt.eval (.binary (info pos .int .lvalue) "="
  (sourceField pos id value) (.lit (info rhs) 0))

def trackedMove : Func :=
  ⟨trackedMoveName,[receiver trackedTy,⟨"d8",trackedTy,true⟩],.void,.seq [
    .fieldInit value (sourceLoad "29:41" "d8" value),
    .fieldInit itemPlan (sourceLoad "29:56" "d8" itemPlan),
    .block [resetSource "30:5" "30:15" "d8"]],true⟩

def notSame := Expr.binary (info "33:9" .bool) "!="
  (readVar "33:9" "this" ptrTy) (addr "33:17" trackedTy (variableAt "33:18" "d9" trackedTy))
def transferValue := Stmt.eval (.binary (info "34:7" .int .lvalue) "="
  (field "34:7" value trackedTy) (sourceLoad "34:15" "d9" value))
def assignBody := Stmt.block [transferValue,resetSource "35:7" "35:17" "d9"]
def returnSelf := Stmt.ret (some (deref "37:12" trackedTy (readVar "37:13" "this" ptrTy)))

def trackedAssign : Func :=
  ⟨trackedAssignName,[receiver trackedTy,⟨"d9",trackedTy,true⟩],trackedTy,.seq [
    .block [.branch notSame assignBody .skip,returnSelf]],true⟩

def counter (pos : String) := Expr.member (info pos .int .lvalue)
  (deref pos planTy (load pos itemPlan trackedTy)) destroyed.id
def belowMax := Expr.binary (info "40:9" .bool) "<"
  (read "40:9" .int (counter "40:9")) (.lit (info "40:27") 2147483647)
def bump := Stmt.block [.eval (.binary (info "40:39" .int .lvalue) "+="
  (counter "40:39") (.lit (info "40:58") 1))]
def trackedDtor : Func := ⟨trackedDtorName,[receiver trackedTy],.void,.seq [
  .block [.branch belowMax bump .skip]],true⟩

variable {p : Program} (link : Header.Linked library p)
include link

theorem trackedCtor_def : p.funcs.find? (·.name == trackedCtorName) = some trackedCtor :=
  link.function rfl
theorem trackedCopy_def : p.funcs.find? (·.name == trackedCopyName) = some trackedCopy :=
  link.function rfl
theorem trackedMove_def : p.funcs.find? (·.name == trackedMoveName) = some trackedMove :=
  link.function rfl
theorem trackedAssign_def : p.funcs.find? (·.name == trackedAssignName) = some trackedAssign :=
  link.function rfl
theorem trackedDtor_def : p.funcs.find? (·.name == trackedDtorName) = some trackedDtor :=
  link.function rfl

end Theseus.Library.Mini.Source
