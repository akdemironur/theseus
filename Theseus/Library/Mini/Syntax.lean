import Theseus.Library.Mini.Public
import Theseus.Library.Mini.Library
import Theseus.Header

/-! Shared source expressions and checked field identities for all three
records. Positions refer to the independently imported library header. -/
namespace Theseus.Library.Mini.Source

def info (pos : String) (t := Ty.int) (c := Cat.prvalue) : Info :=
  ⟨t,c,"examples/library/mini_vector.hpp:" ++ pos⟩
def variableAt (pos id : String) (t : Ty) := Expr.var (info pos t .lvalue) id
def read (pos : String) (t : Ty) (e : Expr) := Expr.cast (info pos t) "LValueToRValue" e
def readVar (pos id : String) (t := Ty.int) := read pos t (variableAt pos id t)
def addr (pos : String) (t : Ty) (e : Expr) := Expr.unary (info pos (.ptr t)) "&" false e
def deref (pos : String) (t : Ty) (e : Expr) := Expr.unary (info pos t .lvalue) "*" false e
def self (pos : String) (t := ty) := deref pos t (readVar pos "this" (.ptr t))
def field (pos : String) (f : Param) (t := ty) :=
  Expr.member (info pos f.ty .lvalue) (self pos t) f.id
def load (pos : String) (f : Param) (t := ty) := read pos f.ty (field pos f t)
def null (pos : String) (t : Ty) :=
  Expr.cast (info pos t) "NullToPointer" (.lit (info pos (.ptr .void)) 0)

def receiver (t := ty) : Param := ⟨"this",.ptr t,false⟩
def allocations : Param := ⟨"d0",.int,false⟩
def copies : Param := ⟨"d1",.int,false⟩
def destroyed : Param := ⟨"d2",.int,false⟩
def planRecord : Record := {name := planCls, fields := [allocations,copies,destroyed]}
def value : Param := ⟨"d5",.int,false⟩
def itemPlan : Param := ⟨"d6",.ptr planTy,false⟩
def trackedRecord : Record :=
  {name := trackedCls, fields := [value,itemPlan], dtor := some trackedDtorName}
def plan : Param := ⟨"d12",.ptr planTy,false⟩
def data : Param := ⟨"d13",tableTy,false⟩
def count : Param := ⟨"d14",.int,false⟩
def capacity : Param := ⟨"d15",.int,false⟩
def record : Record := {name := cls, fields := [plan,data,count,capacity], dtor := some dtorName}

def checkAllocation (pos : String) :=
  Stmt.eval (.call (info pos .void) allocationName [addr pos planTy (deref pos planTy (load pos plan))])
def newSlots := Expr.newObj (info "54:12" tableTy) (some (readVar "54:25" "d11"))
  (some (.initList (info "54:27" (.array ptrTy 0)) []))
def tableBody := [
  checkAllocation "53:5",
  Stmt.eval (.binary (info "54:5" tableTy .lvalue) "=" (field "54:5" data) newSlots)]
def tableCtor : Func := ⟨tableCtorName,[receiver ty,⟨"d10",planTy,true⟩,⟨"d11",.int,false⟩],
  .void,.seq [
    .fieldInit plan (addr "52:43" planTy (variableAt "52:44" "d10" planTy)),
    .fieldInit data (null "52:53" tableTy),.fieldInit count (.lit (info "52:65") 0),
    .fieldInit capacity (readVar "52:73" "d11"),.block tableBody],false⟩

def observer (name pos : String) (f : Param) : Func := ⟨name,[receiver ty],.int,
  .seq [.block [.ret (some (load pos f))]],true⟩
def size := observer sizeName "103:38" count
def maximum := observer capacityName "104:42" capacity

def entry (pos : String) (idx : Expr) :=
  Expr.binary (info pos ptrTy .lvalue) "[]" (load pos data) idx
def element (pos index : String) (idx : Expr) := deref pos trackedTy (read index ptrTy (entry index idx))
def atResult := Expr.cast (info "106:52" trackedTy .lvalue) "NoOp"
  (element "106:52" "106:53" (readVar "106:58" "d25"))
def access : Func := ⟨atName,[receiver ty,⟨"d25",.int,false⟩],trackedTy,
  .seq [.block [.ret (some atResult)]],true⟩

def freeSlots (pos arg : String) := Expr.deleteObj (info pos .void) true (load arg data)
def destroyBody := [
  Stmt.eval (.call (info "159:5" .void) clearName [addr "159:5" ty (self "159:5")]),
  Stmt.eval (freeSlots "160:5" "160:14")]
def destroy : Func := ⟨dtorName,[receiver ty],.void,.seq [.block destroyBody],true⟩

variable {p : Program} (link : Header.Linked library p)
include link

theorem plan_def : p.records.find? (·.name == planCls) = some planRecord := link.record rfl
theorem tracked_def : p.records.find? (·.name == trackedCls) = some trackedRecord := link.record rfl
theorem record_def : p.records.find? (·.name == cls) = some record := link.record rfl
theorem table_def : p.funcs.find? (·.name == tableCtorName) = some tableCtor := link.function rfl
theorem size_def : p.funcs.find? (·.name == sizeName) = some size := link.function rfl
theorem capacity_def : p.funcs.find? (·.name == capacityName) = some maximum := link.function rfl
theorem access_def : p.funcs.find? (·.name == atName) = some access := link.function rfl
theorem destroy_def : p.funcs.find? (·.name == dtorName) = some destroy := link.function rfl

end Theseus.Library.Mini.Source
