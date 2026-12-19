import Theseus.Library.Mini.Syntax

namespace Theseus.Library.Mini.Source

def decrement := Stmt.eval (.binary (info "149:5" .int .lvalue) "-=" (field "149:5" count)
  (.lit (info "149:10") 1))
def lastPointer := read "150:12" ptrTy (entry "150:12" (load "150:17" count))
def deleteLast := Expr.deleteObj (info "150:5" .void) false lastPointer
def resetLast := Stmt.eval (.binary (info "151:5" ptrTy .lvalue) "="
  (entry "151:5" (load "151:10" count)) (null "151:15" ptrTy))
def popBody := [decrement,Stmt.eval deleteLast,resetLast]
def pop : Func := ⟨popName,[receiver ty],.void,.seq [.block popBody],true⟩

def nonempty := Expr.binary (info "155:12" .bool) ">" (load "155:12" count) (.lit (info "155:16") 0)
def popCall := Expr.call (info "155:19" .void) popName [addr "155:19" ty (self "155:19")]
def iteration := Stmt.block [.eval popCall]
def clearLoop := Stmt.loop nonempty iteration .skip true
def clear : Func := ⟨clearName,[receiver ty],.void,.seq [.block [clearLoop]],true⟩

variable {p : Program} (link : Header.Linked library p)
include link
theorem pop_def : p.funcs.find? (·.name == popName) = some pop := link.function rfl
theorem clear_def : p.funcs.find? (·.name == clearName) = some clear := link.function rfl

end Theseus.Library.Mini.Source
