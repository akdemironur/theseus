namespace Theseus

inductive Ty where
  | int | uint | bool | long | ulong | void
  | ptr (base : Ty)
  | array (base : Ty) (size : Nat)
  | record (name : String)
  deriving Repr, BEq, Inhabited

inductive Cat where
  | lvalue | prvalue | xvalue
  deriving Repr, BEq, Inhabited

structure Info where
  ty : Ty
  cat : Cat
  atLoc : String
  deriving Repr, Inhabited

/-- A reference declaration binds an existing location. Its expression type
    is the referred-to type, as it is in Clang. -/
structure Param where
  id : String
  ty : Ty
  isRef : Bool := false
  deriving Repr, Inhabited

inductive Expr where
  | lit (info : Info) (n : Int)
  | var (info : Info) (id : String)
  | cast (info : Info) (kind : String) (e : Expr)
  | baseCast (info : Info) (path : List (String × Bool)) (e : Expr)
  | unary (info : Info) (op : String) (post : Bool) (e : Expr)
  | binary (info : Info) (op : String) (lhs rhs : Expr)
  | cond (info : Info) (test yes no : Expr)
  | call (info : Info) (name : String) (args : List Expr)
  | initList (info : Info) (items : List Expr)
  | recordArray (info : Info) (items : List Expr) (fill : Option Expr)
  | newObj (info : Info) (size : Option Expr) (init : Option Expr)
  | deleteObj (info : Info) (isArray : Bool) (e : Expr)
  | member (info : Info) (base : Expr) (field : String)
  | construct (info : Info) (name : String) (args : List Expr)
  | cleanup (info : Info) (e : Expr)
  | raise (info : Info) (value : Option Expr)
  deriving Repr, Inhabited

def Expr.info : Expr → Info
  | .lit i _ | .var i _ | .cast i .. | .baseCast i .. | .unary i .. | .binary i ..
  | .cond i .. | .call i .. | .initList i _ | .recordArray i .. | .newObj i .. | .deleteObj i ..
  | .member i .. | .construct i .. | .cleanup i _ | .raise i _ => i

inductive Stmt where
  | skip
  | seq (items : List Stmt)
  | block (items : List Stmt)
  | decl (param : Param) (init : Expr)
  | fieldInit (field : Param) (init : Expr)
  | eval (e : Expr)
  | ret (e : Option Expr)
  | branch (test : Expr) (yes no : Stmt)
  | loop (test : Expr) (body incr : Stmt) (testFirst : Bool)
  | brk | cont
  | attempt (body : Stmt) (handlers : List (Option Param × Stmt))
  deriving Repr, Inhabited

structure Func where
  name : String
  params : List Param
  result : Ty
  body : Stmt
  nonThrowing : Bool := false
  deriving Repr, Inhabited

structure Record where
  name : String
  fields : List Param
  dtor : Option String := none
  /-- (method name and overload signature, mangled declaration), local entries only. -/
  virtuals : List (String × String) := []
  virtualDtor : Bool := false
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  records : List Record := []
  deriving Repr, Inhabited

end Theseus
