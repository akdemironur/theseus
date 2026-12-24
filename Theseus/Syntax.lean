namespace Theseus

/-- Internal call target for the checked failing arm of a system assert.
    This spelling is outside the supported C++ mangling grammar. -/
def assertionTarget := "builtin:assert:abort"

/-- Internal call target for modeled std::memcpy on LP64 little-endian storage.
    This spelling is outside the supported C++ mangling grammar. -/
def memcpyTarget := "builtin:std:memcpy"

inductive Ty where
  | uchar | int | uint | bool | long | ulong | void
  | float32 | float64
  | ptr (base : Ty)
  | array (base : Ty) (size : Nat)
  | record (name : String)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Flatten extents only for layout. Execution keeps each subarray distinct. -/
def Ty.arrayShape : Ty → Ty × Nat
  | .array inner n =>
    let (leaf, count) := inner.arrayShape
    (leaf, n * count)
  | ty => (ty, 1)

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
  deriving Repr, Inhabited, DecidableEq

/-- Both forms initialize aggregate elements in declaration order. They
    differ in the initialization of omissions and of reference elements. -/
inductive AggregateForm where
  | braces | parens
  deriving Repr, Inhabited, BEq, DecidableEq

inductive Expr where
  | lit (info : Info) (n : Int)
  | fpLit (info : Info) (spelling : String)
  | isConstant (info : Info)
  | var (info : Info) (id : String)
  | cast (info : Info) (kind : String) (e : Expr)
  | baseCast (info : Info) (path : List (String × Bool)) (e : Expr)
  | unary (info : Info) (op : String) (post : Bool) (e : Expr)
  | binary (info : Info) (op : String) (lhs rhs : Expr)
  | cond (info : Info) (test yes no : Expr)
  | call (info : Info) (name : String) (args : List Expr)
  | specialization (info : Info) (fn : String) (args : List Expr)
  | initList (info : Info) (items : List Expr)
  | arrayAt (info : Info) (base index : Expr)
  | recordArray (info : Info) (items : List Expr) (fill : Option Expr)
  /-- Direct lvalue-to-rvalue conversion of a named variant member. -/
  | unionRead (info : Info) (owner field : String)
  /-- Omission default-initializes. Empty parentheses or braces supply zero. -/
  | place (info : Info) (id : String) (init : Option Expr)
  | endInt (info : Info) (id : String)
  /-- Reuse the complete class slot before evaluating the constructor arguments. -/
  | placeClass (info : Info) (id name : String) (init : Expr)
  | endClass (info : Info) (id name : String)
  | newObj (info : Info) (size : Option Expr) (init : Option Expr)
  | deleteObj (info : Info) (isArray : Bool) (e : Expr)
  | member (info : Info) (base : Expr) (field : String)
  | aggregate (info : Info) (form : AggregateForm) (args : List Expr)
  | construct (info : Info) (name : String) (args : List Expr)
  /-- A materialization whose lifetime is extended by the enclosing declaration. -/
  | extended (info : Info) (e : Expr)
  | cleanup (info : Info) (e : Expr)
  | raise (info : Info) (value : Option Expr)
  deriving Repr, Inhabited

def Expr.info : Expr → Info
  | .lit i _ | .fpLit i _ | .isConstant i | .specialization i .. | .var i _
  | .cast i .. | .baseCast i .. | .unary i .. | .binary i ..
  | .cond i .. | .call i .. | .initList i _ | .arrayAt i .. | .recordArray i ..
  | .unionRead i .. | .place i .. | .endInt i _ | .newObj i .. | .deleteObj i ..
  | .placeClass i .. | .endClass i ..
  | .member i .. | .aggregate i .. | .construct i .. | .extended i _ | .cleanup i _ | .raise i _ => i

inductive Stmt where
  | skip
  | seq (items : List Stmt)
  | block (items : List Stmt)
  | decl (param : Param) (init : Expr)
  | uninit (i : Info) (param : Param)
  | arrayDecl (param : Param) (init : Expr)
  | unionDecl (i : Info) (p : Param) (fields : List Param) (init : Option (String × Expr))
  /-- A discarded built-in assignment with direct member syntax. -/
  | unionAssign (i : Info) (owner field : String) (rhs : Expr)
  | constDecl (param : Param) (init : Expr)
  | fieldInit (field : Param) (init : Expr)
  | fieldDefault (i : Info) (field : Param)
  | arrayCopy (i : Info) (field : Param) (source : Expr) (ctor : Option String)
  | eval (e : Expr)
  | ret (e : Option Expr)
  | branch (test : Expr) (yes no : Stmt)
  | loop (test : Expr) (body incr : Stmt) (testFirst : Bool)
  | arrayFor (param : Param) (arr : Expr) (body : Stmt)
  | publish (i : Info) (data result : String) (payload : Int) (release acquire : Bool)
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
  /-- Omitted aggregate fields and their expressions, indexed by form and prefix length.
      They run with the destination as receiver in the caller's full-expression. -/
  aggregateTails : List ((AggregateForm × Nat) × List (Param × Expr)) := []
  deriving Repr, Inhabited

structure Global where
  param : Param
  init : Expr
  dynamic : Bool
  deriving Repr, Inhabited

/-- One named interface and its importer. Identities are linked before
    evaluation. Ordered dynamic initialization follows the import edge. -/
structure ModuleLink where
  name : String
  exports : List String
  interfaceGlobals : List Global
  importerGlobals : List Global
  deriving Repr, Inhabited

structure Program where
  funcs : List Func
  records : List Record := []
  constantFns : List String := []
  moduleLink : Option ModuleLink := none
  deriving Repr, Inhabited

end Theseus
