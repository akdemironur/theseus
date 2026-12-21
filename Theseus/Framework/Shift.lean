import Theseus.Framework.Transport

/-! Field relocation for single-receiver methods. The native definition
    and the record at the destination are independent inputs. Eligibility
    excludes calls, new binders, other receivers and unhandled constructs.
    Checking a body is one premise of transport. It does not prove a step. -/
namespace Theseus.Framework.Transport

structure Shift where
  owner : String
  old : String
  new : String

namespace Shift
variable (d : Shift)

def field (id : String) : String :=
  if id = d.old then d.new else if id = d.new then d.old else id

theorem cancel (id : String) : d.field (d.field id) = id := by
  by_cases a : id = d.old
  · subst id
    by_cases b : d.new = d.old <;> simp [field,b]
  by_cases b : id = d.new
  · subst id
    simp [field,a]
  simp [field,a,b]

theorem injective : Function.Injective d.field :=
  Function.LeftInverse.injective (d.cancel)

def expr : Expr → Expr
  | .cast i c x => .cast i c (expr x)
  | .unary i op post x => .unary i op post (expr x)
  | .binary i op x y => .binary i op (expr x) (expr y)
  | .member i x id => .member i (expr x) (d.field id)
  | .deleteObj i array x => .deleteObj i array (expr x)
  | x => x

mutual
def stmt : Stmt → Stmt
  | .block ss => .block (stmts ss)
  | .seq ss => .seq (stmts ss)
  | .eval e => .eval (d.expr e)
  | .branch c yes no => .branch (d.expr c) (stmt yes) (stmt no)
  | .ret e => .ret (e.map d.expr)
  | s => s
def stmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => stmt s :: stmts ss
end

mutual
def instr : Instr → Instr
  | .exec s => .exec (d.stmt s)
  | .eval e => .eval (d.expr e)
  | .field i id => .field i (d.field id)
  | .choose i yes no => .choose i (code yes) (code no)
  | i => i
def code : Code → Code
  | [] => []
  | i :: is => instr i :: code is
end

def action : Action := ⟨d.owner,d.field,d.injective,d.instr⟩

theorem mapCode (is : Code) : is.map d.instr = d.code is := by
  induction is <;> simp_all [code]

theorem mapExec (ss : List Stmt) :
    (ss.map Instr.exec).map d.instr = (d.stmts ss).map Instr.exec := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [List.map_cons,stmts,instr,ih]

def admitted : Expr → Bool
  | .lit .. => true
  | .member _ (.unary _ "*" false (.cast _ "LValueToRValue" (.var _ "this"))) id =>
    id == d.old
  | .cast _ "LValueToRValue" e | .deleteObj _ false e => admitted e
  | .binary _ op x y => (op == "==" || op == "+" || op == "=") && admitted x && admitted y
  | _ => false

mutual
def supports : Stmt → Bool
  | .skip | .ret none => true
  | .seq ss | .block ss => supported ss
  | .eval e | .ret (some e) => d.admitted e
  | .branch e s t => d.admitted e && supports s && supports t
  | _ => false
def supported : List Stmt → Bool
  | [] => true
  | s :: ss => supports s && supported ss
end

/-- A source-selected function must really occupy both declared positions.
    The two reads include the complete set of same-key competitors.
    The selected receiver field must occupy the entire one-field layout. -/
structure Checked (s : Shift) (p q : Program) (m : Method)
    (fromRecord fromFn toRecord toFn : Nat) : Prop extends Realization s.action p q m where
  sourceDecl : p.funcs[fromFn]? = some (m.fn s.action m.body)
  targetDecl : q.funcs[toFn]? = some (m.fn s.action m.mapped)
  sourceRecord : p.records[fromRecord]? = some m.layout
  targetRecord : q.records[toRecord]? = some (s.action.layout m.layout)
  only : ∃ t, m.layout.fields = [⟨s.old,t,false⟩]
  plain : m.layout.virtuals = [] ∧ m.layout.virtualDtor = false ∧ m.layout.aggregateTails = []
  allowed : s.supports m.body = true

end Shift
end Theseus.Framework.Transport
