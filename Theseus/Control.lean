import Theseus.Operators

namespace Theseus

inductive Outcome where
  | normal (n : Int)
  | fault (f : Fault)
  deriving Repr

inductive Jump where
  | ret | brk | cont
  deriving BEq

/-- Suspended evaluations. The endCall and again markers delimit nonlocal jumps. -/
inductive Instr where
  | exec (s : Stmt)
  | eval (e : Expr)
  | push (v : Value)
  | drop
  | bind (i : Info) (x : Param)
  | bindOuter (i : Info) (x : Param)
  | choose (i : Info) (yes no : List Instr)
  | again (test : Expr) (body incr : Stmt)
  | jump (kind : Jump)
  | endCall (name : String) (result : Ty)
  | cast (i : Info) (kind : String)
  | unary (i : Info) (op : String) (post : Bool)
  | binary (i : Info) (op : String) (rightFirst : Bool)
  | invoke (i : Info) (name : String) (order : List Nat)
  | pack (n : Nat)
  | alloc (i : Info) (isArray hasInit : Bool)
  | heapObject (i : Info)
  | free (i : Info) (isArray : Bool)
  | leave
  | expire
  | field (i : Info) (name : String)
  | initField (i : Info) (p : Param)
  | construct (i : Info) (name : String) (order : List Nat)
  | register (dtor : String) (obj : Value)
  | destroy (name : String) (obj : Value)
  | endObject (obj : Value)
  | promote (i : Info)

inductive State where
  | live (code : List Instr) (values : List Value) (mem : Memory)
  | final (out : Outcome)

inductive Final : State → Outcome → Prop where
  | done : Final (.final o) o

def initial (p : Program) : State :=
  match p.funcs.find? (·.name == "main") with
  | some f => .live [.exec f.body, .endCall "main" .int] [] {}
  | none => .final (.fault (.unsupported "missing main"))

abbrev Code := List Instr
abbrev Stack := List Value

def invalid (msg : String) : State := .final (.fault (.unsupported msg))

def finish : Stack → State
  | [.num n] => .final (.normal n)
  | _ => invalid "main must return an integer"

def checked (i : Info) (result : Checked State) : State :=
  match result with
  | .error (.ub msg) => .final (.fault (.ub s!"{i.atLoc}: {msg}"))
  | .error (.unsupported msg) => invalid s!"{i.atLoc}: {msg}"
  | .ok s => s

def pop : Stack → Checked (Value × Stack)
  | [] => .error (.unsupported "empty operand stack")
  | v :: vs => .ok (v, vs)

def zero : Ty → Value
  | .ptr _ => .ptr .null
  | _ => .num 0

def bindParam (m : Memory) (x : Param) (v : Value) : Checked Memory := do
  match x.ty with
  | .array t size =>
    let .list vs := v | throw (.unsupported "expected array initializer")
    m.array x.id size vs (zero t) (some t)
  | .record _ => m.bind x.id true v
  | _ => m.bind x.id x.isRef v (some x.ty)

/-- Discard suspended work up to the delimiter, retaining every pending scope exit. -/
def unwind (j : Jump) : Code → Code
  | [] => []
  | .leave :: k => .leave :: unwind j k
  | .again t body incr :: k =>
    match j with
    | .ret => unwind j k
    | .brk => k
    | .cont => .again t body incr :: k
  | .endCall .. :: k => .leave :: k
  | _ :: k => unwind j k

def fallthrough (name : String) (result : Ty) (k : Code) (vs : Stack) (m : Memory) : State :=
  if name == "main" then .live (.leave :: k) (.num 0 :: vs) m
  else if result == .void then .live (.leave :: k) (.unit :: vs) m
  else .final (.fault (.ub s!"control reached end of {name}"))

def loopBody (t : Expr) (b inc : Stmt) : Code := [.exec b, .again t b inc]

def loopTest (t : Expr) (b inc : Stmt) : Code :=
  [.eval t, .choose t.info (loopBody t b inc) []]

def reversible (op : String) : Bool :=
  ["+", "-", "*", "/", "%", "&", "|", "^", "<", ">", "<=", ">=", "==", "!="].contains op

def applyUnary (i : Info) (op : String) (post : Bool) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, vs) ← pop vs
    let (m, v) ← unaryOp m i.ty op post v
    return .live k (v :: vs) m

def applyCast (i : Info) (kind : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, vs) ← pop vs
    if kind == "MaterializeTemporaryExpr" then
      match v with
      | .loc _ => return .live k (v :: vs) m
      | _ =>
        let (m, x) ← m.materialize i.ty v
        return .live k (x :: vs) m
    let x ← castValue m i.ty kind v
    return .live k (x :: vs) m

def declare (i : Info) (p : Param) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (x, vs) ← pop vs
    return .live k vs (← bindParam m p x)

/-- Initialization belongs to the enclosing scope and precedes destruction
    of argument temporaries at the end of the full-expression. -/
def declareOuter (i : Info) (p : Param) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    let tmp :: scopes := m.scopes | throw (.unsupported "missing initializer scope")
    let m ← bindParam { m with scopes } p v
    return .live k rest { m with scopes := tmp :: m.scopes }

def declareCode (p : Param) (e : Expr) : Code :=
  match e, p.ty, p.isRef with
  | .cast i "ExtendTemporary" x, _, true
  | .cleanup i x, .record _, false => [.eval x, .promote i, .bindOuter i p, .leave]
  | .cleanup i x, _, _ => [.eval x, .bindOuter i p, .leave]
  | _, _, _ => [.eval e, .bind e.info p]

def needsTempScope (p : Param) (e : Expr) : Bool :=
  match e, p.isRef with
  | .cast _ "ExtendTemporary" _, true | .cleanup .., _ => true
  | _, _ => false

def callCode (i : Info) (name : String) (args : List (Expr × Nat)) : Code :=
  args.map (fun a => .eval a.1) ++ [.invoke i name (args.map Prod.snd)]

def ctorCode (i : Info) (name : String) (args : List (Expr × Nat)) : Code :=
  args.map (fun a => .eval a.1) ++ [.construct i name (args.map Prod.snd)]

def isMethod (p : Program) (name : String) : Bool :=
  match p.funcs.find? (·.name == name) with
  | some {params := x :: _, ..} => x.id == "this"
  | _ => false

/-- Restore declaration order after evaluating an argument permutation. -/
def gather (order : List Nat) (vs : Stack) : Stack × Stack :=
  let args := order.zip (vs.take order.length).reverse
  ((List.range order.length).filterMap (fun i => args.lookup i), vs.drop order.length)

def enterFunction (p : Program) (name : String) (args : Stack) (k : Code)
    (vs : Stack) (m : Memory) : Checked State := do
  let some f := p.funcs.find? (·.name == name) | throw (.unsupported s!"missing function {name}")
  unless f.params.length == args.length do throw (.unsupported "wrong argument count")
  let m ← (f.params.zip args).foldlM (fun m (param, v) => bindParam m param v) m.enter
  return .live (.exec f.body :: .endCall name f.result :: k) vs m

def invoke (p : Program) (i : Info) (name : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  let (args, rest) := gather order vs
  checked i (enterFunction p name args k rest m)

def newCode (i : Info) (size init : Option Expr) : Code :=
  match i.ty, size, init with
  | .ptr (.record _), none, some init => [.eval init, .heapObject i]
  | _, _, _ =>
    (size.toList.map Instr.eval) ++ (init.toList.map Instr.eval) ++
      [.alloc i size.isSome init.isSome]

def heapObject (i : Info) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, rest) ← pop vs
    let (m, ptr) ← m.toHeap obj
    return .live k (ptr :: rest) m

def allocate (i : Info) (isArray hasInit : Bool) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .ptr ty := i.ty | throw (.unsupported "new must return pointer")
    let (init, vs) ← if hasInit then pop vs else pure (.list [], vs)
    let (size, vs) ← if isArray then pop vs else pure (.num 1, vs)
    let .num n := size | throw (.unsupported "invalid allocation size")
    if n < 0 then throw (.unsupported "throwing allocation")
    let xs := match init with | .list items => items | v => [v]
    let (m, ptr) ← m.alloc isArray n.toNat xs (if hasInit then zero ty else .uninit) (some ty)
    return .live k (ptr :: vs) m

def deallocate (i : Info) (isArray : Bool) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (ptr, vs) ← pop vs
    if !isArray then
      if let some (dtor, obj) ← m.deleting ptr then
        return .live (.destroy dtor obj :: k) (.unit :: vs) m
    return .live k (.unit :: vs) (← m.free isArray ptr)

def readVar (i : Info) (id : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do return .live k ((← m.lookup id) :: vs) m

def readField (i : Info) (id : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, vs) ← pop vs
    return .live k ((← m.member obj id) :: vs) m

def initializeField (i : Info) (field : Param) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, vs) ← pop vs
    let obj ← m.deref (← m.load (← m.lookup "this"))
    return .live k vs (← m.initField obj field v)

def constructObject (p : Program) (i : Info) (ctor : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .record name := i.ty | throw (.unsupported "constructor result type")
    let some r := p.records.find? (·.name == name) | throw (.unsupported "missing class definition")
    let (args, rest) := gather order vs
    let (m, obj) ← m.record r.fields (some i.ty)
    let next := Instr.register (r.dtor.getD "") obj :: k
    let fn := if ctor.startsWith "{}" then (ctor.drop 2).toString else ctor
    if fn.isEmpty then
      match args with
      | [] => return .live next rest m
      | [src] => return .live next rest (← m.copyRecord r.fields obj src)
      | _ => throw (.unsupported "implicit constructor arguments")
    if fn == "zero" then
      let m ← r.fields.foldlM (fun mem f => mem.initField obj f (zero f.ty)) m
      return .live next rest m
    enterFunction p fn ((← m.address obj) :: args) (.drop :: next) rest m

def cleanupCode (m : Memory) : Code :=
  m.actions.map (fun (name, obj) => .destroy name obj) ++ [.expire]

def destroyObject (p : Program) (name : String) (obj : Value) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  if name.isEmpty then .live (.endObject obj :: k) vs m
  else
    let action : Checked State := do
      let during ← m.beginDestruction obj
      enterFunction p name [← during.address obj] (.drop :: .endObject obj :: k) vs during
    match action with
    | .ok s => s
    | .error f => .final (.fault f)

def promoteObject (i : Info) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, _) ← pop vs
    return .live k vs (← m.promote obj)

end Theseus
