import Theseus.Scalar
import Theseus.Dispatch
import Theseus.MemberReentry
import Theseus.Replacement
import Theseus.Concurrency

namespace Theseus

inductive Outcome where
  | normal (n : Int)
  | fault (f : Fault)
  | terminated (reason : String)
  deriving Repr

inductive Jump where
  | ret | brk | cont
  deriving BEq

structure ExceptionObject where
  ty : Ty
  loc : Value

abbrev Handlers := List (Option Param × Stmt)

/-- A tree of unsequenced built-in operators over complete call evaluations.
    Leaves retain all conversions, arguments and calls to user functions. -/
inductive CallTree where
  | leaf (e : Expr)
  | fork (i : Info) (op : String) (left right : CallTree)

def CallTree.leaves : CallTree → List Expr
  | .leaf e => [e]
  | .fork _ _ l r => l.leaves ++ r.leaves

/-- A parent either invokes its function or applies the next conversion
    recorded in the typed argument. -/
inductive CallOp where
  | invoke (fn : String)
  | convert (kind : String)

/-- Each result slot is one occurrence in the original operator tree.
    A parent consumes its child's saved result from that same slot. -/
inductive CallStage where
  | start (slot : Nat) (e : Expr)
  | parent (slot : Nat) (i : Info) (op : CallOp)

abbrev CallResults := List (Nat × Value)

/-- Only a declaration or a syntactically direct assignment can start a
    variant lifetime. A declaration uses its reserved address. Assignment
    resolves the left operand after the right operand has returned. -/
inductive UnionTarget where
  | initial (a : Addr) (fields : List Param)
  | named (owner : String)

/-- Suspended evaluations. The endCall and again markers delimit nonlocal jumps. -/
inductive Instr where
  | exec (s : Stmt)
  | initModule (link : ModuleLink)
  | initUnit (items : List Global)
  | arrayAt (i : Info) (ty : Ty)
  | rangeBegin (i : Info) (p : Param) (body : Stmt)
  | rangeNext (i : Info) (p : Param) (body : Stmt) (arr : Value) (index remaining : Nat)
  | eval (e : Expr)
  | push (v : Value)
  | drop
  | bind (i : Info) (x : Param)
  | initLocal (i : Info) (x : Param) (a : Addr)
  | commitPlacement (i : Info) (x : String) (a : Addr)
  | abortPlacement (i : Info) (x : String) (a : Addr)
  | commitClass (i : Info) (key : ClassKey)
  | retireClass (i : Info) (key : ClassKey)
  | finishClass (i : Info) (key : ClassKey)
  | defaultField (i : Info) (obj : Option Value) (x : Param)
  | defaults (i : Info) (obj : Value) (fields : List (Param × Expr))
  | endReceiver
  | restoreConstant (i : Info) (x : Param) (outer : Memory)
  | bindOuter (i : Info) (x : Param)
  | choose (i : Info) (yes no : List Instr)
  | again (test : Expr) (body incr : Stmt)
  | jump (kind : Jump)
  | endCall (name : String) (result : Ty)
  | barrier
  | handler (handlers : Handlers) (saved : List Value)
  | throwValue (i : Info) (ty : Ty)
  | propagate (ex : ExceptionObject)
  | endCatch (ex : ExceptionObject)
  | baseCast (i : Info) (path : List (String × Bool))
  | cast (i : Info) (kind : String)
  | unary (i : Info) (op : String) (post : Bool)
  | binary (i : Info) (op : String) (rightFirst : Bool)
  | resumeScalar (c : Scalar.Context)
  | replayCalls (tree : CallTree) (order : List Nat)
  | commitUnion (i : Info) (target : UnionTarget) (field : Option String)
  | saveCall (tree : CallTree) (slot : Nat) (todo : List CallStage) (saved : CallResults)
  | invoke (i : Info) (name : String) (order : List Nat)
  | pack (n : Nat)
  | alloc (i : Info) (hasInit : Bool)
  | allocateArray (i : Info) (init : Option Expr)
  | publishArray (i : Info) (a : Addr)
  | heapObject (i : Info)
  | free (i : Info) (isArray : Bool)
  | leave
  | expire
  | field (i : Info) (name : String)
  | baseInit (x : Param) (e : Expr)
  | evalField (obj : Option Value) (p : Param) (e : Expr)
  | initField (i : Info) (obj : Option Value) (p : Param)
  | recordMember (i : Info) (obj : Option Value) (p : Param) (xs : List Expr) (fill : Option Expr)
  | scalarMember (i : Info) (obj : Option Value) (p : Param) (xs : List Expr)
  | buildRows (i : Info) (parent : Addr) (index remaining : Nat)
  | rowNext (i : Info) (parent : Addr) (index remaining : Nat) (items : List Expr) (fill : Option Expr)
  | copyRows (i : Info) (dst : Addr) (src : Value) (index remaining : Nat) (ctor : Option String)
  | storeItem (i : Info) (a : Addr)
  | fillTail (i : Info) (a : Addr) (start : Nat) (elem : Ty)
  | defaultArray (i : Info) (a : Addr)
  | copyBegin (i : Info) (p : Param) (ctor : Option String)
  | copyNext (i : Info) (dst : Addr) (src : Value) (index remaining : Nat) (ctor : Option String)
  | startRows (i : Info) (a : Addr) (n : Nat) (init : Option (List Expr × Option Expr))
  | startArray (i : Info) (dynamic : Bool) (items : List Expr) (fill : Option Expr)
  | arrayNext (i : Info) (arr : Value) (remaining : Nat) (items : List Expr) (fill : Option Expr)
  | attachElement (i : Info) (arr : Value)
  | construct (i : Info) (name : String) (order : List Nat)
  | valueConstruct (i : Info) (name : String)
  | register (dtor : String) (obj : Value)
  | destroy (name : String) (obj : Value)
  | destroyMembers (obj : Value)
  | endObject (obj : Value)
  | markExtension (i : Info)
  | commitReference (i : Info)
  | promote (i : Info)

inductive State where
  | live (code : List Instr) (values : List Value) (mem : Memory)
  | final (out : Outcome)

inductive Final : State → Outcome → Prop where
  | done : Final (.final o) o

def initial (p : Program) : State :=
  match p.funcs.find? (·.name == "main") with
  | some f =>
    let launch := [Instr.exec f.body, .endCall "main" .int]
    .live (p.moduleLink.toList.map Instr.initModule ++ launch) [] {}
  | none => .final (.fault (.unsupported "missing main"))

abbrev Code := List Instr
abbrev Stack := List Value

def staticInit (g : Global) : Instr :=
  .exec (.decl g.param (if g.dynamic then .lit g.init.info 0 else g.init))

def dynamicInit (g : Global) : Option Instr := do
  guard g.dynamic
  let i := { g.init.info with ty := g.param.ty, cat := Cat.lvalue }
  return .exec (.eval (.binary i "=" (.var i g.param.id) g.init))

def moduleCode (link : ModuleLink) : Code :=
  (link.interfaceGlobals ++ link.importerGlobals).map staticInit ++
    [.initUnit link.interfaceGlobals, .initUnit link.importerGlobals]

theorem module_init_order (link : ModuleLink) :
    (moduleCode link).drop (link.interfaceGlobals.length + link.importerGlobals.length) =
    [.initUnit link.interfaceGlobals, .initUnit link.importerGlobals] := by
  simp [moduleCode, List.map_append, List.drop_append]

def invalid (msg : String) : State := .final (.fault (.unsupported msg))

def finish : Stack → State
  | [.num n] => .final (.normal n)
  | _ => invalid "main must return an integer"

def checked (i : Info) (result : Checked State) : State :=
  match result with
  | .error (.ub msg) => .final (.fault (.ub s!"{i.atLoc}: {msg}"))
  | .error (.unsupported msg) => invalid s!"{i.atLoc}: {msg}"
  | .error (.assertion msg) => .final (.fault (.assertion s!"{i.atLoc}: {msg}"))
  | .ok s => s

def pop : Stack → Checked (Value × Stack)
  | [] => .error (.unsupported "empty operand stack")
  | v :: vs => .ok (v, vs)

def bindParam (m : Memory) (x : Param) (v : Value) : Checked Memory := do
  if x.isRef then return ← m.bind x.id true v
  match x.ty with
  | .array (.record _) _ | .array (.array ..) _ => m.bind x.id true v
  | .array t size =>
    let .list vs := v | throw (.unsupported "expected array initializer")
    m.array x.id size vs (zero t) (some t)
  | .record _ => m.bind x.id true v
  | _ => m.bind x.id false v (some x.ty)

/-- A complete local array requires a positive bound. Rows and records
    have separate construction plans. -/
def localScalarArray : Ty → Option (Ty × Nat)
  | .array t n => if Memory.scalarElement t && 0 < n then some (t, n) else none
  | _ => none

/-- [dcl.init]/7. No user code intervenes between the reservation
    and vacuous completion of a scalar or a row of scalar cells. -/
def uninitialized (i : Info) (x : Param) (k : Code) (vs : Stack) (m : Memory) : State :=
  if x.isRef then checked i (.error (.unsupported "missing reference initializer"))
  else if Memory.scalarElement x.ty then
    match m.reserveLocal x with
    | .error f => checked i (.error f)
    | .ok (mid, a) => .live (.initLocal i x a :: k) (.uninit :: vs) mid
  else
    match localScalarArray x.ty with
    | none => checked i (.error (.unsupported "expected scalar storage"))
    | some (t, n) =>
      match m.reserveLocalArray x.id t n with
      | .error f => checked i (.error f)
      | .ok (mid, a) => .live (.defaultArray i a :: k) vs mid

/-- Stop at the first scope exit and resume the jump only after cleanup.
    A throwing destructor can still transfer control to an enclosing handler
    and cancel the jump, including a pending return value. -/
def unwind (j : Jump) : Code → Code
  | [] => []
  | .leave :: k => .leave :: .jump j :: k
  | .endCatch e :: k => .endCatch e :: .jump j :: k
  | .rangeNext i x body arr index n :: k =>
    match j with
    | .ret => unwind j k
    | .brk => k
    | .cont => .rangeNext i x body arr index n :: k
  | .again t body incr :: k =>
    match j with
    | .ret => unwind j k
    | .brk => k
    | .cont => .again t body incr :: k
  | .endCall .. :: k => .leave :: k
  | _ :: k => unwind j k

theorem jump_preserves_handlers (j : Jump) (hs : Handlers) (saved : Stack) (k : Code) :
    unwind j (.leave :: .handler hs saved :: k) =
      .leave :: .jump j :: .handler hs saved :: k := rfl

def fallthrough (name : String) (result : Ty) (k : Code) (vs : Stack) (m : Memory) : State :=
  if name == "main" then .live (.leave :: k) (.num 0 :: vs) m
  else if result == .void then .live (.leave :: k) (.unit :: vs) m
  else .final (.fault (.ub s!"control reached end of {name}"))

def loopBody (t : Expr) (b inc : Stmt) : Code := [.exec b, .again t b inc]

def loopTest (t : Expr) (b inc : Stmt) : Code :=
  [.eval t, .choose t.info (loopBody t b inc) []]

def reversible (op : String) : Bool :=
  ["+", "-", "*", "/", "%", "&", "|", "^", "<", ">", "<=", ">=", "==", "!="].contains op

def callTree? : Expr → Option CallTree
  | .call i f args => some (.leaf (.call i f args))
  | .specialization i f args => some (.leaf (.specialization i f args))
  | .binary i op a b => do
    guard (reversible op)
    return .fork i op (← callTree? a) (← callTree? b)
  | _ => none

def scheduledCalls (tree : CallTree) (xs : List (Expr × Nat)) : Code :=
  xs.map (fun x => .eval x.1) ++ [.replayCalls tree (xs.map Prod.snd)]

def ordinaryCode (i : Info) (op : String) (a b : Expr) : Code :=
  match callTree? (.binary i op a b) with
  | some tree => scheduledCalls tree tree.leaves.zipIdx
  | none => [.eval a, .eval b, .binary i op false]

/-- Compute each pure operator once, in its original grouping, using the
    saved results. No argument or call is evaluated again. -/
def CallTree.replay : CallTree → Stack → Code
  | .leaf _, vals => [.push (vals.headD .uninit)]
  | .fork i op l r, vals =>
    l.replay vals ++ r.replay (vals.drop l.leaves.length) ++ [.binary i op false]

/-- The library contract uses the same live element locations as a built-in
    array. operator[] requires a valid index even when the glvalue is discarded. -/
def arrayElement (m : Memory) (arr : Value) (n : Nat) (index : Int) : Checked Value := do
  if index < 0 || index ≥ n then throw (.ub "std::array index out of bounds")
  m.deref (← m.offset (← m.address arr) index)

def arrayAt (i : Info) (ty : Ty) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .array _ n := ty | throw (.unsupported "expected a fixed-size array")
    let (.num index, rest) ← pop vs | throw (.unsupported "expected an integer subscript")
    let (arr, rest) ← pop rest
    return .live k ((← arrayElement m arr n index) :: rest) m

def rangeBegin (i : Info) (x : Param) (body : Stmt) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .array _ n := i.ty | throw (.unsupported "expected an array range")
    let (arr, rest) ← pop vs
    return .live (.rangeNext i x body arr 0 n :: k) rest m

def rangeItem (i : Info) (x : Param) (body : Stmt) (arr : Value) (index n : Nat)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .array _ size := i.ty | throw (.unsupported "expected an array range")
    let loc ← arrayElement m arr size index
    let v ← if x.isRef then pure loc else m.load loc
    let m ← bindParam m.enter x v
    return .live (.exec body :: .leave :: .rangeNext i x body arr (index+1) n :: k) vs m

def finishPublication (i : Info) (data result : String) (payload : Int) (out : MP.Outcome)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    match out with
    | .race => throw (.ub "data race on non-atomic payload")
    | .returned n =>
      let m ← m.write (← m.lookup data) (.num payload)
      let m ← m.write (← m.lookup result) (.num n)
      return .live k vs m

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

/-- A scalar constant result crosses the evaluation boundary. All other
    storage created during constant evaluation is private to that evaluation. -/
def restoreConstant (i : Info) (x : Param) (outer : Memory) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  checked i do
    let v ← m.load (← m.lookup x.id)
    match v with
    | .num _ | .fp .. => pure ()
    | _ => throw (.unsupported "non-scalar constant result")
    let leaked := (m.blocks.extract outer.blocks.size m.blocks.size).any fun block =>
      match block with
      | some {storage := .dynamic _, ..} => true
      | _ => false
    if leaked then throw (.unsupported "allocation survives constant evaluation")
    let outer ← bindParam outer x v
    let s :: scopes := outer.scopes | throw (.unsupported "missing constant scope")
    let s := {s with constants := x.id :: s.constants}
    return .live k vs {outer with scopes := s :: scopes}

def readFloat (i : Info) (decimal : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let v ← floatingLiteral i.ty decimal
    return .live k (v :: vs) m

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

/-- References bind after evaluation. An object declaration instead reserves
    a destination before entering its initializer. Built-in arrays carry
    their element loop in a separate instruction. -/
def referenceCode (x : Param) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  match e with
  | .cleanup i a =>
    .live (.eval a :: .commitReference i :: .bindOuter i x :: .leave :: k) vs m.enter
  | _ => .live (.eval e :: .bind e.info x :: k) vs m

def arrayType : Ty → Bool
  | .array .. => true
  | _ => false

def startLocal (x : Param) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  if x.isRef then referenceCode x e k vs m
  else if arrayType x.ty then .live (.exec (.arrayDecl x e) :: k) vs m
  else match e with
    | .cleanup i init =>
      match m.enter.reserveLocal x with
      | .error f => checked i (.error f)
      | .ok (m', a) =>
        .live (.eval init :: .initLocal i x a :: .push (.loc a) :: .promote i ::
          .bindOuter i {x with isRef := true} :: .leave :: k) vs m'
    | _ =>
      match m.reserveLocal x with
      | .error f => checked e.info (.error f)
      | .ok (m', a) => .live (.eval e :: .initLocal e.info x a :: k) vs m'

/-- A class initializer returns its already constructed result object. A
    scalar initializer supplies the value that starts the object's lifetime. -/
def finishLocal (i : Info) (x : Param) (a : Addr) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    if let .record _ := x.ty then
      unless v == .loc a && m.phaseAt a.block == some .live do
        throw (.unsupported "initializer did not construct the named result object")
      return .live k rest m
    return .live k rest (← m.initScalar a v)

def endIntCode (i : Info) (k : Code) (vs : Stack) : Checked (String × Memory × Addr) → State
  | .error f => checked i (.error f)
  | .ok (_, m, _) => .live k (.unit :: vs) m

def callCode (i : Info) (name : String) (args : List (Expr × Nat)) : Code :=
  args.map (fun a => .eval a.1) ++ [.invoke i name (args.map Prod.snd)]

def ctorCode (i : Info) (name : String) (args : List (Expr × Nat)) : Code :=
  if args.isEmpty && name == "zero" then [.valueConstruct i ""]
  else if args.isEmpty && name.startsWith "zero:" then [.valueConstruct i (name.drop 5).toString]
  else args.map (fun a => .eval a.1) ++ [.construct i name (args.map Prod.snd)]

def isVirtual (name : String) : Bool :=
  name.toList.take 8 == "virtual:".toList

def isMethod (p : Program) (name : String) : Bool :=
  isVirtual name || match p.funcs.find? (·.name == name) with
  | some {params := x :: _, ..} => x.id == "this"
  | _ => false

/-- Restore declaration order after evaluating an argument permutation. -/
def gather (order : List Nat) (vs : Stack) : Stack × Stack :=
  let args := order.zip (vs.take order.length).reverse
  ((List.range order.length).filterMap (fun i => args.lookup i), vs.drop order.length)

/-- Little-endian unsigned integer value of a sequence of byte values [b₀, b₁, ...]. -/
def leBytes : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leBytes bs

def readByte (m : Memory) (a : Addr) : Checked Nat := do
  let b ← m.element a
  unless b.ty == some .uchar do
    throw (.unsupported "std::memcpy source must point to unsigned char elements")
  let v ← m.load (.loc a)
  let .num n := v | throw (.unsupported "std::memcpy expected integer byte value")
  unless 0 ≤ n && n < 256 do throw (.unsupported "std::memcpy byte out of range")
  return n.toNat

def readBytes (m : Memory) (a : Addr) : Nat → Checked (List Nat)
  | 0 => pure []
  | n + 1 => do
    let first ← readByte m a
    let rest ← readBytes m ⟨a.block, a.index + 1⟩ n
    return first :: rest

def copyBytes (m : Memory) (dst src : Addr) : Nat → Checked Memory
  | 0 => pure m
  | n + 1 => do
    let byte ← readByte m src
    let db ← m.element dst
    unless db.ty == some .uchar do
      throw (.unsupported "std::memcpy destination type mismatch")
    m.modifiable (.loc dst)
    let m' ← m.write (.loc dst) (.num byte)
    copyBytes m' ⟨dst.block, dst.index + 1⟩ ⟨src.block, src.index + 1⟩ n

/-- Modeled C++20 std::memcpy on LP64 little-endian storage:
    - 8 bytes from unsigned char* into uint64_t (ulong)
    - 4 bytes from unsigned char* into uint32_t (uint)
    - n bytes between non-overlapping unsigned char* ranges
    - 0 bytes on valid pointers (C17 7.24.1/2). -/
def builtinMemcpy (args : Stack) (k : Code) (vs : Stack) (m : Memory) : Checked State := do
  if m.inConstant then
    throw (.unsupported "non-constexpr call in constant evaluation")
  let [.ptr dst, .ptr src, .num count] := args
    | throw (.unsupported "std::memcpy expects (void*, const void*, size_t)")
  if count < 0 then throw (.unsupported "negative std::memcpy size")
  let n := count.toNat
  if n == 0 then
    let _ ← m.offset (.ptr dst) 0
    let _ ← m.offset (.ptr src) 0
    return .live k (.ptr dst :: vs) m
  let dstBlock ← m.element dst
  match dstBlock.ty, n with
  | some .ulong, 8 =>
    m.modifiable (.loc dst)
    let bytes ← readBytes m src 8
    let m' ← m.write (.loc dst) (.num (leBytes bytes))
    return .live k (.ptr dst :: vs) m'
  | some .uint, 4 =>
    m.modifiable (.loc dst)
    let bytes ← readBytes m src 4
    let m' ← m.write (.loc dst) (.num (leBytes bytes))
    return .live k (.ptr dst :: vs) m'
  | some .uchar, _ =>
    if dst.block == src.block &&
        !(dst.index + n ≤ src.index || src.index + n ≤ dst.index) then
      throw (.ub "overlapping std::memcpy ranges")
    let m' ← copyBytes m dst src n
    return .live k (.ptr dst :: vs) m'
  | _, _ =>
    throw (.unsupported "unsupported std::memcpy types or size")

/-- Enter a declared function and open its call frame. Constructors and
    destructors also use this path, so it must never run a builtin inline. -/
def enterFunction (p : Program) (name : String) (args : Stack) (k : Code)
    (vs : Stack) (m : Memory) (setup : Code := []) : Checked State := do
  let some f := p.funcs.find? (·.name == name) |
    throw (if name == assertionTarget && args.isEmpty && !m.inConstant then
      .assertion "assertion failed" else .unsupported s!"missing function {name}")
  if m.inConstant && !p.constantFns.contains name then
    throw (.unsupported "non-constexpr call in constant evaluation")
  unless f.params.length == args.length do throw (.unsupported "wrong argument count")
  -- A non-static call requires its receiver even if the method body never
  -- reads a field. Merely taking the receiver's address does not.
  if let (param :: _, ptr :: _) := (f.params, args) then
    if param.id == "this" then
      let _ ← m.recordName ptr
  let m ← (f.params.zip args).foldlM (fun m (param, v) => bindParam m param v) m.enter
  let exit := if f.nonThrowing then Instr.barrier :: k else k
  return .live (setup ++ .exec f.body :: .endCall name f.result :: exit) vs m

/-- The nearest unfinished constructor or destructor for the same complete
    object determines the active class, even through calls to other helpers. -/
def dispatchPhase (m : Memory) (root : Value) (k : Code) : Value :=
  (k.findSome? fun cmd => do
    let v ← match cmd with
      | .register _ obj | .destroyMembers obj | .endObject obj => some obj
      | _ => none
    let whole ← (m.mostDerived v).toOption
    guard (whole == root)
    return v).getD root

def invoke (p : Program) (i : Info) (name : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  let (args, rest) := gather order vs
  checked i do
    if isMethod p name then
      let (ptr, _) ← pop args
      m.checkCall (dispatchPhase m (← m.mostDerived ptr) k)
    else if name == memcpyTarget && (p.funcs.find? (·.name == name)).isNone then
      return ← builtinMemcpy args k rest m
    enterFunction p name args k rest m

def invokeVirtual (p : Program) (i : Info) (name : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (args, rest) := gather order vs
    let (ptr, xs) ← pop args
    let obj ← m.deref ptr
    let phase := dispatchPhase m (← m.mostDerived obj) k
    m.checkCall phase
    let key ← virtualKey p (String.ofList (name.toList.drop 8))
    let (fn, receiver) ← resolveVirtual p m phase obj key
    enterFunction p fn ((← m.address receiver) :: xs) k rest m

def convertBase (p : Program) (i : Info) (path : List (String × Bool)) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match vs with
  | [] => checked i (.error (.unsupported "empty operand stack"))
  | v :: rest =>
    match m.baseCast path v with
    | .error f => checked i (.error f)
    | .ok target =>
      if (baseRequirements p m v path).all (activeBase m v) then .live k (target :: rest) m
      else checked i (.error (.ub "base conversion through an object outside its lifetime"))

def newObjectCode (i : Info) (init : Option Expr) : Code :=
  match i.ty, init with
  | .ptr (.record _), some e => [.eval e, .heapObject i]
  | _, _ => init.toList.map Instr.eval ++ [.alloc i init.isSome]

def heapObject (i : Info) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, rest) ← pop vs
    let (m, ptr) ← m.toHeap obj
    return .live k (ptr :: rest) m

def allocate (i : Info) (hasInit : Bool) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .ptr ty := i.ty | throw (.unsupported "new must return pointer")
    let (xs, vs) ← if hasInit then do
      let (v, rest) ← pop vs
      pure ([v], rest)
    else pure ([], vs)
    let (m, ptr) ← m.alloc false 1 xs .uninit (some ty)
    return .live k (ptr :: vs) m

def deallocate (p : Program) (i : Info) (isArray : Bool) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (ptr, vs) ← pop vs
    if isArray then
      if let some arr ← m.deletingArray ptr then
        return .live (.destroyMembers arr :: k) (.unit :: vs) (← m.beginDestruction arr)
    else
      if let some (dtor, obj) ← m.deleting (← deletionPointer p m ptr) then
        return .live (.destroy dtor obj :: k) (.unit :: vs) m
    return .live k (.unit :: vs) (← m.free isArray ptr)

def readVar (i : Info) (id : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do return .live k ((← m.lookup id) :: vs) m

def readField (i : Info) (id : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, vs) ← pop vs
    return .live k ((← m.member obj id) :: vs) m

def baseKind (x : Param) : Option Bool :=
  match x.ty with
  | .record name =>
    if x.id == "base:" ++ name then some false
    else if x.id == "virtual:" ++ name then some true else none
  | _ => none

def setupField (x : Param) (e : Expr) : Instr :=
  if (baseKind x).isSome then .baseInit x e else .evalField none x e

/-- A virtual base initializer in an intermediate constructor is skipped
    altogether, including all side effects in its argument expressions. -/
def initializeBase (x : Param) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked e.info do
    let owner ← m.deref (← m.load (← m.lookup "this"))
    if baseKind x == some true && (← m.isBaseSubobject owner) then return .live k vs m
    return .live (.evalField (some owner) x e :: k) vs m

/-- Array initialization targets storage that already belongs to the owner.
    Other initializers deliver one value or completed class object. -/
def fieldCode (i : Info) (dest : Option Value) (field : Param) (e : Expr) (k : Code) : Code :=
  match e with
  | .recordArray _ xs fill => .recordMember i dest field xs fill :: k
  | .initList _ xs => .scalarMember i dest field xs :: k
  | _ => .eval e :: .initField i dest field :: k

def fieldOwner (m : Memory) : Option Value → Checked Value
  | some obj => pure obj
  | none => do m.deref (← m.load (← m.lookup "this"))

/-- Start an omitted scalar member's lifetime in declaration order. -/
def defaultField (i : Info) (dest : Option Value) (field : Param)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let .loc a ← m.member (← fieldOwner m dest) field.id
      | throw (.unsupported "expected default member destination")
    return .live k vs (← m.defaultMember a field.ty)

def startField (i : Info) (dest : Option Value) (field : Param) (e : Expr) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  checked i do
    let m ← match e with
      | .initList .. | .recordArray .. => do
        let a ← m.arrayMember (← fieldOwner m dest) field
        m.beginArray a field.ty
      | _ => pure m
    return .live (fieldCode i dest field e k) vs m

/-- A mem-initializer is a full-expression. Transfer ownership of its result
    before destroying argument temporaries, even for an elided construction. -/
def evalField (dest : Option Value) (field : Param) (e : Expr) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match e with
  | .cleanup i a => startField i dest field a (.leave :: k) vs m.enter
  | _ => startField e.info dest field e k vs m

def initializeField (i : Info) (dest : Option Value) (field : Param) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, vs) ← pop vs
    return .live k vs (← m.initField (← fieldOwner m dest) field v)

def memberDestination (m : Memory) (dest : Option Value) (field : Param)
    (count : Nat) (records : Bool) : Checked (Addr × Ty × Nat) := do
  let .array ty n := field.ty | throw (.unsupported "expected array field")
  let nested := match ty with | .record _ | .array .. => true | _ => false
  unless count ≤ n && records == nested do
    throw (.unsupported "inconsistent member array initializer")
  let a ← m.arrayMember (← fieldOwner m dest) field
  return (a, ty, n)

/-- [dcl.init.aggr] Each element's initialization is sequenced before the
    next. The sparse suffix update happens only after the last expression. -/
def scalarItems (i : Info) (a : Addr) (ty : Ty) : Nat → List Expr → Code → Code
  | n, [], k => .fillTail i a n ty :: k
  | n, x :: xs, k => .eval x :: .storeItem x.info {a with index := n} ::
      scalarItems i a ty (n+1) xs k

/-- The name and the initializing loop use the same storage. For a scalar
    array no cell is live yet. Rows and class arrays start with an empty
    completion prefix and are bound to their reserved block. -/
def scalarReservation (m : Memory) (x : Param) : Checked (Memory × Addr) :=
  match localScalarArray x.ty with
  | some (t, n) => m.reserveLocalArray x.id t n
  | none => .error (.unsupported "expected a local array of scalars")

def aggregateReservation (p : Program) (m : Memory) (x : Param) (t : Ty) (n : Nat) :
    Checked (Memory × Addr) := do
  let (m, arr) ← m.reserveArray t n false p.records
  let .loc a := arr | throw (.unsupported "missing local array")
  return (← m.bind x.id true arr, a)

/-- An array of rows needs a structural pass before any initializer.
    Vacuous default initialization of scalar rows performs no stores. -/
def routeArray (loc i : Info) (t : Ty) (n : Nat) (a : Addr)
    (xs : List Expr) (fill : Option Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  if arrayType t then
    if xs.isEmpty && fill.isNone then
      match t.arrayShape.1 with
      | .record _ => checked loc (.error (.unsupported "missing class initializer"))
      | _ => .live (.startRows i a n none :: k) vs m
    else
      match m.beginArray a (.array t n) with
      | .error f => checked loc (.error f)
      | .ok m' => .live (.startRows i a n (some (xs, fill)) :: k) vs m'
  else .live (.arrayNext i (.loc a) n xs fill :: k) vs m

def prepareArray (p : Program) (x : Param) (loc : Info) (t : Ty) (n : Nat)
    (k : Code) (vs : Stack) (m : Memory) : Expr → State
  | .initList i xs =>
    if xs.length > n then checked loc (.error (.unsupported "excess local array initializers"))
    else match scalarReservation m x with
    | .error f => checked loc (.error f)
    | .ok (m', a) => .live (scalarItems i a t 0 xs (.push (.loc a) :: k)) vs m'
  | .recordArray i xs fill =>
    if xs.length > n then checked loc (.error (.unsupported "excess local array initializers"))
    else match aggregateReservation p m x t n with
    | .error f => checked loc (.error f)
    | .ok (m', a) => routeArray loc i t n a xs fill k vs m'
  | _ => checked loc (.error (.unsupported "expected local array initializers"))

def localArray (p : Program) (x : Param) (loc : Info) (init : Expr)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  match x.ty with
  | .array t n =>
    if !x.isRef && n > 0 && init.info.ty == x.ty then
      prepareArray p x loc t n k vs m init
    else checked loc (.error (.unsupported "invalid local array initializer"))
  | _ => checked loc (.error (.unsupported "expected array declaration"))

/-- [basic.scope.pdecl], [dcl.init]/17.5 and [dcl.init.aggr]. Bind the
    array before evaluating any clause. An initializer scope transfers
    the result to the enclosing scope before destroying temporaries. -/
def declareArray (p : Program) (x : Param) (e : Expr) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match e with
  | .cleanup i init => localArray p x i init
      (.promote i :: .bindOuter i { x with isRef := true } :: .leave :: k) vs m.enter
  | _ => localArray p x e.info e (.drop :: k) vs m

def storeItem (i : Info) (a : Addr) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    return .live k rest (← m.initItem a v)

def finishTail (i : Info) (a : Addr) (n : Nat) (v : Value)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.fillScalarTail a n v with
  | .error f => checked i (.error f)
  | .ok out => .live k vs out

/-- Build the array tree before any user initializer, including when
    default initialization of scalar elements performs no stores. -/
def rowSetup (i : Info) (obj : Value) (fields : List Param) (m : Memory) : Checked Code := do
  let mut code := []
  for field in fields do
    if !field.isRef then
      if let .array (.array ..) n := field.ty then
        code := Instr.buildRows i (← m.arrayMember obj field) 0 n :: code
  return code.reverse

def buildRow (i : Info) (parent : Addr) (j : Nat) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (m, child, ty) ← m.addRow parent j
    if let .array (.array ..) n := ty then
      return .live (.buildRows i child 0 n :: k) vs m
    return .live k vs m

def arrayItems (i : Info) (a : Addr) (ty : Ty) (n : Nat)
    (xs : List Expr) (fill : Option Expr) (k : Code) : Code :=
  match ty with
  | .array .. => .rowNext i a 0 n xs fill :: k
  | _ => .arrayNext i (.loc a) n xs fill :: .drop :: k

/-- Each row consumes one explicit initializer or reevaluates the filler.
    The row's own bounds control its sparse suffix or class construction. -/
def initRow (i : Info) (a : Addr) (j : Nat) (xs : List Expr) (fill : Option Expr)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let some e := xs.head? <|> fill | throw (.unsupported "missing row initializer")
    let (row, ty, n) ← m.rowAt a j
    unless e.info.ty == .array ty n do throw (.unsupported "row initializer type mismatch")
    match e with
    | .initList _ items =>
      if items.length > n then throw (.unsupported "excess row initializers")
      return .live (scalarItems e.info row ty 0 items k) vs m
    | .recordArray info items rest =>
      if items.length > n then throw (.unsupported "excess row initializers")
      return .live (arrayItems info row ty n items rest k) vs m
    | _ => throw (.unsupported "expected an array initializer for a row")

def copyLoop (i : Info) (dst : Addr) (src : Value) (ty : Ty) (n : Nat)
    (ctor : Option String) : Instr :=
  match ty with
  | .array .. => .copyRows i dst src 0 n ctor
  | _ => .copyNext i dst src 0 n ctor

/-- [class.copy.ctor] Evaluate the source array only once, even if the
    element constructor has side effects on later source elements. -/
def copyBegin (i : Info) (field : Param) (ctor : Option String)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (source, rest) ← pop vs
    let .array ty n := field.ty | throw (.unsupported "expected array copy destination")
    let dst ← m.arrayMember (← fieldOwner m none) field
    let classLeaf := match i.ty with | .record _ => true | _ => false
    unless ty.arrayShape.1 == i.ty && classLeaf == ctor.isSome do
      throw (.unsupported "inconsistent array copy element type")
    let ptr ← m.address source
    return .live (copyLoop i dst ptr ty n ctor :: k) rest (← m.beginArray dst field.ty)

def copySource (m : Memory) (src : Value) (index : Nat) : Checked Value := do
  m.deref (← m.offset src index)

def copyRow (i : Info) (dst : Addr) (src : Value) (j : Nat) (ctor : Option String)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (row, ty, n) ← m.rowAt dst j
    let ptr ← m.address (← copySource m src j)
    return .live (copyLoop i row ptr ty n ctor :: k) vs m

def copyScalar (i : Info) (dst : Addr) (src : Value) (index : Nat)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let v ← m.load (← copySource m src index)
    return .live k vs (← m.initItem {dst with index} v)

def copyClass (i : Info) (dst : Addr) (src : Value) (index : Nat) (ctor : String)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let arg ← copySource m src index
    return .live (.construct i ctor [0] :: .attachElement i (.loc dst) :: k) (arg :: vs) m

/-- Check the shape and reserve one identity. A dynamic length has
    already passed the language-level check in [expr.new]/9. -/
def reserveComposite (p : Program) (i : Info) (dynamic : Bool) (xs : List Expr)
    (vs : Stack) (m : Memory) : Checked (Memory × Addr × Ty × Nat × Stack) := do
  let .array ty n := i.ty | throw (.unsupported "expected an array type")
  let (size, rest) ← if dynamic then pop vs else pure (.num n, vs)
  let .num length := size | throw (.unsupported "expected an array bound")
  if length < xs.length then throw (.unsupported "throwing array allocation")
  let (m, arr) ← m.reserveArray ty length.toNat dynamic p.records
  let .loc a := arr | throw (.unsupported "missing array destination")
  return (m, a, ty, length.toNat, rest)

/-- An empty array has no rows to build or elements to initialize.
    Keep the completion step, which checks the prefix and releases
    dynamic storage from the lexical cleanup stack. -/
def startArray (i : Info) (xs : List Expr) (fill : Option Expr) (k : Code) :
    Checked (Memory × Addr × Ty × Nat × Stack) → State
  | .error f => checked i (.error f)
  | .ok (m, a, _, 0, vs) => .live (.arrayNext i (.loc a) 0 [] none :: k) vs m
  | .ok (m, a, t, n+1, vs) => routeArray i i t (n+1) a xs fill k vs m

def finishArray (i : Info) (arr : Value) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (m, v) ← m.finishArray arr
    return .live k (v :: vs) m

def attachElement (i : Info) (arr : Value) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    return .live k rest (← m.attachElement arr v)

/-- These wrappers preserve a class prvalue's result object. Look through
    them for the destination only. They remain on the actual continuation.
    Materializing an independent temporary ends this search. -/
def constructionSite : Code → Code
  | .cast _ "CXXBindTemporaryExpr" :: k
  | .cast ⟨.record _, .prvalue, _⟩ "NoOp" :: k
  | .binary ⟨.record _, .prvalue, _⟩ "," false :: k => constructionSite k
  | k => k

theorem bound_result_site (i : Info) (k : Code) :
    constructionSite (.cast i "CXXBindTemporaryExpr" :: k) = constructionSite k := by
  simp [constructionSite]

/-- Local and class-member initializers consume a previously reserved
    destination. A temporary or a reference initializer needs a fresh one. -/
def recordDestination (m : Memory) : Code → Checked (Option Addr)
  | .initLocal _ ⟨_, .record _, false⟩ a :: _ => .ok (some a)
  | .initField _ obj x :: _ => do
    if x.isRef then return none
    if let .record _ := x.ty then
      let .loc a ← m.member (← fieldOwner m obj) x.id
        | throw (.unsupported "missing class member destination")
      return some a
    return none
  | _ => .ok none

def arrayDestination : Code → Option Value
  | .attachElement _ a :: _ => some a
  | _ => none

def baseDestination : Code → Option Value
  | .initField _ obj x :: _ => if (baseKind x).isSome then obj else none
  | _ => none

/-- Only a destination edge propagates zero-initialization. A constructor's
    local declarations and argument temporaries start independently. -/
def inheritedZero (m : Memory) : Code → Checked Bool
  | .attachElement _ arr :: _ => m.preZeroed arr
  | .initField _ obj x :: _ => do
    if x.isRef then return false
    m.preZeroed (← fieldOwner m obj)
  | _ => .ok false

theorem zero_array_destination (m : Memory) (i : Info) (arr : Value) (k : Code) :
    inheritedZero m (.attachElement i arr :: k) = m.preZeroed arr := rfl

theorem zero_reference_independent (m : Memory) (i : Info) (owner : Option Value)
    (x : Param) (k : Code) (ref : x.isRef = true) :
    inheritedZero m (.initField i owner x :: k) = .ok false := by
  simp [inheritedZero, ref]
  rfl

/-- Clang need not emit a body for trivial default construction. Supply
    only its class subobjects. The scalar storage already has its correct
    initial contents. An array bound never expands into a list of calls. -/
def trivialClassInit (i : Info) : Ty → Option Expr
  | .record name => some (.construct {i with ty := .record name} "" [])
  | .array t n => do
    let each ← trivialClassInit i t
    return .recordArray {i with ty := .array t n} [] (some each)
  | _ => none

def trivialFields (i : Info) (obj : Value) (fields : List Param) : Code :=
  fields.filterMap fun f => do
    guard (!f.isRef)
    match trivialClassInit i f.ty with
    | some e => return .evalField (some obj) f e
    | none => return .defaultField i (some obj) f

theorem trivialFields_bound (i : Info) (obj : Value) (fields : List Param) :
    (trivialFields i obj fields).length ≤ fields.length := by
  exact List.length_filterMap_le _ _

/-- The constructor body is shared by fresh and replacement construction.
    Its continuation determines how the completed object is published. -/
def constructorBody (p : Program) (i : Info) (ctor : String) (r : Record) (obj : Value)
    (args rest : Stack) (next : Code) (m : Memory) : Checked State := do
    let setup ← rowSetup i obj r.fields m
    let fn := match ctor.toList with
      | '{' :: '}' :: cs => String.ofList cs
      | _ => ctor
    if fn.isEmpty then
      match args with
      | [] => return .live (setup ++ trivialFields i obj r.fields ++ next) rest m
      | [src] => return .live next rest (← m.copyRecord r.fields obj src)
      | _ => throw (.unsupported "implicit constructor arguments")
    enterFunction p fn ((← m.address obj) :: args) (.drop :: next) rest m setup

/-- A sole direct constructor return has three scopes to leave: the
    return expression, the body block and the call's parameter scope. -/
def directResult? : Code → Option (String × Code)
  | .leave :: .jump .ret :: .leave :: .endCall _ (.record name) :: k => some (name, k)
  | _ => none

def scalarMember (x : Param) : Bool :=
  match x.ty with
  | .record _ | .array .. | .void => false
  | _ => !x.isRef

/-- Transfer the reserved result object, leaving its name in the caller.
    While its constructor runs it has one owner, the return expression.
    On success the register instruction schedules its cleanup, then each
    promotion moves that responsibility one scope towards the caller.
    The original barrier remains around all callee cleanup. -/
def returnStorage (m : Memory) (k : Code) : Checked (Memory × Option Addr) := do
  let expr :: body :: params :: caller :: rest := m.scopes
    | throw (.unsupported "missing return scopes")
  let tail := match k with | .barrier :: tail => tail | _ => k
  match constructionSite tail with
  | .initLocal _ ⟨_, .record _, false⟩ a :: _ =>
    unless caller.owned.contains a.block do throw (.unsupported "caller does not own return slot")
    let inner := { expr with owned := a.block :: expr.owned }
    let outer := { caller with owned := caller.owned.erase a.block }
    return ({m with scopes := inner :: body :: params :: outer :: rest}, some a)
  | .cast _ "MaterializeTemporaryExpr" :: _ | .leave :: .drop :: _ | .drop :: _ =>
    return (m, none)
  | _ => throw (.unsupported "unsupported class return destination")

/-- The named site keeps all unrelated scopes and bindings. A successful
    handoff transfers only the reserved slot and schedules no cleanup yet. -/
theorem returnStorage_named (m : Memory) (expr body params caller : Scope)
    (rest : List Scope) (i : Info) (x name : String) (a : Addr) (k : Code)
    (scopes : m.scopes = expr :: body :: params :: caller :: rest)
    (owned : a.block ∈ caller.owned) :
    returnStorage m (.initLocal i ⟨x, .record name, false⟩ a :: k) =
      .ok ({m with scopes := {expr with owned := a.block :: expr.owned} :: body ::
        params :: {caller with owned := caller.owned.erase a.block} :: rest}, some a) := by
  simp [returnStorage, scopes, constructionSite, owned, pure, Except.pure]

def returnObject (p : Program) (i : Info) (ctor : String) (r : Record)
    (args rest : Stack) (k : Code) (m : Memory) (valueInit : Bool) : Checked State := do
  let some (name, tail) := directResult? k | throw (.unsupported "missing return continuation")
  unless r.name == name && r.fields.all scalarMember && r.dtor.isNone do
    throw (.unsupported "expected a flat trivial class result")
  let (m, slot) ← returnStorage m tail
  let (m, obj) ← m.beginRecord r.fields (some i.ty) p.records none none valueInit slot
  let next := Instr.register "" obj :: .promote i :: .leave :: .promote i :: .leave ::
    .promote i :: .leave :: tail
  constructorBody p i ctor r obj args rest next m

def constructObject (p : Program) (i : Info) (ctor : String) (order : List Nat)
    (k : Code) (vs : Stack) (m : Memory) (valueInit : Bool := false) : State :=
  checked i do
    let .record name := i.ty | throw (.unsupported "constructor result type")
    let some r := p.records.find? (·.name == name) | throw (.unsupported "missing class definition")
    let (args, rest) := gather order vs
    if (directResult? k).isSome && r.fields.any scalarMember then
      return ← returnObject p i ctor r args rest k m valueInit
    let site := constructionSite k
    let pre := valueInit || (← inheritedZero m site)
    let (m, obj) ← m.beginRecord r.fields (some i.ty) p.records (arrayDestination site) (baseDestination site) pre (← recordDestination m site)
    constructorBody p i ctor r obj args rest (.register (r.dtor.getD "") obj :: k) m

/-- [intro.execution]/3.5. A default member initializer used in an
    aggregate shares the caller's full-expression. Shadow only the receiver,
    without introducing a new boundary for destruction of temporaries. -/
def aggregateDefaults (i : Info) (obj : Value) (fields : List (Param × Expr))
    (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let m ← m.bind "this" false (← m.address obj) (some (.ptr i.ty))
    let code := fields.map fun (f, e) => Instr.evalField (some obj) f e
    return .live (code ++ .endReceiver :: k) vs m

def cleanupCode (m : Memory) : Code :=
  m.actions.map (fun (name, obj) => .destroy name obj) ++ [.expire]

def destroyObject (p : Program) (name : String) (obj : Value) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  if name.isEmpty then
    match m.implicitDestruction obj with
    | .ok during => .live (.destroyMembers obj :: k) vs during
    | .error f => .final (.fault f)
  else
    let action : Checked State := do
      let during ← m.beginDestruction obj
      let tail := if p.funcs.any (fun f => f.name == name && f.nonThrowing)
        then Instr.barrier :: k else k
      enterFunction p name [← during.address obj] (.drop :: .destroyMembers obj :: tail) vs during
    match action with
    | .ok s => s
    | .error f => .final (.fault f)

def memberCode (obj : Value) (m : Memory) : Code :=
  (m.memberActions obj).map (fun (d, sub) => .destroy d sub) ++ [.endObject obj]

def promoteObject (i : Info) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, _) ← pop vs
    return .live k vs (← m.promote obj)

end Theseus
