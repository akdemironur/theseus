import Theseus.Control

namespace Theseus

/-- A handler binds the exception itself by reference, or initializes a fresh
    local with its value. A handler is active until its endCatch marker. -/
def catchException (ex : ExceptionObject) (param : Option Param) (body : Stmt)
    (k : Code) (saved : Stack) (m : Memory) : State :=
  let binding : Checked Memory := do
    let some x := param | return m.enter
    let v ← if x.isRef then pure ex.loc else m.load ex.loc
    bindParam m.enter x v
  match binding with
  | .error f => .final (.fault f)
  | .ok m => .live (.exec body :: .leave :: .endCatch ex :: k) saved m

def throwException (i : Info) (ty : Ty) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    if m.inConstant then throw (.unsupported "throw in constant evaluation")
    let (v, rest) ← pop vs
    let (m, obj) ← m.newException ty v
    return .live (.propagate ⟨ty, obj⟩ :: k) rest m

def currentException (k : Code) : Option ExceptionObject :=
  k.findSome? fun cmd => match cmd with
    | .endCatch ex => some ex
    | _ => none

def rethrow (k : Code) (vs : Stack) (m : Memory) : State :=
  match currentException k with
  | some ex => .live (.propagate ex :: k) vs m
  | none => .final (.terminated "rethrow without an active handler")

/-- An inner catch of a rethrow can finish while an outer handler of the
    same exception is still active. The last handler ends its lifetime. -/
def releaseException (ex : ExceptionObject) (k : Code) (m : Memory) : Memory :=
  if k.any (fun cmd => match cmd with
      | .endCatch other | .propagate other => ex.loc == other.loc
      | _ => false)
  then m else m.endException ex.loc

inductive UnwindTarget where
  | cleanup (code rest : Code)
  | handle (x : Option Param) (body : Stmt) (rest : Code) (saved : Stack)
  | stop (reason : String)

/-- Scan past unevaluated operands. Suspend the exception at each cleanup so
    user code (including a nested try) can execute with its own continuation.
    A pending register is the construction guard: the enclosing object has
    no destructor yet, but its completed subobjects already do. -/
def nextUnwind (ex : ExceptionObject) : Code → UnwindTarget
  | [] => .stop "no matching handler"
  | .barrier :: _ => .stop "exception escaped a non-throwing function"
  | .propagate _ :: _ => .stop "exception escaped cleanup during unwinding"
  | .handler hs saved :: k =>
    match hs.find? (fun (x, _) => x.all fun p => p.ty == ex.ty) with
    | some (x, body) => .handle x body k saved
    | none => nextUnwind ex k
  | .leave :: k | .endCall .. :: k => .cleanup [.leave] k
  | .endReceiver :: k => .cleanup [.endReceiver] k
  | .expire :: k => .cleanup [.expire] k
  | .register _ obj :: k | .destroyMembers obj :: k => .cleanup [.destroyMembers obj] k
  | .destroy d obj :: k => .cleanup [.destroy d obj] k
  | .endObject obj :: k => .cleanup [.endObject obj] k
  | .endCatch old :: k =>
    if old.loc == ex.loc then nextUnwind ex k else .cleanup [.endCatch old] k
  | _ :: k => nextUnwind ex k

theorem failed_constructor_cleanup (ex : ExceptionObject) (d : String) (obj : Value) (k : Code) :
    nextUnwind ex (.register d obj :: k) = .cleanup [.destroyMembers obj] k := rfl

theorem rethrow_identity (ex : ExceptionObject) (k : Code) (vs : Stack) (m : Memory) :
    rethrow (.endCatch ex :: k) vs m = .live (.propagate ex :: .endCatch ex :: k) vs m := rfl

end Theseus
