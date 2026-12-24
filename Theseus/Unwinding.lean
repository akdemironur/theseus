import Theseus.Control

/-! Throwing, locating a handler and leaving exception scopes. -/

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

/-- [except.throw]/3–5, [dcl.init]/17.6.1. A same-type prvalue has
    already initialized the exception object. No lexical cleanup may
    destroy it before the handler, even for a trivial destructor. -/
inductive ThrowValue (i : Info) (k : Code) (m : Memory) : Ty → Stack → State → Prop where
  | constant : m.inConstant = true →
      ThrowValue i k m ty vs (checked i (.error (.unsupported "throw in constant evaluation")))
  | empty : m.inConstant = false →
      ThrowValue i k m ty [] (checked i (.error (.unsupported "empty operand stack")))
  | scalar : m.inConstant = false → (∀ name, ty ≠ .record name) →
      m.newException ty v = .ok (out, obj) →
      ThrowValue i k m ty (v :: vs) (.live (.propagate ⟨ty, obj⟩ :: k) vs out)
  | failed : m.inConstant = false → (∀ name, ty ≠ .record name) →
      m.newException ty v = .error f →
      ThrowValue i k m ty (v :: vs) (checked i (.error f))
  | adopt : m.inConstant = false → Memory.Completed m obj t → t.block.ty = some (.record name) →
      ThrowValue i k m (.record name) (obj :: vs)
        (.live (.propagate ⟨.record name, obj⟩ :: k) vs (m.transfer t .exception))
  | invalid : m.inConstant = false →
      (∀ t, Memory.Completed m obj t → t.block.ty ≠ some (.record name)) →
      ThrowValue i k m (.record name) (obj :: vs)
        (checked i (.error (.unsupported "expected a completed exception result")))

def currentException (k : Code) : Option ExceptionObject :=
  k.findSome? fun cmd => match cmd with
    | .endCatch ex => some ex
    | _ => none

def rethrow (k : Code) (vs : Stack) (m : Memory) : State :=
  match currentException k with
  | some ex => .live (.propagate ex :: k) vs m
  | none => .final (.terminated "rethrow without an active handler")

/-- The same exception may be active in an outer handler while a nested
    handler finishes. Its identity, not just its type, determines retention. -/
inductive Held (ex : ExceptionObject) (k : Code) : Prop where
  | active : .endCatch other ∈ k → (ex.loc == other.loc) = true → Held ex k
  | pending : .propagate other ∈ k → (ex.loc == other.loc) = true → Held ex k

def exceptionDtor (m : Memory) (ex : ExceptionObject) : Option String := do
  let .loc a := ex.loc | none
  let some b ← m.blocks[a.block]? | none
  if b.storage = .exception then b.destructor else none

/-- [except.throw]/4. Remove the marker before executing the destructor.
    Even an empty name must run member cleanup and end the owner's lifetime. -/
inductive HandlerExit (ex : ExceptionObject) (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | retain : Held ex k → HandlerExit ex k vs m (.live k vs m)
  | scalar : ¬Held ex k → exceptionDtor m ex = none →
      HandlerExit ex k vs m (.live k vs (m.endException ex.loc))
  | destroy : ¬Held ex k → exceptionDtor m ex = some d →
      HandlerExit ex k vs m (.live (.destroy d ex.loc :: k) vs m)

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
  | .commitPlacement i x a :: k => .cleanup [.abortPlacement i x a] k
  | .finishClass i key :: k => .cleanup [.finishClass i key] k
  | .commitClass i key :: k | .retireClass i key :: k => .cleanup [.retireClass i key] k
  | .expire :: k => .cleanup [.expire] k
  | .register _ obj :: k | .destroyMembers obj :: k => .cleanup [.destroyMembers obj] k
  | .destroy d obj :: k => .cleanup [.destroy d obj] k
  | .endObject obj :: k => .cleanup [.endObject obj] k
  | .endCatch old :: k =>
    if old.loc == ex.loc then nextUnwind ex k else .cleanup [.endCatch old] k
  | _ :: k => nextUnwind ex k

/-- A handler in the destructor itself can intercept a second exception.
    A noexcept boundary retains the existing choice to unwind to it. -/
def SearchPast (ex : ExceptionObject) : Instr → Prop
  | .handler hs _ => ∀ h ∈ hs, ¬h.1.all (fun p => p.ty == ex.ty) = true
  | .barrier | .propagate _ => False
  | _ => True

/-- [except.throw], [except.terminate]/1–2. An exception escapes cleanup
    exactly when it reaches the suspended exception before any matching
    handler or non-throwing boundary. This search executes no cleanups. -/
inductive EscapesCleanup (ex : ExceptionObject) : Code → Prop where
  | pending : EscapesCleanup ex (.propagate old :: k)
  | past : SearchPast ex cmd → EscapesCleanup ex k → EscapesCleanup ex (cmd :: k)

/-- Apply only to a newly raised or rethrown exception, including the
    allocation failure path. Returning from a cleanup resumes an existing
    search. Ordinary evaluations and faults pass through unchanged. -/
inductive EscapingThrow : State → Prop where
  | active : EscapesCleanup ex k → EscapingThrow (.live (.propagate ex :: k) vs m)

inductive ExceptionEntry (s : State) : State → Prop where
  | stop : EscapingThrow s →
      ExceptionEntry s (.final (.terminated "exception escaped cleanup during unwinding"))
  | proceed : ¬EscapingThrow s → ExceptionEntry s s

end Theseus
