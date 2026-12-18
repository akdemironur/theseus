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

private def exceptionResult (m : Memory) (obj : Value) (name : String) : Option Memory.ResultSlot := do
  let t ← m.completed? obj
  let some (.record actual) := t.block.ty | none
  if name = actual then some t else none

private theorem result_iff :
    exceptionResult m obj name = some t ↔ Memory.Completed m obj t ∧ t.block.ty = some (.record name) := by
  constructor
  · intro h
    cases hc : m.completed? obj <;> simp [exceptionResult, hc] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨Memory.completed_iff.mp hc, by congr 1 <;> grind⟩
  · rintro ⟨c, ty⟩
    simp [exceptionResult, Memory.completed_iff.mpr c, ty]

def throwException (i : Info) (ty : Ty) (k : Code) (vs : Stack) (m : Memory) : State :=
  if m.inConstant then checked i (.error (.unsupported "throw in constant evaluation"))
  else match vs with
  | [] => checked i (.error (.unsupported "empty operand stack"))
  | v :: rest =>
    if let .record name := ty then
      match exceptionResult m v name with
      | some t => .live (.propagate ⟨ty, v⟩ :: k) rest (m.transfer t .exception)
      | none => checked i (.error (.unsupported "expected a completed exception result"))
    else match m.newException ty v with
      | .ok (out, obj) => .live (.propagate ⟨ty, obj⟩ :: k) rest out
      | .error f => checked i (.error f)

theorem throwValue_iff : ThrowValue i k m ty vs s ↔ throwException i ty k vs m = s := by
  constructor
  · intro h
    cases h with
    | constant hc => simp [throwException, hc]
    | empty hc => simp [throwException, hc]
    | scalar hc nonclass h | failed hc nonclass h =>
      simp [throwException, hc, h]
    | adopt hc ht ht' => simp [throwException, hc, result_iff.mpr ⟨ht, ht'⟩]
    | @invalid obj name vs hc bad =>
      have hn : exceptionResult m obj name = none := by
        cases h : exceptionResult m obj name with
        | none => rfl
        | some t => exact (bad t (result_iff.mp h).1 (result_iff.mp h).2).elim
      simp [throwException, hc, hn]
  · rintro rfl
    unfold throwException
    cases hc : m.inConstant <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    case true => exact .constant hc
    cases vs with
    | nil => exact .empty hc
    | cons v vs =>
      simp only
      split
      · rename_i name
        cases h : exceptionResult m v name with
        | none =>
          refine .invalid hc ?_
          intro t ht ht'
          simpa [h] using result_iff.mpr ⟨ht, ht'⟩
        | some t => exact .adopt hc (result_iff.mp h).1 (result_iff.mp h).2
      · rename_i nonclass
        rcases h : m.newException ty v with f | ⟨out, obj⟩
        · exact .failed hc nonclass h
        · exact .scalar hc nonclass h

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

def held (ex : ExceptionObject) (k : Code) : Bool :=
  k.any fun cmd => match cmd with
    | .endCatch other | .propagate other => ex.loc == other.loc
    | _ => false

theorem held_iff : held ex k = true ↔ Held ex k := by
  rw [held, List.any_eq_true]
  constructor
  · rintro ⟨cmd, mem, he⟩
    cases cmd <;> try contradiction
    case endCatch => exact .active mem he
    case propagate => exact .pending mem he
  · intro h
    cases h with
    | active mem he | pending mem he => exact ⟨_, mem, he⟩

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

def releaseException (ex : ExceptionObject) (k : Code) (vs : Stack) (m : Memory) : State :=
  if held ex k then .live k vs m
  else match exceptionDtor m ex with
  | none => .live k vs (m.endException ex.loc)
  | some d => .live (.destroy d ex.loc :: k) vs m

theorem handlerExit_iff : HandlerExit ex k vs m s ↔ releaseException ex k vs m = s := by
  constructor
  · intro h
    cases h with
    | retain h => simp [releaseException, held_iff, h]
    | scalar h hd | destroy h hd => simp [releaseException, held_iff, h, hd]
  · rintro rfl
    unfold releaseException
    split
    · exact .retain (held_iff.mp (by assumption))
    · rename_i hn
      have no := mt held_iff.mpr hn
      cases hd : exceptionDtor m ex with
      | none => exact .scalar no hd
      | some d => exact .destroy no hd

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

theorem failed_constructor_cleanup (ex : ExceptionObject) (d : String) (obj : Value) (k : Code) :
    nextUnwind ex (.register d obj :: k) = .cleanup [.destroyMembers obj] k := rfl

theorem rethrow_identity (ex : ExceptionObject) (k : Code) (vs : Stack) (m : Memory) :
    rethrow (.endCatch ex :: k) vs m = .live (.propagate ex :: .endCatch ex :: k) vs m := rfl

/-- A completed class result keeps its exact address, field bindings and
    live phase when the exception mechanism takes over its cleanup. -/
theorem exception_transfer (h : Memory.Completed m obj t) (ty : Ty) :
    let out := m.transfer t .exception
    out.phaseAt t.addr.block = some .live ∧
    exceptionDtor out ⟨ty, obj⟩ = some t.dtor ∧
    out.blocks[t.addr.block]? = some (some
      {t.block with storage := .exception, destructor := some t.dtor}) ∧
    ∀ j, j ≠ t.addr.block → out.blocks[j]? = m.blocks[j]? := by
  have hs := Memory.transfer_spec h .exception
  exact ⟨by simp [Memory.phaseAt, h.nonnull, hs.1, h.live],
    by simp [exceptionDtor, h.location, hs.1], hs.1, hs.2.2.2.2.2⟩

private theorem loc_same {a b : Addr} :
    (Value.loc a == Value.loc b) = true ↔ a = b := by
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  change ((x == y) && (i == j)) = true ↔ _
  simp

/-- The first handler to finish cannot prematurely destroy a class
    exception when an outer handler still refers to the same location. -/
theorem outer_handler_retains (a : Addr) (active : Instr.endCatch ⟨ty, .loc a⟩ ∈ k) :
    releaseException ⟨ty, .loc a⟩ k vs m = .live k vs m :=
  handlerExit_iff.mp (.retain (.active active (by simp [loc_same])))

/-- A final handler hands the original destructor to the normal cleanup
    machine with its own marker removed, even on a pending jump. -/
theorem last_handler_cleanup (h : Memory.Completed m obj t)
    (last : ¬Held ⟨ty, obj⟩ k) :
    releaseException ⟨ty, obj⟩ k vs (m.transfer t .exception) =
      .live (.destroy t.dtor obj :: k) vs (m.transfer t .exception) :=
  handlerExit_iff.mp (.destroy last (exception_transfer h ty).2.1)

theorem rethrow_skips_exit (ty : Ty) (a : Addr) (k : Code) :
    nextUnwind ⟨ty, .loc a⟩ (.endCatch ⟨ty, .loc a⟩ :: k) =
      nextUnwind ⟨ty, .loc a⟩ k := by
  simp [nextUnwind, loc_same]

theorem distinct_handler_cleanup {a b : Addr} (different : a ≠ b) (k : Code) :
    nextUnwind ⟨newTy, .loc b⟩ (.endCatch ⟨oldTy, .loc a⟩ :: k) =
      .cleanup [.endCatch ⟨oldTy, .loc a⟩] k := by
  simp [nextUnwind, loc_same, different]

theorem handler_preserves_jump (j : Jump) (ex : ExceptionObject) (k : Code) :
    unwind j (.endCatch ex :: k) = .endCatch ex :: .jump j :: k := rfl

end Theseus
