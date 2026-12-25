import Theseus.Unwinding
import Theseus.ControlSteps
import Theseus.MemoryLaws

namespace Theseus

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
