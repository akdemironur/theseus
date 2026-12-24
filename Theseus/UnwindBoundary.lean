import Theseus.NewArray
import Theseus.Semantics

namespace Theseus

/-- A suspended exception is a boundary only when the entire prefix
    admits passage. This includes scopes, calls, scheduled destructor
    actions, and any handlers for other types. -/
theorem EscapesCleanup.prefix {prefixCode : Code}
    (clear : ∀ cmd ∈ prefixCode, SearchPast ex cmd) :
    EscapesCleanup ex (prefixCode ++ .propagate old :: k) := by
  induction prefixCode with
  | nil => exact .pending
  | cons cmd rest ih =>
    exact .past (clear cmd (by simp)) (ih (by intro c hc; exact clear c (by simp [hc])))

/-- A handler installed by the cleanup itself can still catch the new
    exception. A noexcept boundary has its own termination rule. -/
theorem EscapesCleanup.blocked {prefixCode : Code}
    (clear : ∀ cmd ∈ prefixCode, SearchPast ex cmd)
    (stop : ¬SearchPast ex mark) (other : ∀ old, mark ≠ .propagate old) :
    ¬EscapesCleanup ex (prefixCode ++ mark :: k) := by
  induction prefixCode with
  | nil =>
    intro escape
    cases escape with
    | pending => exact other _ rfl
    | past pass => exact stop pass
  | cons cmd rest ih =>
    intro escape
    cases escape with
    | pending => exact clear _ (.head _)
    | past _ h => exact ih (by intro c hc; exact clear c (by simp [hc])) h

theorem ExceptionEntry.handler {prefixCode : Code} {hs : Handlers}
    (clear : ∀ cmd ∈ prefixCode, SearchPast ex cmd)
    (caught : h ∈ hs) (matchesType : h.1.all (fun x => x.ty == ex.ty) = true)
    (k : Code) (saved vs : Stack) (m : Memory) :
    let s := State.live (.propagate ex :: (prefixCode ++ .handler hs saved :: k)) vs m
    ExceptionEntry s s := by
  apply ExceptionEntry.proceed
  intro escape
  cases escape with
  | active bad =>
    exact EscapesCleanup.blocked (mark := .handler hs saved) clear (fun miss => miss h caught matchesType) (by simp) bad

/-- Once the second exception object is ready, an escaping throw
    terminates in that same step, before any new destructor can run. -/
theorem Step.throw_during_unwind
    (raised : ThrowValue i k m ty vs (.live (.propagate ex :: k) rest out))
    (escapes : EscapesCleanup ex k) :
    Step p mode (.live (.throwValue i ty :: k) vs m)
      (.final (.terminated "exception escaped cleanup during unwinding")) :=
  .throwValue raised (.stop (.active escapes))

theorem Step.rethrow_during_unwind (active : currentException k = some ex)
    (escapes : EscapesCleanup ex k) :
    Step p mode (.live (.eval (.raise i none) :: k) vs m)
      (.final (.terminated "exception escaped cleanup during unwinding")) := by
  apply Step.rethrow
  rw [Theseus.rethrow, active]
  exact .stop (.active escapes)

/-- [expr.new]/9. The invalid bound path raises before entering any
    initializer, including while a destructor is running. -/
theorem Step.bad_length_during_unwind {req : ArrayRequest}
    (request : arrayRequest i init = .ok req) (short : n < (req.count : Int))
    (ordinary : m.inConstant = false) (fresh : m.newLengthException = .ok (out, obj))
    (escapes : EscapesCleanup ⟨lengthExceptionTy, obj⟩ k) :
    Step p mode (.live (.allocateArray i init :: k) (.num n :: vs) m)
      (.final (.terminated "exception escaped cleanup during unwinding")) := by
  refine .allocateArray ?_ (.stop (.active (vs := vs) (m := out) escapes))
  rw [request]
  exact arrayBound_iff.mpr (short_array_throws short ordinary fresh)

end Theseus
