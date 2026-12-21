import ActiveCutResume

namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery
open scoped CoreLife.Validator

/-- The continuation after the parent release is the live handler path,
    with the same pending exception and a final empty store. -/
theorem caught : Boundary.Path body resume 7 (.caught 24) := by
  repeat
    apply Boundary.Path.leave
    case scan => cpp_ctor_eq
    case quiet => lifetime_eq
  rw [show q.ex = ⟨.int,q.ex.loc⟩ by lifetime_eq]
  apply Boundary.Path.handled
  case payload => cpp_ctor_eq
  case value => rfl
  case policy => rfl
  case response => cpp_boundary_handler

theorem answer : To body resume (.final (.normal 24)) := by
  obtain ⟨_,path,h⟩ := caught
  cases h with
  | handled _ rest => exact path.trans rest.finish

theorem entire : Segment body (initial body) (.final (.normal 24))
    (Failure.word [inner,outer]) := by
  simpa using complete.trans answer

theorem remaining : Segment body assigned.state (.final (.normal 24)) [.entered outer] :=
  suffix.trans answer

/-- The resumed word omits the active element. This statement also
    rules out dropping Outer, issuing a parent call or losing the catch. -/
theorem exactRest {w : Word} {r : Outcome}
    (run : Walk body .all assigned.state w (.final r)) :
    w = [.entered outer] ∧ r = .normal 24 := by
  obtain ⟨_,_,eq,tail⟩ := remaining.factor run
  cases tail with
  | cons bad => cases bad
  | refl => exact ⟨eq,rfl⟩

theorem noSecond {w : Word} {r : Outcome}
    (run : Walk body .all assigned.state w (.final r)) :
    Event.entered inner ∉ w := by
  rw [(exactRest run).1]
  decide

theorem nonempty : Walk body .all (initial body)
    [.adopted outer,.adopted inner,.entered inner] assigned.state ∧
    Walk body .all assigned.state [.entered outer] (.final (.normal 24)) :=
  ⟨LifetimeComposition.progress active,LifetimeComposition.progress remaining⟩

end Composition.ActiveCut
