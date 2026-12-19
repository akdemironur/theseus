import Theseus.Logic
import Theseus.Logic.Programs

namespace Theseus.Logic.Tutorial

def Spec (p : Program) : Prop :=
  ∀ n : Int, Fits n → n < 2147483647 →
    cpp_ref p "bump" [n ↦ n+1] returns n+1

theorem implementation : Spec reference := by
  intro n range upper
  cpp_function
  cpp_store
  · guard_target = Fits (n + 1)
    cpp_range
  cpp_return <;> rfl

theorem caller (spec : Spec reference) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_main
  cpp_local x
  cpp_use (spec 40 (by cpp_range) (by cpp_range))
  cpp_finish

theorem verified : VerifiedMain reference (· = 82) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)

theorem only {o : Outcome} (path : OutcomeOf reference o) : o = .normal 82 :=
  verified.only path

end Theseus.Logic.Tutorial
