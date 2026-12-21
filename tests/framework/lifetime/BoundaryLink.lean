import BoundaryRecovery
import Theseus.Applications.RecoverActivated
import Theseus.Applications.RecoverTrace
import Theseus.Applications.RecoverOpen

namespace BoundaryReplay.Recovery
open Theseus Logic Logic.Guard Framework Applications.Restoration
open scoped CoreLife.Validator

attribute [local cpp_resource] Header.atExit

/-- The cleanup branch accepts only a matching two-action schedule.
    The constructor and bump contracts cannot discharge that branch. -/
theorem operation (main : Stmt) (ctor : Header.Build main)
    (destroy : Release (Header.unit main)) (bump : BumpSpec (Header.unit main)) :
    AttemptAt (Header.unit main) := by
  intro γ i order args k vs c n a b gathered safe fits room _ _
  cpp_scope_enter gathered
  repeat' first
    | (apply clean destroy c n a b true y.id γ
       case queue => lifetime_eq
       case input => lifetime_eq
       case ready => cpp_spatial)
    | (apply clean destroy c n a b false y.id γ
       case queue => lifetime_eq
       case input => lifetime_eq
       case ready => cpp_spatial)
    | cpp_scope_step [ctor γ c n a b, bump.applyAt fits room]
  all_goals cpp_scope_post

theorem provider (main : Stmt) : AttemptAt (Header.unit main) := by
  apply operation main (Header.build main) (header main)
  intro γ i k vs m a g n fits room
  have written : Write (Header.unit main) "bump" n (n+1) (n+1) := by cpp_verify
  exact written.spec γ i k vs m a g

open Library.Guard

theorem linked : AttemptAt recovered :=
  provider (Header.mainOf recovered)

theorem main : VerifiedMain recovered (fun z => z = 38 ∨ z = 193) (fun _ => False) :=
  sample linked (fun _ r => allowed (fun z => z = 38 ∨ z = 193) (fun _ => False) r)
    (.inl rfl) (.inr rfl)

theorem observed {w : Word} {r : Outcome}
    (walk : RollbackTrace.Walk recovered .all (initial recovered) w (.final r)) :
    w = [event] ∧ (r = .normal 38 ∨ r = .normal 193) :=
  (Applications.Restoration.checked linked).observed walk

#print axioms provider
#print axioms main
#print axioms observed
#print axioms replay
#print axioms fixture
end BoundaryReplay.Recovery
