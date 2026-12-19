import Theseus.Applications.RestoreNative
import Theseus.Applications.RestoreTrace
import Theseus.Applications.RecoverTrace
import Theseus.Applications.RecoverOpen
import Theseus.Applications.RecoverProvider

namespace Theseus.Applications.Restoration
open Logic Framework.Resumption Library.Guard

theorem launchOnce {w : Word} {o : Outcome}
    (walk : RollbackTrace.Walk restore .all (initial restore) w (.final o)) :
    w = [Logic.Guard.event] :=
  entries activated walk

theorem provided : AttemptAt recovered :=
  Header.provide recovered rfl

theorem linked : VerifiedMain recovered (fun z => z = 38 ∨ z = 193) (fun _ => False) :=
  sample provided (fun _ o => allowed (fun z => z = 38 ∨ z = 193) (fun _ => False) o)
    (Or.inl rfl) (Or.inr rfl)

theorem observed {w : Word} {o : Outcome}
    (walk : RollbackTrace.Walk recovered .all (initial recovered) w (.final o)) :
    w = [Logic.Guard.event] ∧ (o = .normal 38 ∨ o = .normal 193) :=
  (checked provided).observed walk

theorem only {p : Program} {x y : Int} {o : Outcome}
    (proof : VerifiedMain p (fun z => z = x ∨ z = y) (fun _ => False)) (path : OutcomeOf p o) :
    o = .normal x ∨ o = .normal y := by
  have result := proof.outcome path
  cases o with
  | normal n => exact Or.imp (congrArg Outcome.normal) (congrArg Outcome.normal) result
  | _ => exact False.elim result

end Theseus.Applications.Restoration
