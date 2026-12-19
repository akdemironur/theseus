import Theseus.Applications.RestoreDispatch

namespace Theseus.Applications.Restoration
open Logic Framework Framework.Resumption

theorem verify (api : Guard.AttemptSpec) (φ : Word → Outcome → Prop)
    (onThrow : φ [Guard.event] (.normal 79)) (onReturn : φ [Guard.event] (.normal 83)) :
    Prove restore φ := by cpp_client

theorem entries (api : Guard.AttemptSpec) {w : Word} {o : Outcome}
    (walk : RollbackTrace.Walk restore .all (initial restore) w (.final o)) :
    w = [Guard.event] :=
  (verify api (fun v _ => v = [Guard.event]) rfl rfl).observed walk

end Theseus.Applications.Restoration
