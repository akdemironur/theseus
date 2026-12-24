import Theseus.RollbackTrace

namespace Theseus

theorem BaseConversion.null (p : Program) (i : Info) (path : BasePath) (k : Code)
    (m : Memory) (vs : Stack) :
    BaseConversion p i path k m (.ptr .null :: vs) (.live k (.ptr .null :: vs) m) := by
  refine .ok rfl ?_
  intro route hr
  cases hr with
  | via _ hc _ => contradiction

end Theseus

namespace Theseus.RollbackTrace

variable {p : Program} {mode : Policy} {s t u : State} {v w : List Event}

theorem Walk.reaches (h : Walk p mode s w t) : Reaches p mode s t := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact .cons h ih

theorem Walk.trans (h : Walk p mode s v t) (rest : Walk p mode t w u) :
    Walk p mode s (v ++ w) u := by
  induction h with
  | refl => exact rest
  | cons h _ ih => rw [List.append_assoc]; exact .cons h (ih rest)

theorem Walk.single (h : Step p mode s t) : Walk p mode s (observe s t) t := by
  simpa using Walk.cons h Walk.refl

end Theseus.RollbackTrace
