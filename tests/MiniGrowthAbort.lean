import Theseus.Library.Mini.GrowthAbort

open Theseus Theseus.Logic Theseus.Library Theseus.Library.Mini

-- The temporary is the first local in the growth block. Failure
-- reaches the caller's own continuation without an entered event.
example {g : Growth} {p : Program} {i : Info} {ref bound : Expr}
    {b : Budget} {k rest : Code} {vs : Stack}
    (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (zero : b.allocations = 0)
    (safe : escapesCleanup g.ex k = false) (empty : g.f.sc = {})
    (next : nextUnwind g.ex k = .cleanup [.leave] rest) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
        (.live (.propagate g.ex :: rest) vs g.exception) ∧
      (∀ j, j < g.f.bs.size → g.exception.blocks[j]? = g.f.bs[j]?) ∧
      (∀ j, g.f.bs.size ≤ j → j < g.table → g.exception.blocks[j]? = some none) ∧
      g.exception.blocks[g.table]? = some (some (Dynamic.Rollback.errorBlock 71)) := by
  have failed := Growth.failure (vs := vs) link plan room type reference count ordinary zero safe
  exact ⟨failed.trans (Growth.failed_scope empty next),fun _ lt => Growth.failed_prior lt,
    fun _ lo hi => Growth.failed_hole lo hi,g.failed_last⟩

-- Identifying the failure as a copy failure contradicts the actual
-- exception cell even if the copy budget happens to be exhausted too.
example (g : Growth) :
    g.failed.blocks[g.table]? ≠ some (some (Dynamic.Rollback.errorBlock 72)) := by
  rw [g.failed_last]
  intro bad
  have eq := congrArg (fun c : Block => c.cells.get? 0) (Option.some.inj (Option.some.inj bad))
  change some (Value.num 71) = some (Value.num 72) at eq
  cases eq
