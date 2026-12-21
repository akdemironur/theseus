import SeriesInstalled
import SeriesRun
import tests.framework.AuditModules

namespace PublicCalls.Example
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.Tests.RecurrenceSource Theseus.RollbackTrace

theorem characterized (w : Word) (o : Outcome) :
    Walk program .all (initial program) w (.final o) ↔ w = [] ∧ o = .normal 40 := by
  refine ⟨complete.observes,?_⟩
  rintro ⟨rfl,rfl⟩
  exact walk

theorem reject : ¬OutcomeOf program (.normal 8) := by
  intro h
  have bad := complete.verified.only h
  change Outcome.normal 8 = Outcome.normal 40 at bad
  exact (by decide : (8 : Int) ≠ 40) (Outcome.normal.inj bad)

set_option maxHeartbeats 12000000 in
run_meta do
  let env ← getEnv
  let providers := [`Theseus.Tests.RecurrenceSeries,`Theseus.Tests.RecurrenceCases,
    `Theseus.Tests.RecurrenceActivation,``provide,``complete]
  let concrete := [`Theseus.Tests.RecurrenceSource,`PublicCalls.Example]
  checkModules env [`PublicCalls,`PublicEntry,`PublicTrace] (``record :: concrete ++ providers)
    [``Contract,``Complete,``nested,``client,``Complete.observes,``Complete.verified,
     ``Arguments.call1,``Indexed.Changes.trans]
  checkModules env [`SeriesQuery] (``walk :: ``record :: providers)
    [``pending,``shape,``method,``program,``client,``wrong]
  checkModules env [`SeriesRun] (``client :: ``pending :: providers) [``record_sound,``program,``walk]
  checkModules env [`RecurrenceSource,`RecurrenceCases,`RecurrenceSeries,`RecurrenceActivation,
    `RecurrenceSeriesCall] [`PublicCalls] [``program,``RecurrenceSeries.invocation]
  checkModules env [`SeriesInstalled] [``record,``walk]
    [``program,``pending,``provide,``RecurrenceSeries.invocation,``RecurrenceSeries.traverse,``safe]
  checkPass env [``safe] [``walk,``record]
    [``complete,``client,``nested,``provide,``adequacy]
  checkPass env [``characterized] [] [``walk,``complete,``Complete.observes,``closed_post]

#print axioms characterized
#print axioms reject
end PublicCalls.Example
