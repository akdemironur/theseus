import CreditLink
import CreditRun
import tests.framework.AuditModules

namespace PublicCalls.Credit
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.Tests.RecurrenceSource Theseus.RollbackTrace

theorem characterized (w : Word) (o : Outcome) :
    Walk program .all (initial program) w (.final o) ↔ w = [] ∧ o = .normal 4 := by
  refine ⟨complete.observes,?_⟩
  rintro ⟨rfl,rfl⟩
  exact walk

theorem reject : ¬OutcomeOf program (.normal 0) := by
  intro h
  have bad := complete.verified.only h
  exact (by decide : (0 : Int) ≠ 4) (Outcome.normal.inj bad)

set_option maxHeartbeats 16000000 in
run_meta do
  let env ← getEnv
  let one := [`Theseus.Tests.RecurrenceSeries,`Theseus.Tests.RecurrenceCases,
    `Theseus.Tests.RecurrenceActivation]
  let two := [`PublicCalls.Charge,``scalarProvider,`Theseus.Tests.JoinedHeader]
  let providers := one ++ two ++ [`PublicCalls.Install,``complete]
  checkModules env [`PublicCalls,`PublicEntry,`PublicTrace,`BindCalls]
    (providers ++ [`Theseus.Tests.RecurrenceSource,`PublicCalls.Credit,``record])
    [``Contract,``client,``nested,``Bound.pending,``Bound.entry,``Entry.matches,``Complete.observes]
  checkModules env [`CreditQuery] (providers ++ [``walk,``record])
    [``pending,``calls,``program,``bind,``Bound.pending,``reversed,``different]
  checkModules env [`RecurrenceCases,`RecurrenceSeries,`RecurrenceActivation,`RecurrenceSeriesCall]
    [`PublicCalls] [``program,``RecurrenceSeries.invocation]
  checkModules env [`ScalarProvider,`Charge] (one ++ [``program,``pending,``walk])
    [``Charge.body,``Charge.provider,``scalarProvider,``Header.Linked.function]
  checkModules env [`NormalWalk,`CreditRun] (providers ++ [``client,``pending])
    [``record_sound,``program,``walk]
  checkModules env [`Install,`CreditLink] [``record,``walk]
    [``Install.linked,``Install.series,``Charge.provider,``safe,``bill]
  checkPass env [``safe] [``walk,``record]
    [``complete,``pending,``nested,``scalarProvider,``Install.linked,``RecurrenceSeries.traverse,``adequacy]
  checkPass env [``characterized] [] [``walk,``complete,``Complete.observes,``closed_post]

#print axioms characterized
#print axioms reject
end PublicCalls.Credit
