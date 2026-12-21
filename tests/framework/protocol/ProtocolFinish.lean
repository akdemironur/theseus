import ProtocolDelivery
import ProtocolLink

/-! Complete a reachable teardown from any point after both joins.
    Recover ownership through the linked plans and retain a live cut. -/
namespace ProtocolCheck
open Theseus Framework Library Library.Concurrent Logic

variable {p : Program} {u : State} {es : List Race.Event}

namespace Scalar
open Cell Applications.Protected

theorem finish {h : Log Unit Int}
    (path : Path Cell.program config (.boot (initial Cell.program)) (.finish h es u)) :
    To Cell.program u (.final (.normal 2)) ∧
    Path Cell.program config (.boot (initial Cell.program)) (.finish h es (.final (.normal 2))) ∧
    ∃ m, Scoped.Empty m ∧ m.scopes = [{}] ∧ Path Cell.program config (.boot (initial Cell.program))
        (.finish h es (.live Scoped.returning [.num 2] m)) := by
  obtain ⟨m,before,run,_,cut,empty,scopes⟩ :=
    Scoped.release (d:=layout position 0) (n:=0) (f:=effect) plan.verified path
  have none : m.leave.actions = [] := by
    simp [Memory.actions,scopes,Memory.interleaveExits]
  have whole : To Cell.program (config.finish m) (.final (.normal 2)) :=
    cut.trans (Arguments.mainReturn none)
  have tail := residual whole run
  exact ⟨tail,path.tail (choosePath tail),m.leave,empty,scopes,before.tail (choosePath cut)⟩

#print axioms finish
end Scalar

namespace QueueCheck
open FIFO
variable {h : Log Op Answer}

/-- Recover the resources at entry to teardown, complete the checked size
    query and cleanup, and keep the clean live cut before returning from main. -/
theorem finishOfPlan {cfg : Setup.Config} {ops : Bool → List Op} {V : Queue.View}
    {price : Op → Nat}
    (check : Protocol.Plan p (FIFO.source cfg ops) (FIFO.model cfg.n)
      (FIFO.resources cfg V) (FIFO.Result cfg.n) price)
    (spec : Queue.CertifiedSpec p V)
    (path : Path p (FIFO.source cfg ops) (.boot (initial p)) (.finish h es u)) :
    ∃ z, FIFO.Result cfg.n h z ∧ To p u (.final (.normal z)) ∧
      Path p (FIFO.source cfg ops) (.boot (initial p)) (.finish h es (.final (.normal z))) ∧
      ∃ m, Setup.Clean m ∧ Path p (FIFO.source cfg ops) (.boot (initial p))
        (.finish h es (.live Setup.last [.num z] m)) := by
  obtain ⟨start,cleaned,z,before,run,result,cut,clean⟩ :=
    FIFO.release (cfg := cfg) (ops := ops) spec check.verified path
  have none : cleaned.actions = [] := by
    simp [Memory.actions,clean.2,Memory.interleaveExits]
  have exit := Arguments.mainReturn (n := z) (p := p) none
  have whole : To p ((FIFO.source cfg ops).finish start) (.final (.normal z)) :=
    cut.trans exit
  have tail := residual whole run
  exact ⟨z,result,tail,path.tail (choosePath tail),cleaned,clean,before.tail (choosePath cut)⟩

theorem finish (path : Path program FIFO.parallel (.boot (initial program)) (.finish h es u)) :
    ∃ z, FIFO.Result 1 h z ∧ To program u (.final (.normal z)) ∧
      Path program FIFO.parallel (.boot (initial program)) (.finish h es (.final (.normal z))) ∧
      ∃ m, Setup.Clean m ∧ Path program FIFO.parallel (.boot (initial program))
        (.finish h es (.live Setup.last [.num z] m)) :=
  finishOfPlan (cfg := Setup.parallel) (ops := parallelOps) plan
    (Applications.Bounded.certified FIFO.link) path

#print axioms finishOfPlan
#print axioms finish
end QueueCheck
end ProtocolCheck
