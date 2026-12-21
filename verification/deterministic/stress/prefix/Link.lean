import Proof
import Library
import Theseus.Header
import Theseus.Logic.Normal

namespace Stress
open Iris Iris.BI Theseus Logic RollbackTrace Framework Framework.Failure Framework.LifetimeComposition

local bi (IProp CppGF)

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

/-- The header's public destructor inventory applies to every completed
    run of the translated client, including the skipped parent. -/
theorem linked : VerifiedMain program (· = 24) (fun _ => False) ∧
    ∀ {w o}, Walk program .all (initial program) w (.final o) →
      ∃ xs lost, Inventory library expected xs lost ∧ w = word xs ∧ o = .normal 24 := by
  refine ⟨caller.verified.main,?_⟩
  intro w o run
  obtain ⟨xs,lost,order,trace,answer,_⟩ := caller.complete run
  have eq : library.records = program.records := header.records.trans (by rfl)
  refine ⟨xs,lost,⟨?_,?_,order.separate⟩,trace,answer⟩
  · unfold names
    rw [eq]
    exact order.called
  · unfold names
    rw [eq]
    exact order.skipped

theorem safe : NormalResult program 24 := linked.1.normal

/-- A common handler and a nonescaping sweep constrain the entire word
    of every terminating execution, including receiver generations. -/
theorem unique {w v : Word} {o r : Outcome}
    (a : Walk program .all (initial program) w (.final o))
    (b : Walk program .all (initial program) v (.final r)) : w = v ∧ o = r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,head,_,_,_,_,_,_,_,caught,framed⟩ := caller.cut
  have first := head.trans (framed 0 iprop(True)).path
  cases caught with
  | handled _ tail =>
    have all := first.trans tail.finish
    obtain ⟨_,_,ha,ea⟩ := all.factor a
    obtain ⟨_,_,hb,eb⟩ := all.factor b
    cases ea
    case cons bad _ => cases bad
    cases eb
    case cons bad _ => cases bad
    exact ⟨ha.trans hb.symm,rfl⟩

end Stress
