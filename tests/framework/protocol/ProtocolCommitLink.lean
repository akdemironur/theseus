import ProtocolCommits
import ProtocolRealize

/-! The observer reads only the committing workers. Histories witnessing
its projections may differ in the ordering of calls and returns. -/
namespace ProtocolCheck.CommitLink
open Theseus Framework Library Library.Concurrent
open Theseus.Framework.Protocol Commits

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
  {d : Model O A X} {r : Resources X} {rate : O → Nat} {Q : Log O A → Int → Prop}
  {es : List Race.Event} {h : Log O A} {u : State} {z : Int} {ts : List Bool}

theorem joined (plan : Plan p c d r Q rate)
    (path : Path p c (.boot (initial p)) (.finish h es u)) :
    Safe p c d Q (.finish h es u) ∧ ¬Race.DataRace es ∧
    Commits.finish c d (ids h) = some (output (replay c d h)) ∧
    bill c d rate h = (c.scripts false |>.map rate).sum + (c.scripts true |>.map rate).sum ∧
    (ids h).length = Counters.count c := by
  obtain ⟨safe,race,ws,x,ledger,done⟩ := plan.all path
  exact ⟨safe,race,finish_iff.mpr ⟨h,⟨ws,x,ledger.trace,done⟩,rfl,rfl⟩,
    (total rate ledger.trace done).1,bits ledger.trace done⟩

theorem cell {v : Summary Unit Int Int} :
    (Commits.finish Cell.config (Cell.model 0) ts = some v ∧ z = 2) ↔
    ∃ h es, Path Cell.program Cell.config (.boot (initial Cell.program))
        (.finish h es (.final (.normal z))) ∧
      ids h = ts ∧ output (replay Cell.config (Cell.model 0) h) = v := by
  constructor
  · rintro ⟨hit,rfl⟩
    obtain ⟨g,tr,same,rfl⟩ := finish_iff.mp hit
    obtain ⟨es,path⟩ := (Delivery.scalar.2.2 g).mp (Delivery.history_iff.mpr tr)
    exact ⟨g,es,path,same,rfl⟩
  · rintro ⟨g,es,path,rfl,rfl⟩
    exact ⟨(joined Scalar.plan path).2.2.1,Outcome.normal.inj (Scalar.complete path).1⟩

open FIFO
abbrev Snapshot := Summary Op Answer (List Int)

theorem queue {v : Snapshot} :
    (Commits.finish parallel (model 1) ts = some v ∧ z = v.current.length) ↔
    ∃ h es, Path program parallel (.boot (initial program)) (.finish h es (.final (.normal z))) ∧
      ids h = ts ∧ output (replay parallel (model 1) h) = v := by
  constructor
  · rintro ⟨hit,rfl⟩
    obtain ⟨g,tr,same,rfl⟩ := finish_iff.mp hit
    obtain ⟨es,path⟩ := Delivery.Queue.result_iff.mp ⟨Delivery.history_iff.mpr tr,rfl⟩
    exact ⟨g,es,path,same,rfl⟩
  · rintro ⟨g,es,path,rfl,rfl⟩
    exact ⟨(joined QueueCheck.plan path).2.2.1,(Delivery.Queue.result_iff.mpr ⟨es,path⟩).2⟩

/-- Keep the charge and the observation on the very same execution. -/
theorem queuePath {g : Log Op Answer}
    (path : Path program parallel (.boot (initial program)) (.finish g es (.final (.normal z)))) :
    (ids g).length = 4 ∧ bill parallel (model 1) QueueCheck.rate g = 6 ∧
    ¬Race.DataRace es ∧
    ∃ v, Commits.finish parallel (model 1) (ids g) = some v ∧
      z = v.current.length ∧ v.index = (replay parallel (model 1) g).index ∧
      v.workers = (replay parallel (model 1) g).workers := by
  obtain ⟨_,race,hit,paid,len⟩ := joined QueueCheck.plan path
  exact ⟨len,paid,race,_,hit,(Delivery.Queue.result_iff.mpr ⟨es,path⟩).2,rfl,rfl⟩

#print axioms joined
#print axioms cell
#print axioms queue
#print axioms queuePath
end ProtocolCheck.CommitLink
