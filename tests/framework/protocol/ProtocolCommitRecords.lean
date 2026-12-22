import ProtocolCommitLink
import ProtocolCases

/-! Count exactly the completed ledger, charging the worker ID, sequence,
operation, old output, answer, stored output, and returned flag once per key. -/
namespace ProtocolCheck.CommitLink
open Theseus Framework Library Library.Concurrent
open Theseus.Framework.Protocol Commits

variable {O A X : Type} {c : Library.Concurrent.Source O A} {d : Model O A X}
  {ts : List Bool} {v : Summary O A X}

def rows (v : Summary O A X) := (v.workers false).seq + (v.workers true).seq

/-- Every key counted by rows is present and closed. There are no extra entries. -/
def Exact (v : Summary O A X) := ∀ t i,
  (i < (v.workers t).seq → ∃ o old a z, v.index t i = some (.saved o old a z true)) ∧
  ((v.workers t).seq ≤ i → v.index t i = none)

theorem fields (hit : Commits.finish c d ts = some v) :
    Exact v ∧ ts.length = rows v ∧
    7 * rows v = 7 * Counters.count c ∧ 7 * rows v - ts.length = 6 * Counters.count c := by
  obtain ⟨g,⟨ws,x,tr,done⟩,rfl,rfl⟩ := finish_iff.mp hit
  constructor
  · intro t i
    have known := track tr t
    have idle : ((replay c d g).workers t).pc = .idle := by
      rw [(agree tr).workers]
      exact (done t).1
    refine ⟨known.past i,fun ge => ?_⟩
    rcases Nat.eq_or_lt_of_le ge with eq|lt
    · subst i
      have absent := known.current
      rw [idle] at absent
      exact absent
    exact known.future i lt
  · obtain ⟨_,n,_,returnedCount⟩ := total (fun _ => 0) tr done
    have seq := (Counters.infer tr).returns
    have size := bits tr done
    simp only [rows,output,(agree tr).workers]
    omega

def Report (c : Library.Concurrent.Source O A) (d : Model O A X)
    (h : Log O A) (ts : List Bool) (supplied recovered : Nat) : Prop :=
  ∃ v, Commits.finish c d ts = some v ∧ v = output (replay c d h) ∧
    Exact v ∧ ts.length = supplied ∧ 7 * rows v - ts.length = recovered

theorem report {h : Log O A} (done : Complete c d h) :
    Report c d h (ids h) (Counters.count c) (6 * Counters.count c) := by
  have hit := finish_iff.mpr ⟨h,done,rfl,rfl⟩
  obtain ⟨exactRows,_,_,recovered⟩ := fields hit
  obtain ⟨_,_,tr,idle⟩ := done
  exact ⟨_,hit,rfl,exactRows,bits tr idle,recovered⟩

open FIFO

/-- Keep the exact two histories used by the prefix comparison. Their physical
runs are shown separately. Only the commit projections enter the new reader. -/
theorem pairRecords :
    let l := Prefix.cellHead ++ Prefix.cellTail
    let r := Prefix.fifoHead ++ Prefix.fifoTail
    (∃ es, Path Cell.program Cell.config (.boot (initial Cell.program))
      (.finish l es (.final (.normal 2)))) ∧
    (∃ es, Path program parallel (.boot (initial program)) (.finish r es (.final (.normal 1)))) ∧
    Report Cell.config (Cell.model 0) l [false,true] 2 12 ∧
    Report parallel (model 1) r [false,false,true,true] 4 24 ∧
    (Commits.finish parallel (model 1) [false,false,true,true]).bind (fun v => v.index true 0) =
      some (.saved .pop 123 (.popped false 123) 123 true) := by
  have l := (Delivery.account Compressed.cellRead).mpr ((Shuffle.mem_iff _ _ _).mpr ⟨rfl,rfl⟩)
  have r := (Delivery.account Compressed.fifoRead).mpr ((Shuffle.mem_iff _ _ _).mpr ⟨rfl,rfl⟩)
  exact ⟨(Delivery.scalar.2.2 _).mp l,Delivery.Queue.result_iff.mp ⟨r,rfl⟩,
    report (Delivery.history_iff.mp l),report (Delivery.history_iff.mp r),rfl⟩

#print axioms fields
#print axioms report
#print axioms pairRecords
end ProtocolCheck.CommitLink
