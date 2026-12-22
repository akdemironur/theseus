import ProtocolCommitLink
import ProtocolCases

/-! Classify the public FIFO result through the six possible sequences
of commits. Distinguish this observation from the order of replies. -/
namespace ProtocolCheck.CommitLink
open Theseus Framework Library Library.Concurrent
open Theseus.Framework.Protocol Commits FIFO

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The queue is empty if the last commit was the left worker's pop.
    Its other possible final state is a successful push of twenty. -/
theorem byLast {ts : List Bool} (full : Full parallel ts) :
    (Commits.finish parallel (model 1) ts).map (·.current) =
    some (if ts.getLast? = some true then [20] else []) := by
  have legal : ts ∈ Shuffle.shuffles 2 2 := (Shuffle.mem_iff _ _ _).mpr ⟨full false,full true⟩
  change ts ∈ [[false,false,true,true],[false,true,false,true],[false,true,true,false],
      [true,false,false,true],[true,false,true,false],[true,true,false,false]] at legal
  simp only [List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- Exact existence and result for each proposed word of committing workers. -/
theorem lastBit {ts : List Bool} {z : Int} :
    (Full parallel ts ∧ z = if ts.getLast? = some true then 1 else 0) ↔
    ∃ g es, Path program parallel (.boot (initial program)) (.finish g es (.final (.normal z))) ∧
      ids g = ts := by
  constructor
  · rintro ⟨full,rfl⟩
    have eq := byLast full
    cases hit : Commits.finish parallel (model 1) ts with
    | none => rw [hit] at eq; contradiction
    | some v =>
      obtain ⟨g,es,path,rfl,_⟩ := queue.mp ⟨hit,rfl⟩
      rw [hit,Option.map_some] at eq
      have out : (v.current.length : Int) =
          if (ids g).getLast? = some true then 1 else 0 := by
        rw [Option.some.inj eq]
        split <;> rfl
      rw [out] at path
      exact ⟨g,es,path,rfl⟩
  · rintro ⟨g,es,path,rfl⟩
    have complete := Delivery.history_iff.mp (Delivery.Queue.result_iff.mpr ⟨es,path⟩).1
    have full := (full_iff parallel (model 1) (ids g)).mpr ⟨g,complete,rfl⟩
    have eq := byLast full
    obtain ⟨_,_,_,v,hit,result,_⟩ := queuePath path
    rw [hit,Option.map_some] at eq
    refine ⟨full,?_⟩
    rw [result,Option.some.inj eq]
    split <;> rfl

def pending : Log Op Answer := Delivery.Cases.first ++
  [.commit true 1 (.pushed false),.commit false 1 (.popped true 10)]

def alternate : Log Op Answer := pending ++
  [.ret true 1 (.pushed false),.ret false 1 (.popped true 10)]

def altBits := [true,false,true,false,false,true,true,false,true,false,true,false]

theorem altRun : ∃ es, Path program parallel (.boot (initial program))
    (.finish alternate es (.final (.normal 0))) := by
  have hit : Compressed.read parallel (model 1) altBits = some alternate := rfl
  exact Delivery.Queue.result_iff.mp
    ⟨(Delivery.account hit).mpr ((Shuffle.mem_iff _ _ _).mpr ⟨rfl,rfl⟩),rfl⟩

/-- Different return orders are possible for the same completed snapshot. -/
theorem reordered :
    ids Delivery.Cases.empty = ids alternate ∧ Delivery.Cases.empty ≠ alternate ∧
    output (replay parallel (model 1) Delivery.Cases.empty) =
      output (replay parallel (model 1) alternate) := by
  have left := Delivery.history_iff.mp (Delivery.Queue.result_iff.mpr Delivery.Cases.zero.terminal).1
  have right := Delivery.history_iff.mp (Delivery.Queue.result_iff.mpr altRun).1
  have different : Delivery.Cases.empty ≠ alternate := by intro eq; cases eq
  exact ⟨rfl,different,determinate left right rfl⟩

/-- The same four commits are also possible before the last two returns.
    Reading an inferred closed record as a live ledger here would be unsound. -/
theorem pendingReal :
    (∃ b, Path program parallel (.boot (initial program)) (.running b) ∧ b.log = pending) ∧
    ids pending = ids alternate ∧ ¬Complete parallel (model 1) pending ∧
    (replay parallel (model 1) pending).index true 1 =
      some (.saved (.push 20) 123 (.pushed false) 123 false) ∧
    (replay parallel (model 1) alternate).index true 1 =
      some (.saved (.push 20) 123 (.pushed false) 123 true) := by
  have hit : Compressed.read parallel (model 1) (altBits.take 10) = some pending := rfl
  refine ⟨((Delivery.read_iff QueueCheck.plan).mp hit).2,rfl,?_,rfl,rfl⟩
  rintro ⟨ws,x,tr,done⟩
  have bad := (done true).1
  rw [← (agree tr).workers] at bad
  cases bad

theorem oversubscribed :
    Commits.finish parallel (model 1) [true,true,true,false] = none ∧
    ¬∃ g es z, Path program parallel (.boot (initial program)) (.finish g es (.final (.normal z))) ∧
        ids g = [true,true,true,false] := by
  refine ⟨rfl,?_⟩
  rintro ⟨g,es,z,path,same⟩
  have bad : 3 = 2 := (lastBit.mpr ⟨g,es,path,same⟩).1 true
  contradiction

#print axioms byLast
#print axioms lastBit
#print axioms altRun
#print axioms reordered
#print axioms pendingReal
#print axioms oversubscribed
end ProtocolCheck.CommitLink
