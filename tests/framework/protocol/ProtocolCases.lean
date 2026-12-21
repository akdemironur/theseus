import ProtocolRealize

/-! Two histories share both initial requests and the first two replies.
    Changing which of the last two operations commits first changes the
    result. Both histories return each round's replies in reverse order. -/
namespace ProtocolCheck.Delivery
open Theseus Framework Library.Concurrent
open Theseus.Framework.Protocol Schedule

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {rate : O → Nat} {Q : Log O A → Int → Prop}
    {s : Boundary O A X} {h : Log O A} {ids : List Bool}

theorem account (seen : Compressed.read c d ids = some h) :
    h ∈ histories c d ↔ ids ∈ words c := by
  have same := (Compressed.exactRead.mp seen).1
  constructor
  · intro mem
    exact (word_iff (d:=d)).mpr ⟨h,history_iff.mp mem,same⟩
  · intro ok
    exact List.mem_filterMap.mpr ⟨ids,ok,seen⟩

namespace Cases
open Library FIFO

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def first : Log Op Answer :=
  [.call true 0 123 .pop, .call false 0 123 (.push 10),
   .commit true 0 (.popped false 123), .commit false 0 (.pushed true),
   .ret false 0 (.pushed true), .ret true 0 (.popped false 123),
   .call true 1 123 (.push 20), .call false 1 123 .pop]

def empty := first ++
  [.commit true 1 (.pushed false), .commit false 1 (.popped true 10),
   .ret false 1 (.popped true 10), .ret true 1 (.pushed false)]

def full := first ++
  [.commit false 1 (.popped true 10), .commit true 1 (.pushed true),
   .ret true 1 (.pushed true), .ret false 1 (.popped true 10)]

def ids0 := [true,false,true,false,false,true,true,false,true,false,false,true]
def ids1 := [true,false,true,false,false,true,true,false,false,true,true,false]

theorem left : Compressed.read parallel (model 1) ids0 = some empty := rfl
theorem right : Compressed.read parallel (model 1) ids1 = some full := rfl

theorem zero : Run program parallel (model 1) QueueCheck.rate empty 0 :=
  (Queue.fifo_run ((account left).mpr ((Shuffle.mem_iff _ _ _).mpr ⟨rfl,rfl⟩))).2

theorem one : Run program parallel (model 1) QueueCheck.rate full 1 :=
  (Queue.fifo_run ((account right).mpr ((Shuffle.mem_iff _ _ _).mpr ⟨rfl,rfl⟩))).2

theorem wrongResult : ¬ ∃ es, Path program parallel (.boot (initial program))
    (.finish empty es (.final (.normal 1))) := by
  intro path
  have bad : (1 : Int) = 0 := (Queue.result_iff.mpr path).2
  contradiction

def stale := first ++
  [.commit true 1 (.pushed false), .commit false 1 (.popped true 10),
   .ret false 1 (.popped true 10), .ret true 0 (.pushed false)]

theorem wrongKey :
    stale.map actor = ids0 ∧ ids0 ∈ words parallel ∧
    ¬∃ b, Path program parallel (.boot (initial program)) (.running b) ∧ b.log = stale := by
  refine ⟨rfl,(Shuffle.mem_iff _ _ _).mpr ⟨rfl,rfl⟩,fun bad => ?_⟩
  have eq := (read_iff (ids:=ids0) QueueCheck.plan).mpr ⟨rfl,bad⟩
  have same : empty = stale := Option.some.inj (left.symm.trans eq)
  cases same

theorem over :
    ¬∃ b, Path program parallel (.boot (initial program)) (.running b) ∧
      b.log.map actor = ids1 ++ [true] := by
  intro path
  have bad : 7 ≤ 6 := ((allowed_iff_path QueueCheck.plan).mpr path).2
  contradiction

#print axioms zero
#print axioms one
#print axioms wrongResult
#print axioms wrongKey
#print axioms over
end Cases
end ProtocolCheck.Delivery
