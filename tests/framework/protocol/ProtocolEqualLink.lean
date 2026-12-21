import ProtocolEqual
import ProtocolWitness

/-! Two successful pushes on the existing one-slot machine path.
    Both have exactly the same return and saved output. -/
namespace ProtocolCheck.Equal
open Theseus Framework Library Library.Concurrent FIFO

def beginPush : Log Op Answer :=
  [.call false 0 123 (.push 10), .call true 0 123 .pop, .commit false 0 (.pushed true)]

def betweenPushes : Log Op Answer :=
  [.call false 1 123 .pop, .commit false 1 (.popped true 10), .ret false 1 (.popped true 10),
   .commit true 0 (.popped false 123), .ret true 0 (.popped false 123),
   .call true 1 123 (.push 20), .commit true 1 (.pushed true)]

def history (worker : Bool) (seq : Nat) : Log Op Answer :=
  ((beginPush ++ [.ret false 0 (.pushed true)]) ++ betweenPushes) ++
    [.ret worker seq (.pushed true)]

theorem twoPushes :
    let h := history true 1
    let out := Protocol.replay parallel (model 1) h
    (∃ es, Path program parallel (.boot (initial program)) (.finish h es (.final (.normal 1)))) ∧
    (false, (0 : Nat)) ≠ (true, 1) ∧
    out.index false 0 = some (.saved (.push 10) 123 (.pushed true) 123 true) ∧
    out.index true 1 = some (.saved (.push 20) 123 (.pushed true) 123 true) ∧
    out.index true 0 = some (.saved .pop 123 (.popped false 123) 123 true) ∧
    out.current = [20] ∧ (out.workers false).last = 10 ∧
    Protocol.bill parallel (model 1) QueueCheck.rate h = 6 ∧
    h.countP Protocol.Counters.isCommit = 4 := by
  obtain ⟨es,path⟩ := Witness.one
  have distinct := keys (h:=beginPush) (mid:=betweenPushes) (tail:=[])
    (t:=false) (i:=0) (v:=true) (j:=1) (a:=.pushed true) path
  exact ⟨⟨es,path⟩,distinct,rfl,rfl,rfl,rfl,rfl,Paths.queue path⟩

/-- Keep every other event and both payloads unchanged. Only the key of
    the last return is changed. It cannot be a completed machine path. -/
theorem reusedKey (es : List Race.Event) (u : State) :
    ¬Path program parallel (.boot (initial program)) (.finish (history false 0) es u) :=
  duplicate beginPush betweenPushes [] false 0 (.pushed true)

#print axioms twoPushes
#print axioms reusedKey

end ProtocolCheck.Equal
