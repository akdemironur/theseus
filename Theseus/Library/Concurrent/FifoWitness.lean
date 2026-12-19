import Theseus.Library.Concurrent.FifoRun
import Theseus.Library.Concurrent.FifoLink

/-! Two independent executions of the imported program. The workers
overlap immediately, but either one can acquire the mutex first.
The lock-order choices are made before the protected instructions,
which use the ordinary fixed interpreter. -/
namespace Theseus.Library.Concurrent.FIFO.Witness

deriving instance DecidableEq for Event

def order (first : Bool) := [false,true] ++ List.replicate 7 first ++ List.replicate 7 (!first)

def oneLog : Log Op Answer :=
  [.call false 0 123 (.push 10), .call true 0 123 .pop,
   .commit false 0 (.pushed true), .ret false 0 (.pushed true),
   .call false 1 123 .pop, .commit false 1 (.popped true 10), .ret false 1 (.popped true 10),
   .commit true 0 (.popped false 123), .ret true 0 (.popped false 123),
   .call true 1 123 (.push 20), .commit true 1 (.pushed true), .ret true 1 (.pushed true)]

def zeroLog : Log Op Answer :=
  [.call false 0 123 (.push 10), .call true 0 123 .pop,
   .commit true 0 (.popped false 123), .ret true 0 (.popped false 123),
   .call true 1 123 (.push 20), .commit true 1 (.pushed true), .ret true 1 (.pushed true),
   .commit false 0 (.pushed false), .ret false 0 (.pushed false),
   .call false 1 123 .pop, .commit false 1 (.popped true 20), .ret false 1 (.popped true 20)]

/-- Thread zero has released its successful push. Thread one can
both take that item and return before thread zero issues its reply. -/
def delay := [false,true,false,false,true,true,true,false] ++
  List.replicate 4 false ++ List.replicate 4 true

def delayedLog : Log Op Answer :=
  [.call false 0 123 (.push 10), .call true 0 123 .pop,
   .commit false 0 (.pushed true), .commit true 0 (.popped true 10),
   .ret true 0 (.popped true 10), .ret false 0 (.pushed true),
   .call false 1 123 .pop, .commit false 1 (.popped false 123), .ret false 1 (.popped false 123),
   .call true 1 10 (.push 20), .commit true 1 (.pushed true), .ret true 1 (.pushed true)]

def outcome (picks : List Bool) :=
  (fixed parallel picks).map fun r => (r.log,r.exit)

theorem reaches {picks : List Bool} {h : Log Op Answer} {n : Int}
    (eq : outcome picks = some (h,n)) :
    ∃ es, Path program parallel (.boot (initial program)) (.finish h es (.final (.normal n))) := by
  rw [entry.main]
  obtain ⟨run,_,result⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj result
  exact ⟨run.events,run.path⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem one : ∃ es, Path program parallel (.boot (initial program))
    (.finish oneLog es (.final (.normal 1))) :=
  reaches (picks := order false) (by decide +kernel)

theorem zero : ∃ es, Path program parallel (.boot (initial program))
    (.finish zeroLog es (.final (.normal 0))) :=
  reaches (picks := order true) (by decide +kernel)

theorem delayed : ∃ es, Path program parallel (.boot (initial program))
    (.finish delayedLog es (.final (.normal 1))) :=
  reaches (picks := delay) (by decide +kernel)

theorem distinct : oneLog ≠ zeroLog := by
  intro same
  have atReply := congrArg (fun h => h[3]?) same
  cases atReply

end Theseus.Library.Concurrent.FIFO.Witness
