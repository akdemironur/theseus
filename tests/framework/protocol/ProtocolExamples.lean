import ProtocolOpen
import Theseus.Library.Concurrent.CellEntry
import Theseus.Library.Concurrent.FifoLink

/-! Abstract prefix controls. These are protocol derivations.
    Machine reachability is checked separately in ProtocolWitness. -/
namespace ProtocolCheck.Examples
open Theseus Framework Library Library.Concurrent FIFO

def waiting : Log Op Answer :=
  [.call false 0 123 (.push 10),.call true 0 123 .pop]

def first (t : Bool) : Log Op Answer :=
  if t then waiting ++ [.commit true 0 (.popped false 123)]
  else waiting ++ [.commit false 0 (.pushed true)]

def both := first false ++ [.commit true 0 (.popped true 10)]
def reversed := both ++ [.ret true 0 (.popped true 10),.ret false 0 (.pushed true)]
def read (h : Log Op Answer) := Protocol.replay parallel (model 1) h
def price (h : Log Op Answer) := Protocol.bill parallel (model 1) QueueCheck.rate h

theorem waitingTrace : Trace parallel (model 1) (read waiting).workers waiting [] := by
  have start := Trace.empty (c:=parallel) (d:=model 1)
  have l := start.call (t:=false) (op:=.push 10) (os:=[.pop]) rfl rfl
  exact l.call (t:=true) (op:=.pop) (os:=[.push 20]) rfl rfl

theorem noPublication :
    Protocol.Ledger parallel (model 1) (read waiting).workers waiting [] ∧
    (read waiting).current = [] ∧
    (read waiting).index true 0 = some (.called .pop 123) ∧
    waiting.countP Protocol.Counters.isCommit = 0 ∧ price waiting = 0 ∧
    remaining (read waiting).workers = 4 :=
  ⟨Protocol.issue waitingTrace,rfl,rfl,rfl,rfl,rfl⟩

theorem failed : Trace parallel (model 1) (read (first true)).workers (first true) [] :=
  by
    have step := waitingTrace.commit (y:=[]) (t:=true) (op:=.pop) (a:=.popped false 123) (z:=123) rfl rfl
    exact step

theorem failureSpent :
    Protocol.Ledger parallel (model 1) (read (first true)).workers (first true) [] ∧
    (read (first true)).index true 0 = some (.saved .pop 123 (.popped false 123) 123 false) ∧
    ((read (first true)).workers true).last = ((read waiting).workers true).last ∧
    (first true).countP Protocol.Counters.isCommit = 1 ∧ price (first true) = 1 ∧
    remaining (read (first true)).workers = 3 :=
  ⟨Protocol.issue failed,rfl,rfl,rfl,rfl,rfl⟩

theorem pushed : Trace parallel (model 1) (read (first false)).workers (first false) [10] :=
  by
    have step := waitingTrace.commit (y:=[10]) (t:=false) (op:=.push 10) (a:=.pushed true) (z:=123) rfl rfl
    exact step

theorem two : Trace parallel (model 1) (read both).workers both [] :=
  by
    have step := pushed.commit (y:=[]) (t:=true) (op:=.pop) (a:=.popped true 10) (z:=10) rfl rfl
    exact step

theorem reverseReplies : Trace parallel (model 1) (read reversed).workers reversed [] :=
  by
    have step := (two.ret (t:=true) (a:=.popped true 10) rfl).ret (t:=false) (a:=.pushed true) rfl
    exact step

theorem pendingResponses :
    Protocol.Extension (model 1) (read both)
      [.ret true 0 (.popped true 10),.ret false 0 (.pushed true)] (read reversed) ∧
    Protocol.Counters.pending Protocol.Counters.replyingTo (read both).workers = 2 ∧
    (read reversed).index false 0 = some (.saved (.push 10) 123 (.pushed true) 123 true) ∧
    (read reversed).index true 0 = some (.saved .pop 123 (.popped true 10) 10 true) ∧
    price reversed = price both ∧ price reversed = 3 :=
  ⟨(Protocol.prefixLaw (h:=both) (suffix:=[.ret true 0 (.popped true 10),
    .ret false 0 (.pushed true)]) reverseReplies).2.1,rfl,rfl,rfl,rfl,rfl⟩

/-- Equal arguments under two distinct keys. The second push fails. -/
def twins := source Setup.parallel (fun _ => [.push 10])
def pair : Log Op Answer :=
  [.call false 0 123 (.push 10),.call true 0 123 (.push 10),
   .commit true 0 (.pushed true),.commit false 0 (.pushed false)]

theorem identities :
    let out := Protocol.replay twins (model 1) pair
    Protocol.Ledger twins (model 1) out.workers pair [10] ∧
    out.index true 0 = some (.saved (.push 10) 123 (.pushed true) 123 false) ∧
    out.index false 0 = some (.saved (.push 10) 123 (.pushed false) 123 false) := by
  have begin := Trace.empty (c:=twins) (d:=model 1)
  have left := begin.call (t:=false) (op:=.push 10) (os:=[]) rfl rfl
  have right := left.call (t:=true) (op:=.push 10) (os:=[]) rfl rfl
  have won := right.commit (t:=true) (op:=.push 10) (a:=.pushed true) (z:=123) (y:=[10]) rfl rfl
  have done := won.commit (t:=false) (op:=.push 10) (a:=.pushed false)
    (z:=123) (y:=[10]) rfl rfl
  exact ⟨Protocol.issue done,rfl,rfl⟩

end ProtocolCheck.Examples
