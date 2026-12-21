import ProtocolPrefixCompare
import Theseus.Framework.ProtocolSchedule
import Theseus.Framework.ProtocolTotals

/-! Count a public event by its constructor and its top-level fields.
    One worker identity is supplied per event. The script, model and
    initial outputs are fixed inputs outside the event count. -/
namespace ProtocolCheck.Compressed
open Theseus Framework Library Library.Concurrent
open Theseus.Framework.Protocol Schedule Counters

variable {O A X : Type} {c : Source O A} {d : Model O A X}
    {ws : Workers O A} {x : X} {h g : Log O A} {ids : List Bool}
    {p : Program} {r : Resources X} {Q : Log O A → Int → Prop}
    {es : List Race.Event} {state : State}

def fields : Event O A → Nat
  | .call .. => 5
  | .commit .. | .ret .. => 4

def input (h : Log O A) := (h.map actor).length
def full (h : Log O A) := (h.map fields).sum

theorem breakdown (h : Log O A) :
    input h = h.countP isCall + h.countP isCommit + h.countP isRet ∧
    full h = 4 * input h + h.countP isCall := by
  unfold input full
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e h ih =>
    cases e <;> simp [List.countP_cons,fields,isCall,isCommit,isRet] at ih ⊢ <;> omega

theorem fraction (tr : Trace c d ws h x) (done : ∀ t, (ws t).complete) :
    input h = 3 * count c ∧ full h = 13 * count c ∧ full h - input h = 10 * count c := by
  obtain ⟨_,nCommit,nCall,nReturn⟩ := total (fun _ => 0) tr done
  obtain ⟨size,all⟩ := breakdown h
  omega

def read (c : Source O A) (d : Model O A X) (ids : List Bool) : Option (Log O A) :=
  (decode d (start c d) ids).map (·.log)

/-- Both directions apply to partial traces and preserve the supplied
    script. No invocation, answer, sequence or output field is supplied
    by the sequence of worker choices. -/
theorem exactRead : read c d ids = some h ↔
    h.map actor = ids ∧ ∃ ws x, Ledger c d ws h x := by
  constructor
  · unfold read
    cases hit : decode d (start c d) ids with
    | none => simp
    | some u =>
      intro e
      obtain rfl := Option.some.inj e
      obtain ⟨ledger,same,_⟩ := accepts hit
      exact ⟨same,_,_,ledger⟩
  · rintro ⟨rfl,ws,x,known⟩
    rw [read,roundTrip known.trace,Option.map_some,known.agreement.log]

theorem split (hit : read c d ids = some (h ++ g)) :
    ∃ ws x, Ledger c d ws (h ++ g) x ∧ Prefix.Report c d ws h g x ∧
      decode d (replay c d h) (g.map actor) = some (replay c d (h ++ g)) := by
  obtain ⟨_,ws,x,ledger⟩ := exactRead.mp hit
  have report := Prefix.Inferred.check (h:=h) (tail:=g) ledger.trace
  exact ⟨ws,x,ledger,report,recover report.after.extension⟩

/-- Decoding does not assert that a schedule is physically reachable.
    For *any* completed path, the current Verified interface suffices to
    identify its exact log from the worker projection. -/
theorem client (good : Verified p c d r Q)
    (path : Path p c (.boot (initial p)) (.finish h es state)) :
    Safe p c d Q (.finish h es state) ∧ ¬Race.DataRace es ∧
    read c d (h.map actor) = some h ∧
    input h = 3 * count c ∧ full h = 13 * count c ∧ full h - input h = 10 * count c := by
  obtain ⟨safe,race⟩ := good.adequacy path
  obtain ⟨ws,x,tr,done⟩ := safe.1
  exact ⟨safe,race,exactRead.mpr ⟨rfl,ws,x,issue tr⟩,fraction tr done⟩

def cell : List Bool := [false,true,false,false,true,true]
def queue : List Bool :=
  [false,true,false,false,false,false,false,true,true,true,true,true]

theorem cellRead : read Cell.config (Cell.model 0) cell = some (Prefix.cellHead ++ Prefix.cellTail) := rfl

theorem fifoRead : read FIFO.parallel (FIFO.model 1) queue =
    some (Prefix.fifoHead ++ Prefix.fifoTail) := rfl

theorem failedReply :
    let c := FIFO.parallel
    let d := FIFO.model 1
    let out := replay c d (Prefix.fifoHead ++ Prefix.fifoTail)
    let saved := Entry.saved FIFO.Op.pop 123 (Fifo.Answer.popped false 123) 123
    (replay c d Prefix.fifoHead).index true 0 = some (saved false) ∧
    out.index true 0 = some (saved true) ∧
    decode d (replay c d Prefix.fifoHead) (queue.drop 8) = some out := by
  obtain ⟨ws,x,_,report,tail⟩ := split (h:=Prefix.fifoHead) (g:=Prefix.fifoTail) fifoRead
  obtain ⟨done,closed,_⟩ := (report.preserved true 0).saved
  have : done = true := by cases done <;> first | rfl | cases closed
  rw [this] at closed
  exact ⟨rfl,closed,tail⟩

theorem exhausted (ws : Workers Unit Int) (h : Log Unit Int) (x : Int)
    (same : h.map actor = cell ++ [false]) : ¬Trace Cell.config (Cell.model 0) ws h x :=
  impossible (by rfl) same

theorem staleSequence :
    ¬∃ ws x, Trace Cell.config (Cell.model 0) ws
      (Prefix.cellHead ++ [.ret false 1 1,.commit true 0 2,.ret true 0 2]) x := by
  rintro ⟨ws,x,bad⟩
  obtain ⟨_,_,_,good⟩ := exactRead.mp cellRead
  have eq := (Schedule.unique good.trace bad rfl).1
  cases eq

#print axioms breakdown
#print axioms fraction
#print axioms exactRead
#print axioms split
#print axioms client
#print axioms cellRead
#print axioms fifoRead
#print axioms failedReply
#print axioms exhausted
#print axioms staleSequence
end ProtocolCheck.Compressed
