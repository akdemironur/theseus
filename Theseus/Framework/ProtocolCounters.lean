import Theseus.Library.Concurrent.Protocol

/-! Unit signed counter synthesis. Enumerate x - y - z = 0 over
    elementary counters, with y before z in the public enumeration.
    Test initialization and the increments of each trace constructor.
    Soundness is by induction on the original trace, for any candidate. -/
namespace Theseus.Framework.Protocol.Counters
open Library.Concurrent

inductive Axis where
  | calls | commits | returns | waiting | replying | due | total | left | right
  deriving DecidableEq, Repr

open Axis

abbrev Row := Axis → Int

structure Law where
  pos : Axis
  sub : Axis
  last : Axis
  deriving DecidableEq, Repr

def Law.eval (e : Law) (v : Row) := v e.pos - v e.sub - v e.last

def axes := [calls,commits,returns,waiting,replying,due,total,left,right]

def pairs : List Axis → List (Axis × Axis)
  | [] => []
  | a :: rest => rest.map (a,·) ++ pairs rest

def candidates : List Law := axes.flatMap fun x =>
  (pairs axes).filterMap (fun (y,z) => if x = y ∨ x = z then none else some ⟨x,y,z⟩)

def init : Row
  | due | total => 1
  | _ => 0

def call : Row
  | calls | waiting => 1
  | _ => 0

def commit : Row
  | commits | replying => 1
  | due | waiting => -1
  | _ => 0

def ret (t : Bool) : Row
  | returns => 1
  | replying => -1
  | left => if t then 0 else 1
  | right => if t then 1 else 0
  | _ => 0

def test (e : Law) : Bool := [init,call,commit,ret false,ret true].all (fun v => e.eval v == 0)
def generated := candidates.filter test

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {op : O} {os : List O} {a : A} {z : Int}
  {t : Bool} {x : X} {h : Log O A}

def isCall : Event O A → Bool | .call .. => true | _ => false
def isCommit : Event O A → Bool | .commit .. => true | _ => false
def isRet : Event O A → Bool | .ret .. => true | _ => false

def waitingFor : PC O A → Nat | .wait _ => 1 | _ => 0
def replyingTo : PC O A → Nat | .reply _ => 1 | _ => 0

def pending (f : PC O A → Nat) (ws : Workers O A) := f (ws false).pc + f (ws true).pc

def count (c : Source O A) := (c.scripts false).length + (c.scripts true).length

def row (c : Source O A) (ws : Workers O A) (h : Log O A) : Row
  | calls => h.countP isCall
  | commits => h.countP isCommit
  | returns => h.countP isRet
  | waiting => pending waitingFor ws
  | replying => pending replyingTo ws
  | due => remaining ws
  | total => count c
  | left => (ws false).seq
  | right => (ws true).seq

def add (u v : Row) : Row := fun a => u a + v a

theorem base : row c c.workers [] = fun a => init a * count c := by
  funext i
  cases i <;> simp [row,init,count,Source.workers,pending,waitingFor,replyingTo,remaining,Worker.due]

theorem request (pc : (ws t).pc = .idle) (todo : (ws t).todo = op :: os) :
    row c (update ws t ((ws t).invoke op)) (h ++ [.call t (ws t).seq (ws t).last op]) =
      add (row c ws h) call := by
  have unchanged := remaining_call pc todo
  funext i
  cases i
  case due => simp only [row,add,call]; omega
  all_goals cases t <;>
    simp [add,row,call,pending,List.countP_append,isCall,isCommit,isRet,update,
      Worker.invoke,pc,waitingFor,replyingTo] <;> omega

theorem publish (pc : (ws t).pc = .wait op) :
    row c (update ws t ((ws t).save a z)) (h ++ [.commit t (ws t).seq a]) =
      add (row c ws h) commit := by
  have less := remaining_wait pc a z
  funext i
  cases i
  case due => simp only [row,add,commit]; omega
  all_goals cases t <;>
    simp [add,row,commit,pending,List.countP_append,isCall,isCommit,isRet,update,
      Worker.save,pc,waitingFor,replyingTo] <;> omega

theorem reply (pc : (ws t).pc = .reply a) :
    row c (update ws t (ws t).resume) (h ++ [.ret t (ws t).seq a]) = add (row c ws h) (ret t) := by
  have unchanged := remaining_ret pc
  funext i
  cases i
  case due => simp only [row,add,ret]; omega
  all_goals cases t <;>
    simp [add,row,ret,pending,List.countP_append,isCall,isCommit,isRet,update,
      Worker.resume,pc,waitingFor,replyingTo] <;> omega


theorem Law.sum (e : Law) (u v : Row) : e.eval (add u v) = e.eval u + e.eval v := by
  unfold Law.eval add
  omega

theorem Law.sound (e : Law) (accepted : test e) (trace : Trace c d ws h x) :
    e.eval (row c ws h) = 0 := by
  simp [test] at accepted
  obtain ⟨start,onCall,onCommit,leftRet,rightRet⟩ := accepted
  induction trace with
  | empty =>
    rw [base]
    unfold Law.eval at start ⊢
    rw [← Int.sub_mul,← Int.sub_mul,start,Int.zero_mul]
  | call _ pc todo ih => rw [request pc todo,e.sum,ih,onCall,Int.zero_add]
  | commit _ pc _ ih => rw [publish pc,e.sum,ih,onCommit,Int.zero_add]
  | @ret _ _ _ t _ _ pc ih =>
    rw [reply pc,e.sum,ih,Int.zero_add]
    cases t <;> assumption

/-- Exhaustive result, not the list used to drive the search. -/
theorem inventory : candidates.length = 252 ∧ generated =
    [⟨calls,commits,waiting⟩, ⟨commits,returns,replying⟩, ⟨returns,left,right⟩,
      ⟨total,commits,due⟩] := by decide +kernel

structure Equations (c : Source O A) (ws : Workers O A) (h : Log O A) : Prop where
  calls : h.countP isCall = h.countP isCommit + pending waitingFor ws
  commits : h.countP isCommit = h.countP isRet + pending replyingTo ws
  total : h.countP isCommit + remaining ws = count c
  returns : h.countP isRet = (ws false).seq + (ws true).seq

theorem infer (trace : Trace c d ws h x) : Equations c ws h := by
  have all : ∀ e ∈ generated, Law.eval e (row c ws h) = 0 :=
    fun e mem => e.sound (List.mem_filter.mp mem).2 trace
  rw [inventory.2] at all
  simp only [List.forall_mem_cons,Law.eval,row] at all
  constructor <;> omega

#print axioms infer
end Theseus.Framework.Protocol.Counters
