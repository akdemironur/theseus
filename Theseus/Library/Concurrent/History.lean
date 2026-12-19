import Theseus.Library.QueueAPI

/-! Interface between instrumented machine executions and FIFO histories.
The event log is chronological. Each thread starts at sequence number zero
and may have at most one outstanding invocation. -/
namespace Theseus.Library.Concurrent.History

abbrev Op := Fifo.Request Int
abbrev Answer := Fifo.Answer Int

structure Id where
  tid : Nat
  seq : Nat
  deriving DecidableEq, Repr

inductive Event where
  | call (id : Id) (op : Op)
  | commit (id : Id) (answer : Answer)
  | ret (id : Id) (answer : Answer)
  deriving DecidableEq

def Event.id : Event → Id
  | .call i _ | .commit i _ | .ret i _ => i

abbrev Log := List Event

inductive Cursor where
  | idle (seq : Nat)
  | called (seq : Nat) (op : Op)
  | committed (seq : Nat) (op : Op) (answer : Answer)
  deriving DecidableEq

def advance (c : Cursor) : Event → Cursor
  | .call i o => .called i.seq o
  | .commit i a => match c with
    | .called _ o => .committed i.seq o a
    | _ => c
  | .ret i _ => .idle (i.seq + 1)

def cursor (h : Log) (tid : Nat) : Cursor :=
  h.foldl (fun c e => if e.id.tid = tid then advance c e else c) (.idle 0)

variable {h : Log} {tid : Nat} {i : Id} {o : Op} {a : Answer} {e : Event}

@[simp] theorem cursor_empty : cursor [] tid = .idle 0 := rfl

@[simp] theorem cursor_other (ne : e.id.tid ≠ tid) :
    cursor (h ++ [e]) tid = cursor h tid := by
  simp [cursor,ne]

@[simp] theorem cursor_call :
    cursor (h ++ [.call i o]) i.tid = .called i.seq o := by
  simp [cursor,Event.id,advance]

@[simp] theorem cursor_commit (called : cursor h i.tid = .called i.seq o) :
    cursor (h ++ [.commit i a]) i.tid = .committed i.seq o a := by
  simp [cursor] at called
  simp only [cursor,List.foldl_append,List.foldl_cons,List.foldl_nil,called]
  simp [Event.id,advance]

@[simp] theorem cursor_ret :
    cursor (h ++ [.ret i a]) i.tid = .idle (i.seq + 1) := by
  simp [cursor,Event.id,advance]

/-- Per-thread, single outstanding call. Returning advances the local
sequence counter. Other threads' steps leave this cursor unchanged. -/
inductive Protocol : Log → Prop
  | empty : Protocol []
  | call {h : Log} {i : Id} {o : Op} :
    Protocol h → cursor h i.tid = .idle i.seq →
    Protocol (h ++ [.call i o])
  | commit {h : Log} {i : Id} {o : Op} {a : Answer} :
    Protocol h → cursor h i.tid = .called i.seq o →
    Protocol (h ++ [.commit i a])
  | ret {h : Log} {i : Id} {o : Op} {a : Answer} :
    Protocol h → cursor h i.tid = .committed i.seq o a →
    Protocol (h ++ [.ret i a])

/-- The implementation supplies a sequential contract application at a
concrete point in each invocation. Calls and returns preserve contents. -/
inductive Schedule (n : Nat) : Log → List Int → List Int → Prop
  | empty {xs} : Schedule n [] xs xs
  | call {h start xs i o} :
    Schedule n h start xs → Schedule n (h ++ [.call i o]) start xs
  | commit {h start xs ys} {i : Id} {o : Op} {a : Answer} :
    Schedule n h start xs → cursor h i.tid = .called i.seq o →
    Fifo.step n xs o = (a,ys) →
    Schedule n (h ++ [.commit i a]) start ys
  | ret {h start xs i a} :
    Schedule n h start xs → Schedule n (h ++ [.ret i a]) start xs

end Theseus.Library.Concurrent.History
