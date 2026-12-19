import Theseus.Applications.Series.Interface
import Theseus.Applications.HistoryGuard
import Theseus.Library.Mini.HistoryProgram

/-! No linked implementations or prior proofs of either caller are in scope. -/
open Theseus Framework Library.Mini Logic Applications

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {c d : Caller.Views} {src : Append.SourceView}

/--
error: unsolved goals
case «examples/library/history.cpp:19:10 missing compatible companion»
c d : Caller.Views
src : Append.SourceView
ops : Caller.Spec historyProgram c
other : History.Spec historyProgram d.v d.pv src
⊢ VerifiedMain historyProgram (fun x => x = 19) fun x => False
-/
#guard_msgs in
example (ops : Caller.Spec historyProgram c)
    (other : History.Spec historyProgram d.v d.pv src) :
    VerifiedMain historyProgram (· = 19) (fun _ => False) := by
  cpp_client

/--
error: unsolved goals
case «examples/library/history.cpp:19:10 ambiguous contracts»
c d : Caller.Views
src : Append.SourceView
ops : Caller.Spec historyProgram c
first second : History.Spec historyProgram c.v c.pv src
⊢ VerifiedMain historyProgram (fun x => x = 19) fun x => False
-/
#guard_msgs in
example (ops : Caller.Spec historyProgram c)
    (first second : History.Spec historyProgram c.v c.pv src) :
    VerifiedMain historyProgram (· = 19) (fun _ => False) := by
  cpp_client

example (ops : Caller.Spec historyGuard c)
    (language : History.Spec historyGuard c.v c.pv src)
    (z : Int) (known : 41 = z) :
    VerifiedMain historyGuard (· = z) (fun _ => False) := by
  cpp_client
  exact known

/--
error: unsolved goals
case answer.«tests/framework/history_guard.cpp:16:12»
c d : Caller.Views
src : Append.SourceView
ops : Caller.Spec historyGuard c
language : History.Spec historyGuard c.v c.pv src
⊢ Companion.Interface.answer (Framework.checked (Companion.read Caller.Spec historyGuard) ⋯) = 9
-/
#guard_msgs in
example (ops : Caller.Spec historyGuard c)
    (language : History.Spec historyGuard c.v c.pv src) :
    VerifiedMain historyGuard (· = 9) (fun _ => False) := by
  cpp_client
