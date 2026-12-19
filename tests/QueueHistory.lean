import Theseus.Library.Queue.History

/-! Check the reply projection and rejection of inconsistent output
values. The symbolic rule itself has no fixed length or capacity. -/
open Theseus Theseus.Library Theseus.Library.Queue.Trace

private def requests : List Op :=
  [.pop 123, .push 10, .push 20, .size, .pop 123, .pop 10, .push 30]

example : Legal 1 [] 123 requests := by
  simp [Legal,requests,Queue.Trace.allowed,current,Fifo.step,Logic.Fits]

example : ¬ Legal 1 [] 123 [.push 10, .pop 123, .pop 123] := by
  simp [Legal,Queue.Trace.allowed,current,Fifo.step]

example : budget requests = 10 := rfl

example : (history (Fifo.step 1) [] requests).1.foldl record [] =
    [boolean true, .num 10, boolean false, .num 10, boolean true, .num 1,
      boolean false, boolean true, .num 123, boolean false] := rfl

example : (history (Fifo.step 1) [] requests).2 = [30] := rfl
