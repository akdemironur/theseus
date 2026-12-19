import Theseus.Library.Concurrent.FifoRun

/-! Opt-in line protocol for the concurrent Ephyra driver. The argument
domain matches tests/concurrent.rs. Failure never emits a completion
marker. -/
open Theseus.Library.Concurrent

private def script (text : String) : Option (List FIFO.Op) := do
  guard (1 ≤ text.length ∧ text.length ≤ 3)
  text.toList.mapM fun ch => match ch with
    | '0' => some .pop
    | '1' => some (.push 1)
    | '2' => some (.push 2)
    | '3' => some (.push 3)
    | _ => none

private def protocol (args : List String) : Option (List String) := do
  let [capacity,l,r,picks] := args | none
  let some n := capacity.toNat? | none
  guard (1 ≤ n ∧ n ≤ 3 ∧ capacity = toString n)
  let left ← script l
  let right ← script r
  let cfg := {Setup.parallel with n}
  let c := FIFO.source cfg fun t => if t then right else left
  if picks = "all" then
    guard (left.length = 1 ∧ right.length = 1)
    let paths ← FIFO.enumerate c
    let traces ← paths.mapM FIFO.render
    guard (!traces.isEmpty)
    return "complete" :: traces.eraseDups
  else
    guard (picks.length = 4*(left.length+right.length))
    let choices ← picks.toList.mapM fun ch => match ch with
      | '0' => some false
      | '1' => some true
      | _ => none
    let run ← FIFO.fixed c choices
    return [← FIFO.render run]

def main (args : List String) : IO UInt32 := do
  match protocol args with
  | some lines => lines.forM IO.println; return 0
  | none =>
    IO.eprintln "Invalid FIFO request or incomplete execution."
    return 1
