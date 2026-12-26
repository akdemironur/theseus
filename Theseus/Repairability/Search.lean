import Theseus.Interface.Execution
import Theseus.Repairability.Call
import Theseus.Repairability.Transfer
import Lean.Data.Json

/-! Search proposes prefixes and continuations. Only replay in the C++ model
    can establish a conflict. In particular, a budget cut is never a proof. -/
namespace Theseus.Repairability
open Lean (Json toJson)

structure Limits where
  arity : Nat := 4
  depth : Nat := 256
  nodes : Nat := 200000
  deriving Repr, Lean.ToJson

structure Probe where
  idx : Nat
  path : List Nat
  key : Key
  expected : Int
  site : String
  tail : List Nat
  deriving Repr, Lean.ToJson

structure Report where
  nodes : Nat := 0
  depth : Nat := 0
  calls : Nat := 0
  cuts : List String := []
  conflict : Option (Probe × Probe) := none
  rows : Array Probe := #[]
  reached : Array Probe := #[]
  deriving Repr, Lean.ToJson

private def sourceSite : State → String
  | .live (.invoke i .. :: _) _ _ => i.atLoc
  | .live (.eval (.call i _ _) :: _) _ _ => i.atLoc
  | .live (.eval (.binary i _ ..) :: _) _ _ => i.atLoc
  | _ => ""

def Probe.forks (w : Probe) (p : Program) (tests : List Interface.Test)
    (arity : Nat) : Json := Id.run do
  let some q := tests[w.idx]? | return .arr #[]
  let mut s := q.start
  let mut out := #[]
  for (branch,n) in w.path.zipIdx do
    let next := (successors p arity s).1
    let some t := next[branch]? | break
    if next.length > 1 then
      out := out.push <| Json.mkObj [("step",toJson n), ("site",toJson (sourceSite s)),
        ("branch",toJson branch), ("arity",toJson next.length)]
    s := t
  return .arr out

private def Report.cut (r : Report) (reason : String) : Report :=
  if reason ∈ r.cuts then r else { r with cuts := reason :: r.cuts }

private structure Scan where
  report : Report := {}
  first : Std.HashMap Key Probe := {}
  seen : Std.HashSet (Nat × Key) := {}

private def Scan.add (s : Scan) (w : Probe) : Scan := Id.run do
  if s.seen.contains (w.idx,w.key) then return s
  let mut r := {s.report with rows := s.report.rows.push w}
  let first := s.first[w.key]?
  if let some prior := first then
    if r.conflict.isNone && prior.expected != w.expected then
      r := {r with conflict := some (prior,w)}
  return ⟨r,if first.isSome then s.first else s.first.insert w.key w,s.seen.insert (w.idx,w.key)⟩

private structure Work where
  s : State
  revPath : List Nat := []
  probe : Option Probe := none

/-- Only stack-preserving instructions after a call. The checker subsequently
    proves the final outcome for a *variable* answer, not just the sample 0. -/
private def identityTail : Code → Bool
  | [] | .jump .ret :: _ | .leave :: _ | .expire :: _ | .barrier :: _ => true
  | _ => false

/-- Check the actual invocation setup, without executing the old body.
    A fault at argument binding cannot serve as a witness of information loss. -/
def entersBody (p : Program) : State → Bool
  | .live (.invoke i f order :: k) vs m =>
    !isVirtual f && (invoke p i f order k vs m matches .live ..)
  | _ => false

private def visit (p : Program) (editable : List String) (lens : Lens) (prefixOnly : Bool) (lim : Limits)
    (idx : Nat) (expected : Int) : Nat → List Work → Scan → Scan
  | _, [], a => a
  | 0, _ :: _, a => {a with report := a.report.cut "nodes"}
  | n+1, w :: rest, a =>
    let d := w.revPath.length + (w.probe.map (·.path.length)).getD 0
    let r := {a.report with nodes := a.report.nodes+1, depth := max d a.report.depth}
    let go := fun pending report =>
      visit p editable lens prefixOnly lim idx expected n pending {a with report := report}
    match w.s with
    | .final (.normal 0) =>
      let a := {a with report := r}
      let a := match w.probe with
        | none => a
        | some probe => a.add {probe with tail := w.revPath.reverse}
      visit p editable lens prefixOnly lim idx expected n rest a
    | .final (.fault (.unsupported _)) => go rest (r.cut "unsupported")
    | .final _ => go rest r
    | .live k .. =>
      if d ≥ lim.depth then go rest (r.cut "depth")
      else if w.probe.isSome && !identityTail k then go rest (r.cut "non-identity continuation")
      else match lens w.s with
      | some (key,resume) =>
        if !entersBody p w.s then go rest (r.cut "invalid invocation") else
        let r := {r with calls := r.calls+1}
        let probe := Probe.mk idx w.revPath.reverse key expected (sourceSite w.s) []
        if prefixOnly then go rest {r with reached := r.reached.push probe}
        else match resume (0,[]) with
        | none => go rest (r.cut "invalid action")
        | some s => go (⟨s,[],some probe⟩ :: rest) r
      | none =>
        if !stable editable w.s then go rest (r.cut "unsupported call") else
        let (next,full) := successors p lim.arity w.s
        let r := if full then r else r.cut "arity"
        let r := if next.isEmpty then r.cut "stuck" else r
        let tasks := next.zipIdx.map fun (s,i) => {w with s,revPath := i :: w.revPath}
        go (tasks ++ rest) r

/-- Search all permitted argument orders until the first editable invocation
    on each path. Keys omit the caller, the source site, and evaluation order. -/
def discover (p : Program) (editable : List String) (tests : List Interface.Test)
    (limits : Limits := {}) (observe : Option Lens := none) (prefixOnly := false) : Report := Id.run do
  if tests.isEmpty then return ({} : Report).cut "empty input domain"
  let view := observe.getD (scalarLens editable)
  let mut a : Scan := {}
  for (q,i) in tests.zipIdx do
    a := visit p editable view prefixOnly limits i q.expected
      (limits.nodes - a.report.nodes) [{s := q.start}] a
    if a.report.cuts.contains "nodes" then break
  return a.report

end Theseus.Repairability
