import Theseus.Repairability.Search
import Theseus.Repairability.Transfer
import Theseus.Repairability.Tree

/-! Finite shared-action discovery. Each query has one answer across all
calls, tests and evaluation orders. Search results are hints for replay. -/
namespace Theseus.Repairability
open Lean (Json toJson)

private def listTerm (xs : List String) := "[" ++ String.intercalate ", " xs ++ "]"

def ConflictTree.term : ConflictTree → String
  | .leaf t =>
    let legs := listTerm (t.legs.map fun l =>
      s!"⟨{reprStr l.path}, {reprStr l.key}, {reprStr l.action}⟩")
    s!"(.leaf ⟨{t.idx}, {legs}, {reprStr t.tail}⟩)"
  | .branch k ts => s!"(.branch {reprStr k} {listTerm (ts.map ConflictTree.term)})"

def ConflictTree.toJson : ConflictTree → Json
  | .leaf t => Json.mkObj [("input", Lean.toJson t.idx), ("tail", Lean.toJson t.tail),
      ("calls", .arr <| t.legs.toArray.map fun l => Json.mkObj [
        ("key", Lean.toJson l.key), ("action", Lean.toJson l.action), ("path", Lean.toJson l.path)])]
  | .branch k ts => Json.mkObj [("key", Lean.toJson k),
      ("children", .arr (ts.map ConflictTree.toJson).toArray)]

private def ConflictTree.collect (f : Trace → List α) : ConflictTree → List α
  | .leaf t => f t
  | .branch _ ts => ts.flatMap (ConflictTree.collect f)

def ConflictTree.inputs (t : ConflictTree) := (t.collect (fun w => [w.idx])).eraseDups
def ConflictTree.keys (t : ConflictTree) := (t.collect (fun w => w.legs.map (·.key))).eraseDups

structure ActionReport where
  nodes : Nat := 0
  depth : Nat := 0
  calls : Nat := 0
  cuts : List String := []
  conflict : Option ConflictTree := none
  candidate : Option Table := none
  deriving Repr

private def ActionReport.cut (r : ActionReport) (reason : String) : ActionReport :=
  if reason ∈ r.cuts then r else { r with cuts := reason :: r.cuts }

namespace Finite

private structure Task where
  idx : Nat
  expected : Int
  state : State
  revPath : List Nat := []
  revLegs : List Leg := []
  depth : Nat := 0

private def Task.resume (w : Task) (s : State) (key : Key) (action : Act) : Task :=
  {w with
    state := s, revPath := [], depth := w.depth + 1
    revLegs := ⟨w.revPath.reverse,key,action⟩ :: w.revLegs}

private inductive Turn where
  | failure (trace : Trace)
  | choose (key : Key) (resume : Act → Option State) (w : Task) (queue : List Task)
  | done
  | unknown

private structure Request where
  p : Program
  names : List String
  lens : Lens
  domain : List Act
  limits : Limits

/-- Resolve every fixed step and already assigned call up to the next
    unknown decision. Never run the original implementation at a hole. -/
private def advance (req : Request) (table : Table) :
    Nat → List Task → ActionReport → Turn × ActionReport
  | _, [], r => (.done, r)
  | 0, _ :: _, r => (.unknown, r.cut "nodes")
  | n+1, w :: ws, r =>
    let r := {r with nodes := r.nodes+1, depth := max r.depth w.depth}
    match w.state with
    | .final (.fault (.unsupported _)) => (.unknown, r.cut "unsupported")
    | .final o =>
      if Interface.wrong w.expected o then
        (.failure ⟨w.idx,w.revLegs.reverse,w.revPath.reverse⟩, r)
      else advance req table n ws r
    | .live .. =>
      if w.depth ≥ req.limits.depth then (.unknown,r.cut "depth")
      else match req.lens w.state with
      | some (key,resume) =>
        if !entersBody req.p w.state then (.unknown,r.cut "invalid invocation") else
        let r := {r with calls := r.calls+1}
        match table.lookup key with
        | none => (.choose key resume w ws, r)
        | some act =>
          match resume act with
          | none => (.unknown,r.cut "invalid action")
          | some s => advance req table n (w.resume s key act :: ws) r
      | none =>
        if !stable req.names w.state then (.unknown, r.cut "unsupported call")
        else
          let (next,full) := successors req.p req.limits.arity w.state
          if !full then (.unknown, r.cut "arity")
          else if next.isEmpty then (.unknown, r.cut "stuck")
          else
            let more := next.zipIdx.map fun (s,i) =>
              {w with state := s, revPath := i :: w.revPath, depth := w.depth+1}
            advance req table n (more ++ ws) r

/-- Each candidate answer must survive not just its own continuation but all
    outstanding siblings. A failure independent of this answer suffices for
    all the siblings of this split. Unsupported branches never count as lost. -/
private def solve (req : Request) :
    Nat → Table → List Task → ActionReport → ActionReport
  | 0, _, _, r => r.cut "nodes"
  | fuel+1, table, tasks, prior => Id.run do
    let (turn,r) := advance req table (req.limits.nodes - prior.nodes) tasks prior
    match turn with
    | .done => return {r with candidate := some table.reverse}
    | .unknown => return r
    | .failure trace => return {r with conflict := some (.leaf trace)}
    | .choose key resume w ws =>
      let mut current := r
      let mut children := []
      for act in req.domain do
        let some s := resume act
          | current := current.cut "invalid action"; continue
        let child := solve req fuel ((key,act) :: table) (w.resume s key act :: ws) current
        if child.candidate.isSome then return child
        current := {child with conflict := none}
        if let some t := child.conflict then
          if !t.keys.contains key then return child
          children := t :: children
        if current.nodes ≥ req.limits.nodes then break
      if children.length == req.domain.length then
        return {current with conflict := some (.branch key children.reverse)}
      return if current.nodes ≥ req.limits.nodes then current.cut "nodes" else current

end Finite

def discoverActions (p : Program) (editable : List String) (lens : Lens)
    (tests : List Interface.Test) (domain : List Act) (limits : Limits := {}) : ActionReport :=
  if tests.isEmpty then {cuts := ["empty input domain"]}
  else if domain.isEmpty then {cuts := ["empty action domain"]}
  else
    let tasks := tests.zipIdx.map fun (q,i) =>
      {idx := i, expected := q.expected, state := q.start : Finite.Task}
    Finite.solve ⟨p,editable,lens,domain,limits⟩ (limits.nodes+1) [] tasks {}

end Theseus.Repairability
