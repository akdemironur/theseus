import Theseus.Interface.Execution

/-! Untrusted discovery. A trace contains the successor index at every step.
The first index is the fixed interpreter's order. Only Execution.lean
turns a submitted path or depth into evidence. -/
namespace Theseus.Interface

structure Scan where
  nodes : Nat := 0
  leaves : Nat := 0
  forks : Nat := 0
  depth : Nat := 0
  cuts : List String := []
  first : Option Outcome := none
  failure : Option (List Nat × Outcome) := none

private def Scan.cut (r : Scan) (reason : String) : Scan :=
  if reason ∈ r.cuts then r else { r with cuts := reason :: r.cuts }

private structure Work where
  state : State
  path : List Nat

/-- Keep looking after a cut. A sibling can still supply a counterexample.
The depth budget counts transitions. A final state at the bound counts. -/
def scan (p : Program) (q : Test) (arity fuel limit : Nat) : Scan :=
  visit limit [⟨q.start, []⟩] {}
where
  visit : Nat → List Work → Scan → Scan
    | _, [], r => r
    | 0, _ :: _, r => r.cut "nodes"
    | budget+1, ⟨s, path⟩ :: rest, old =>
      let r := {old with nodes := old.nodes+1, depth := max old.depth path.length}
      match s with
      | .final o =>
        let r := {r with leaves := r.leaves+1, first := r.first.orElse fun _ => some o}
        if wrong q.expected o then {r with failure := some (path.reverse, o)}
        else match o with
          | .fault (.unsupported _) => visit budget rest (r.cut "unsupported")
          | _ => visit budget rest r
      | .live .. =>
        if path.length ≥ fuel then visit budget rest (r.cut "depth")
        else
          let (next, full) := successors p arity s
          let r := if full then r else r.cut "arity"
          let r := if next.isEmpty then r.cut "stuck" else r
          let r := if next.length > 1 then {r with forks := r.forks+1} else r
          let r := if next.all (fun u => (RollbackTrace.observe s u).isEmpty)
                   then r else r.cut "lifetime event"
          let work := next.zipIdx.map fun (t,i) => Work.mk t (i :: path)
          visit budget (work ++ rest) r

end Theseus.Interface
