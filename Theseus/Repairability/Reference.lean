import Theseus.Repairability.Contract
import Theseus.Repairability.Request
import Theseus.Repairability.DiscoveryFinite

/-!
Infer labels from a reference function in the *original* translation. Discovery
may pick one evaluation order to propose a label. The certificate must check
every order, even when the reference is itself one of the editable functions.
-/
namespace Theseus.Repairability.Reference
open Lean (Json toJson fromJson?)

/-- The executable checker is only used in the proof, never in the claim. -/
theorem correct {p : Program} {qs : Cases} {arity fuel : Nat}
    (ok : qs.all (fun q => Interface.closes p arity q.2 fuel q.1) = true) :
    Correct p qs :=
  fun q h => (Interface.closes_sound (List.all_eq_true.mp ok q h)).sound

theorem coverage {xs : List (List Int)} {seed : List Int}
    (h : xs = (permutations seed).eraseDups) :
    ∀ xs' : List Int, xs' ∈ xs ↔ xs'.Perm seed := by
  intro ys
  rw [h, List.mem_eraseDups, mem_permutations_iff]

private def arguments (spec : Json) (arity : Nat) :
    Except String (List (List Int) × Option (List Int)) := do
  fields spec ["reference", "inputs", "permutations"]
  let inputs := spec.getObjVal? "inputs"
  let seed := spec.getObjVal? "permutations"
  match inputs, seed with
  | .ok a, .error _ => return (← fromJson? a, none)
  | .error _, .ok a =>
    let xs : List Int ← fromJson? a
    unless xs.length ≤ min 7 arity do throw "Permutation seed exceeds --arity"
    return ((permutations xs).eraseDups, some xs)
  | _, _ => throw "Provide either inputs or one permutations seed with reference"

structure Comparison where
  name : String
  request : Request
  seed : Option (List Int)

/-- Validate arguments before evaluating either function. The regular parser
also checks the derived labels against the entry result and edit contract. -/
def prepare (p : Program) (symbol : String) (query : Json) :
    Except String (Option Comparison) := do
  unless ["repairability", "requirements"].contains (str query "mode") do
    throw "Use reference with repairability or requirements"
  let spec := field query "request"
  let name ← resolve (field query "source") (str spec "reference")
  let ref ← findFunction p name
  let entry ← findFunction p symbol
  let depth : Nat ← fromJson? (field query "depth")
  let (xs,seed) ← arguments spec (← fromJson? (field query "arity"))
  if xs.isEmpty then throw "Provide at least one input"
  let mut cases := #[]
  for args in xs do
    let zero := obj [("args",toJson args),("expected",toJson (0 : Int))]
    let _ ← readCase entry zero
    let row ← readCase ref zero
    let some (.normal n) := run p depth (testCase name row).start | return none
    cases := cases.push (obj [("args",toJson args),("expected",toJson n)])
  let r ← parse p symbol (query.mergeObj (obj [("request",obj [("cases",.arr cases)])]))
  let tests := r.rows.map (testCase name)
  let scan := discoverActions p [] (scalarLens []) tests [(0,[])] r.limits
  -- The bounded scan checks the node budget first. Also require quietness.
  if scan.candidate.isNone || !Interface.verify p tests r.limits.arity depth then return none
  return some ⟨name,r,seed⟩

private structure Difference where
  idx : Nat
  path : List Nat
  actual : Int

/-- Also recover a concrete failing execution of the unmodified program
when one is available. The edit theorem alone does not imply such a path. -/
private def difference (p : Program) (r : Request) (scan : ActionReport) : Option Difference := do
  let .leaf t ← scan.conflict | none
  let q ← r.tests[t.idx]?
  let .normal n ← Interface.follow p r.limits.arity q.start t.tail | none
  guard (n != q.expected)
  return ⟨t.idx,t.tail,n⟩

/-- Keep the reference labels and any original counterexample in the same
public theorem as the edit result. All three use the same imported program. -/
def attach (p : Program) (c : Comparison) (result : Json) : Json := Id.run do
  if str result "status" == "unknown" then return result
  let r := c.request
  let a := r.limits.arity
  let d := r.limits.depth
  let mut coverageClaim := ""
  let mut coverageProof := ""
  if let some seed := c.seed then
    coverageClaim := "  (∀ xs : List Int, xs ∈ inputs.map Prod.fst ↔ xs.Perm " ++ reprStr seed ++ ") ∧\n"
    coverageProof := "  refine ⟨Theseus.Repairability.Reference.coverage (by decide +kernel), ?_⟩\n"
  let mut clauses := ""
  let mut proof := ""
  let mut extra := obj [("reference",toJson c.name), ("derivedCases",toJson r.rows)]
  let scan := discoverActions p [] (scalarLens []) r.tests [(0,[])] r.limits
  let mut details : List String := [s!"Reference {c.name} checked on {r.rows.length} inputs in every order."]
  if let some w := difference p r scan then
    if let some (args,z) := r.rows[w.idx]? then
      details := details ++ [s!"Input {reprStr args} can return {w.actual}. Reference requires {z}."]
      let q := reprStr (args,z)
      clauses := s!"  ({q} ∈ inputs ∧ ({w.actual} : Int) ≠ ({z}) ∧\n" ++
        s!"    Reaches p .all (entry {q}).1 (.final (.normal ({w.actual})))) ∧\n"
      proof := "  refine ⟨⟨by decide +kernel, by decide +kernel, ?_⟩, editResult⟩\n" ++
        s!"  apply Theseus.Interface.follow_sound (arity := {a}) (path := {reprStr w.path})\n" ++
        "  run_tac Theseus.closeKernelEq `original\n"
      extra := extra.mergeObj (obj [("counterexample",obj [("args",toJson args),
        ("expected",toJson z),("actual",toJson w.actual),("path",toJson w.path)])])
  else if scan.candidate.isSome && Interface.verify p r.tests a d then
    clauses := "  Correct p examples ∧\n"
    proof := "  refine ⟨?_, editResult⟩\n" ++
      s!"  apply Theseus.Repairability.Reference.correct (arity := {a}) (fuel := {d})\n" ++
      "  run_tac Theseus.closeKernelEq `originalLabels\n"
    extra := extra.mergeObj (obj [("originalMatches",.bool true)])
    details := details ++ ["The original entry agrees with the reference in every order on these inputs."]
  let prior := ((field result "details").getArr?).toOption.getD #[]
  extra := extra.mergeObj (obj [("details",.arr ((details.map toJson).toArray ++ prior))])
  let contract := (str result "spec").replace "def Claim (p : Program)" "def EditClaim (p : Program)"
  let spec := contract ++ "\nnamespace App\nopen Theseus\n" ++
    "def reference := " ++ reprStr c.name ++ "\n" ++
    "def referenceCases : Cases := inputs.map fun (args,z) =>\n" ++
    "  (.live [.invoke ⟨.int,.prvalue,reference⟩ reference (List.range args.length)]\n" ++
    "    (args.reverse.map Value.num) {},z)\n" ++
    "def Claim (p : Program) : Prop :=\n  Correct p referenceCases ∧\n" ++ coverageClaim ++ clauses ++
    "  EditClaim p\nend App\n"
  let original := (str result "proof").replace "theorem result : Claim program"
    "theorem editResult : EditClaim program"
  let script := "import Theseus.Repairability.Reference\nimport Theseus.KernelEq\n" ++ original ++
    "\nnamespace App\nset_option maxRecDepth 30000\nset_option maxHeartbeats 80000000\n" ++
    "theorem result : Claim program := by\n  refine ⟨?_, ?_⟩\n" ++
    s!"  · apply Theseus.Repairability.Reference.correct (arity := {a}) (fuel := {d})\n" ++
    "    run_tac Theseus.closeKernelEq `referenceLabels\n" ++
    coverageProof ++ (if proof.isEmpty then "  exact editResult\n" else proof) ++ "end App\n"
  return (result.mergeObj extra).mergeObj (obj [("spec",.str spec),("proof",.str script)])

end Theseus.Repairability.Reference
