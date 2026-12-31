import Theseus.Grouping.Emit
import Theseus.Repairability.Reference
import Theseus.Repairability.Localization
import Theseus.Repairability.Requirements
import Theseus.Repairability.Pairs
import Theseus.Repairability.MemoryCandidate
import Theseus.Repairability.Finite
import Theseus.Repairability.DiscoveryFinite
import Theseus.Repairability.Symbolic

/-! Discovery and certificate printing. Every positive result checks an
    actual replacement. A search cutoff never licenses a theorem. -/
namespace Theseus.Repairability
open Lean (Json toJson)

def preamble := "import Spec\nimport Theseus.Repairability.Pairs\n\n" ++
  "namespace App\nopen Theseus.Repairability\n" ++
  "set_option maxRecDepth 16000\nset_option maxHeartbeats 25000000\n\n" ++
  "theorem result : Claim program := by\n  apply ruleOut\n  intro d\n"

private def proofLine (id : String) (w : Probe) (arity : Nat) :=
  s!"  have {id} := direct (arity := {arity}) (z := ({w.expected})) d {w.idx} " ++
  s!"{reprStr w.path} {reprStr w.tail} {reprStr w.key} (by intro n; run_tac Theseus.closeKernelEq `path)\n"

def pairProof (a b : Probe) (arity : Nat) :=
  preamble ++ proofLine "ha" a arity ++ proofLine "hb" b arity ++
  "  exact (by decide : (" ++ toString a.expected ++ " : Int) ≠ (" ++ toString b.expected ++
  " : Int)) (ha.symm.trans hb)\nend App\n"

/-- Greedy packing only proposes a bound. Disjointness and every outcome
    obligation are part of the certificate. No maximum-matching claim. -/
private def packing (r : Request) (scan : Report) : List (Probe × Probe) := Id.run do
  let mut table : Std.HashMap Key Probe := {}
  let mut used : Std.HashSet (List Int) := {}
  let mut found := []
  for w in scan.rows do
    let args := (r.rows[w.idx]?.getD ([],0)).1
    if used.contains args then continue
    if let some v := table[w.key]? then
      let prior := (r.rows[v.idx]?.getD ([],0)).1
      if !used.contains prior then
        if v.expected != w.expected then
          found := (v,w) :: found
          used := (used.insert prior).insert args
        continue
    table := table.insert w.key w
  return found.reverse

private def boundProof (r : Request) (ps : List (Probe × Probe)) : String × String :=
  let rows := ps.map fun (a,b) => (r.rows[a.idx]?.getD ([],0), r.rows[b.idx]?.getD ([],0))
  let paths := ps.map fun (a,b) =>
    s!"⟨{reprStr a.key},{reprStr a.path},{reprStr a.tail},{reprStr b.path},{reprStr b.tail}⟩"
  let spec := baseStatement r ++
    "def pairs : List ((List Int × Int) × (List Int × Int)) := " ++ reprStr rows ++ "\n" ++
    "def Claim (p : Program) : Prop :=\n" ++
    "  pairs.length = " ++ toString rows.length ++ " ∧\n" ++
    "  (pairs.flatMap fun x => [x.1.1,x.2.1]).Nodup ∧\n" ++
    "  (∀ x ∈ pairs, x.1 ∈ inputs ∧ x.2 ∈ inputs) ∧\n" ++
    "  ∀ x ∈ pairs, Impossible p editable [entry x.1,entry x.2] boundary (fun a => a.2 = [])\nend App\n"
  let proof := "import Spec\nimport Theseus.Repairability.Pairs\n\n" ++
    "namespace App\nopen Theseus.Repairability\n" ++
    "set_option maxRecDepth 30000\nset_option maxHeartbeats 80000000\n" ++
    "def paths : List PairPath := [" ++ String.intercalate ",\n " paths ++ "]\n" ++
    "theorem result : Claim program := by\n" ++
    "  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩\n" ++
    "  apply pairs_sound " ++ toString r.limits.arity ++ " (pairs.zip paths) (by rfl) (by decide +kernel)\n" ++
    "  intro n\n  run_tac Theseus.closeKernelEq `paths\nend App\n"
  (spec,proof)

def directReport (p : Program) (r : Request) (scan : Report) : Json := Id.run do
  let stats := obj [("editable",toJson r.names),("cases",toJson r.tests.length),
    ("nodes",toJson scan.nodes),("calls",toJson scan.calls),("cuts",toJson scan.cuts)]
  let some (a,b) := scan.conflict | return stats.mergeObj <| obj [
    ("status",.str "unknown"),("message",.str "No certified conflict. This does not establish repairability.")]
  let evidence := fun w : Probe =>
    (toJson w).mergeObj (obj [("input",toJson (r.rows[w.idx]?.map Prod.fst)),
      ("forks",w.forks p r.tests r.limits.arity)])
  let ps := if r.bound then packing r scan else []
  let (spec,proof) := if ps.isEmpty then (statement r,pairProof a b r.limits.arity) else boundProof r ps
  return stats.mergeObj <| obj [("status",.str "impossible"),
    ("method",.str "direct"), ("minimumFailures",toJson (max 1 ps.length)), ("disjointPairs",toJson (ps.map fun (l,r) => (l.idx,r.idx))),
    ("message",.str "No admissible replacement can meet all labeled cases."),
    ("details",toJson [s!"Same observation for {a.key.1} {reprStr a.key.2}",
      s!"Case {a.idx} needs {a.expected}, case {b.idx} needs {b.expected}."]),
    ("conflict",.arr #[evidence a,evidence b]), ("spec",.str spec), ("proof",.str proof)]

private def unknown (msg : String) (cuts : List String := []) : Json :=
  obj [("status",.str "unknown"),("message",.str msg),("cuts",toJson cuts)]

private def finiteProof (r : Request) (tree : ConflictTree) :=
  "import Spec\nimport Theseus.Repairability.Finite\n\nnamespace App\nopen Theseus.Repairability\n" ++
  "set_option maxRecDepth 16000\nset_option maxHeartbeats 50000000\n" ++
  "def obstruction : ConflictTree := " ++ tree.term ++ "\n\n" ++
  "theorem result : Claim program := by\n" ++
  s!"  apply noTable {r.limits.arity} {tree.keys.length + 1} obstruction\n" ++
  "  decide +kernel\nend App\n"

private def candidateProof (r : Request) (t : Table) (fallback : Act) :=
  let legal := if r.domain.isSome then "finiteLegal_sound" else "scalarLegal_sound"
  "import Spec\nimport Theseus.Repairability.Candidate\nnamespace App\n" ++
  "open Theseus.Repairability\nset_option maxRecDepth 16000\nset_option maxHeartbeats 50000000\n" ++
  "theorem result : Claim program := by\n" ++
  "  apply Candidate.verified (names := editable) (t := " ++ reprStr t ++
  ") (fallback := " ++ reprStr fallback ++ s!") (arity := {r.limits.arity}) (fuel := {r.limits.depth})\n" ++
  "  · apply Candidate." ++ legal ++ "\n    decide +kernel\n  · decide +kernel\nend App\n"

def candidateReport (p : Program) (r : Request) (t : Table) : Json := Id.run do
  let fallback := ((r.domain.getD []).head?).getD (0,[])
  let qs := r.tests.map fun q => (q.start,q.expected)
  let passes := fun patched => Candidate.verify patched r.names r.view qs t fallback
    r.limits.arity r.limits.depth
  let candidates := if r.names.isEmpty then [] else match r.memory with
    | none => (Candidate.build p r.names t fallback).toOption.toList
    | some fp => memoryCandidates p r.names fp t fallback
  let candidate := candidates.find? fun c => passes (replaceBodies p r.names c.replacement)
  if candidate.isNone && !passes p then
    return unknown "No concrete body passed complete replay within the limits."
  let definition := (candidate.map (·.definitionText)).getD ""
  let claim := if candidate.isSome then
      "  let patched := replaceBodies p editable replacement\n" else "  let patched := p\n"
  let spec := baseStatement r ++ declaration r ++ definition ++
    "def Claim (p : Program) : Prop :=\n" ++ claim ++
    "  Admissible patched examples boundary allowed ∧ Correct patched examples\nend App\n"
  let result := obj [("status",.str "verified_repair"), ("spec",.str spec),
    ("proof",.str (candidateProof r t fallback)),("table",toJson t)]
  let some c := candidate | return result.mergeObj <| obj [("unchanged",.bool true),
    ("message",.str "The original body satisfies the edit contract and all listed cases in every order.")]
  return result.mergeObj <| obj [("candidateSource",.str c.source),
    ("message",.str "Concrete replacement verified for all orders of the listed cases."),
    ("details",toJson ["The checked body is the AST in Spec.lean. candidate.cpp is a source preview."])]

def finiteReport (p : Program) (r : Request) (domain : List Act) : Json := Id.run do
  let scan := discoverActions p r.names r.view r.tests domain r.limits
  let summary := obj [("method",.str "finite"),("nodes",toJson scan.nodes),
    ("calls",toJson scan.calls),("cuts",toJson scan.cuts),("actions",toJson domain)]
  if let some tree := scan.conflict then
    return summary.mergeObj <| obj [("status",.str "impossible"),
      ("message",.str "No shared responses in the declared action domain meet all cases."),
      ("details",toJson [s!"Cases {reprStr tree.inputs}, actions {reprStr domain}"]),
      ("conflict",tree.toJson),("inputs",toJson tree.inputs),("spec",.str (statement r)),
      ("proof",.str (finiteProof r tree))]
  if let some table := scan.candidate then
    return summary.mergeObj (candidateReport p r table)
  return summary.mergeObj (unknown "Incomplete search over the requested responses." scan.cuts)

private def equations (r : Request) (rows : List Equation) (proof : String) :=
  obj [("method",.str "symbolic"),("status",.str "impossible"),
    ("message",.str "No integer response satisfies the signed arithmetic continuations."),
    ("details",toJson (rows.map fun w =>
      s!"Case {w.idx} requires {w.expression} = {w.expected} for {reprStr w.key}.")),
    ("conflict",toJson rows),("spec",.str (statement r)),("proof",.str proof)]

private def baseline (p : Program) (r : Request) : Json := Id.run do
  let scan := discoverActions p [] r.view r.tests [(0,[])] r.limits
  if let some (.leaf t) := scan.conflict then
    let proof := "import Spec\nimport Theseus.Repairability.Finite\nnamespace App\n" ++
      "open Theseus.Repairability\nset_option maxRecDepth 20000\nset_option maxHeartbeats 50000000\n" ++
      "theorem result : Claim program := by\n" ++
      s!"  apply fixedPath {r.limits.arity} ⟨{t.idx},[],{reprStr t.tail}⟩\n" ++
      "  decide +kernel\nend App\n"
    return obj [("method",.str "baseline"), ("status",.str "impossible"), ("spec",.str (statement r)),
      ("proof",.str proof), ("message",.str s!"The unchanged program fails case {t.idx}.")]
  if scan.candidate.isSome then return candidateReport p r []
  return unknown "Could not decide the unchanged program." scan.cuts

private def search (p : Program) (r : Request) : Json := Id.run do
  let basic := obj [("editable",toJson r.names),("cases",toJson r.tests.length)]
  if r.names.isEmpty then return basic.mergeObj (baseline p r)
  if let some domain := r.domain then return basic.mergeObj (finiteReport p r domain)
  let scan := discover p r.names r.tests r.limits (some r.view)
  if scan.conflict.isSome then return directReport p r scan
  if r.bound then return directReport p r scan
  let mut table : Table := []
  for w in scan.rows do
    if (table.lookup w.key).isNone then table := (w.key,w.expected,[]) :: table
  let mut cuts := scan.cuts
  if scan.cuts.contains "non-identity continuation" then
    let sym := discoverSymbolic p r.names r.view r.tests r.limits
    if let some a := sym.single then
      return basic.mergeObj (equations r [a] (symbolicSingleProof a r.limits.arity))
    if let some (a,b) := sym.conflict then
      return basic.mergeObj (equations r [a,b] (symbolicProof a b r.limits.arity))
    for w in sym.rows do
      if let some n := w.required then
        if (table.lookup w.key).isNone then table := (w.key,n,[]) :: table
    cuts := (cuts ++ sym.cuts).eraseDups
  if !table.isEmpty && !cuts.any (["nodes","depth","arity"].contains ·) then
    let res := candidateReport p r table
    if str res "status" == "verified_repair" then return basic.mergeObj res
  return basic.mergeObj (unknown "No certified conflict or verified replacement." cuts)

/-- Try a constant replacement to rule out vacuity. This proof is
    independent of the impossibility argument. A failed check leaves the
    conditional theorem intact and is explicitly reported. -/
private def witness (p : Program) (r : Request) (result : Json) : Option Json := do
  guard (!r.bound)
  let a := ((r.domain.getD []).head?).getD (0,[])
  let c ← match r.memory with
    | none => Candidate.constant p r.names a
    | some fp => (memoryCandidates p r.names fp [(((← r.names.head?),[]),a)] a).head?
  let patched := replaceBodies p r.names c.replacement
  let qs := r.tests.map fun q => (q.start,q.expected)
  guard (inhabited patched qs r.view (fun _ => a) r.limits.arity r.limits.depth)
  let spec := baseStatement r ++ declaration r ++ c.definitionText ++
    "def Claim (p : Program) : Prop :=\n" ++
    "  Impossible p editable examples boundary allowed ∧\n" ++
    "  Admissible (replaceBodies p editable replacement) examples boundary allowed\nend App\n"
  let main := (str result "proof").replace "theorem result : Claim program"
    "theorem refuted : Impossible program editable examples boundary allowed"
  let proof := "import Theseus.Repairability.Inhabited\n" ++ main ++
    "\nnamespace App\nopen Theseus.Repairability\n" ++
    "set_option maxRecDepth 20000\nset_option maxHeartbeats 50000000\n" ++
    "theorem result : Claim program := by\n  refine ⟨refuted, ?_⟩\n" ++
    s!"  apply inhabited_sound (policy := fun _ => {reprStr a})" ++
    s!" (arity := {r.limits.arity}) (fuel := {r.limits.depth})\n" ++
    "  · intro key\n    unfold allowed\n    decide +kernel\n  · decide +kernel\nend App\n"
  return result.mergeObj (obj [("spec",.str spec),("proof",.str proof),("inhabited",.bool true)])

private def certify (p : Program) (r : Request) (res : Json) : Json := Id.run do
  if str res "status" != "impossible" then return res
  if let some w := witness p r res then return w
  return res.mergeObj <| obj [("inhabited",.null),("message",.str (str res "message" ++
    " Conditional on the edit contract. Existence of an admissible body was not checked."))]

def report (p : Program) (r : Request) := certify p r (search p r)

private def localize (p : Program) (r : Request) : Json :=
  if r.names.length > 5 then unknown "Select at most five declarations with --editable for subset search."
  else
    let rows := (choices r.names).map fun names => (names,search p {r with names})
    Localization.summarize r rows (fun names => certify p {r with names})

private def information (p : Program) (symbol : String) (r : Request) : Json := Id.run do
  let scan := discover p r.names r.tests r.limits
  let some w := discoverRequirements r.rows scan
    | return unknown "No complete set of direct response requirements." scan.cuts
  unless w.complete p r.names r.view (fun xs => (testCase symbol (xs,0)).start) r.rows r.limits do
    return unknown "No verified encoding covering every order and every bypass path."
  return obj [("status",.str "minimum_information"), ("method",.str "channel"),
    ("editable",toJson r.names), ("cases",toJson r.rows.length),
    ("bits",toJson w.bits),("sharedKey",toJson w.key),("encoder",toJson w.encoder),
    ("decoder",toJson w.decoder),("witnesses",toJson w.clique),
    ("message",.str s!"Minimum extra bits per call on the listed inputs is {w.bits}."),
    ("details",toJson [s!"{reprStr w.key} needs {w.clique.length} distinct answers.",
      "The sender sees the entry arguments and the call. This proves a channel bound.",
      "The encoding is a mathematical table. A C++ implementation needs separate verification."]),
    ("spec",.str (baseStatement r ++ expand (include_str "Channel.lean") ++ requirementsClaim w)),
    ("proof",.str (requirementsProof w r.limits))]

private def analyze (p : Program) (symbol mode : String) (r : Request) : Json :=
  match mode with
  | "repairability" => report p r
  | "localize" => localize p r
  | "requirements" => information p symbol r
  | _ => unknown "Unknown analysis mode."

def emit (p : Program) (symbol : String) (query : Json) : IO Json := do
  let invalid := fun msg => obj [("status",.str "invalid_input"), ("message",.str msg)]
  let mode := str query "mode"
  if mode == "grouping" then return Grouping.emit p symbol query
  if ((field query "request").getObjVal? "reference").isOk then
    match Reference.prepare p symbol query with
    | .error msg => return invalid msg
    | .ok none => return unknown "Could not establish one reference result in every order within the limits."
    | .ok (some c) => return Reference.attach p c (analyze p symbol mode c.request)
  match parse p symbol query with
  | .ok r => return analyze p symbol mode r
  | .error msg => return invalid msg

end Theseus.Repairability
