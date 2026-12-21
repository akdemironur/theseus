import Lean.Replay
import Lean.Util.FoldConsts

/- Kernel-only probe for two physical roots of the public scalar reference case.
   No declarations are installed in the elaborator running this program. -/
open Lean

namespace Shadow

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw <| IO.userError msg

private def elapsed (start : Nat) : IO Nat := do return (← IO.monoNanosNow) - start

private def line (v : Json) := IO.println v.compress

private def identical (a b : ConstantInfo) : Bool :=
  a == b && a.type.equal b.type &&
    match a.value? true, b.value? true with
    | none, none => true
    | some x, some y => x.equal y
    | _, _ => false

private def kind : ConstantInfo → String
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"
  | .axiomInfo _  => "axiom"
  | .quotInfo _   => "quotient"

private def excluded := [
  `Theseus.Applications, `Theseus.Library, `Theseus.run, `Theseus.traverse, `Theseus.explore,
  `Theseus.Steps, `Theseus.RollbackTrace.record, `Theseus.AllocationTrace.record,
  `Theseus.CoreLife.ground, `Theseus.CoreLife.Accepted, `Theseus.Fixture, `Theseus.Lifetime,
  `Theseus.Examples, `Theseus.Logic.restore, `Theseus.Logic.many_spec, `Theseus.Logic.many_client_at,
  `Theseus.Reaches, `Theseus.OutcomeOf, `Theseus.RollbackTrace.Walk, `Theseus.Logic.adequacy]

private def policy (name : Name) : List Name × List Name :=
  if name == `Campaign.implementation then
    ([`Campaign.program, `Theseus.Logic.point, `Theseus.Framework.Definition.refSpec,
      `Theseus.Logic.RefSpec.prove], `Campaign.caller :: `Theseus.Logic.VerifiedMain :: excluded)
  else if name == `Campaign.Spec then
    ([`Campaign.program, `Theseus.Logic.RefSpec], `Campaign.implementation :: excluded)
  else ([], excluded)

private def allowedAxioms := [`propext, `Quot.sound, `Classical.choice]

private def policyMatches (expected actual : List Name × List Name) (used : NameSet) : Bool :=
  actual == expected && actual.1.all (used.contains ·) &&
    !used.toList.any (fun n => actual.2.any (·.isPrefixOf n))

structure Root where
  role : Name
  path : System.FilePath
  data : ModuleData

private def read (role : Name) (path : System.FilePath) : IO Root := do
  for level in [OLeanLevel.server, OLeanLevel.private] do
    require (!(← (level.adjustFileName path).pathExists)) s!"unsupported split root {role}"
  let (d, _) ← readModuleData path
  require (!d.isModule && d.constNames == d.constants.map (·.name)) s!"unsupported root {role}"
  require (!d.constants.isEmpty && d.constNames.toList.eraseDups.length == d.constants.size)
    s!"unsupported duplicate within {role}"
  return ⟨role, path, d⟩

private def load (role : Name) (source : System.FilePath) : IO Root := do
  let actual ← read role (← findOLean role)
  let expected ← read role (source / s!"{role}.olean")
  require (actual.data.imports == expected.data.imports &&
    actual.data.constNames == expected.data.constNames) s!"changed root {role}"
  for a in actual.data.constants, b in expected.data.constants do
    require (identical a b) s!"changed payload {role}/{a.name}"
  return actual

private def compatible (first second : Root) : Bool :=
  let names := first.data.imports.map (·.module)
  first.data.imports == second.data.imports &&
    names == #[`Init, `Init, `Program, `Theseus.Framework.Reference]

private def construct (r : Root) : IO Environment := do
  let (_, s) ← importModulesCore r.data.imports |>.run
  finalizeImport s r.data.imports {} 0 false false (isModule := true)

-- The private-level reader in Lean 4.37 loads all parts when 'module' is active
-- and loads both IR parts if an IR signature exists. Only the last olean level
-- contributes declarations to this kernel environment.
private def parts (env : Environment) : IO (Array Json) := do
  let mut rows := #[]
  let h := env.header
  require (h.trustLevel == 0 && h.isModule && h.modules.size == h.moduleData.size) "wrong options"
  for m in h.modules, data in h.moduleData do
    require (m.hasData && m.importAll && m.irPhases == .all) s!"changed level {m.module}"
    require (![`Body, `Facts, `Caller, `Witness, `Link, `Audit, `GeneratedAudit].contains m.module)
      s!"sibling import {m.module}"
    let p ← findOLean m.module
    let mut files := #[p]
    if data.isModule then
      files := files ++ #[OLeanLevel.server.adjustFileName p, OLeanLevel.private.adjustFileName p]
    if ← (p.withExtension "ir.sig").pathExists then
      files := files ++ #[p.withExtension "ir.sig", p.withExtension "ir"]
    rows := rows.push <| Json.mkObj [
      ("effective", toJson m.toImport), ("files", toJson (files.map (·.toString))),
      ("module", toJson data.isModule), ("constants", toJson data.constants.size),
      ("imports", toJson data.imports), ("entries", toJson data.entries.size)]
  return rows

private def untouched (base : Kernel.Environment) (a b : Root) : Bool :=
  (a.data.constNames ++ b.data.constNames).all (base.find? · |>.isNone)

private def disposition (env : Kernel.Environment) (c : ConstantInfo) : String :=
  if c.isUnsafe then "skip-unsafe" else if c.isPartial then "skip-partial"
  else if let some (.thmInfo d) := env.find? c.name then
    if let .thmInfo t := c then
      if d.name == t.name && d.levelParams == t.levelParams && d.all == t.all && d.type == t.type
      then "skip-duplicate" else "conflict"
    else "conflict"
  else if (env.find? c.name).isSome then "conflict"
  else if c.isTheorem || c.isDefinition || kind c == "opaque" then "submit"
  else "unsupported"

private def submit (base : Kernel.Environment) (r : Root) : IO Kernel.Environment := do
  let mut defs := {}
  for c in r.data.constants do
    require (disposition base c == "submit") s!"ineligible {r.role}/{c.name}: {disposition base c}"
    defs := defs.insert c.name c
  let child ← base.replay defs
  for c in r.data.constants do
    let some result := child.find? c.name | throw <| IO.userError s!"lost {c.name}"
    require (identical c result) s!"payload changed {c.name}"
  return child

structure Vertex where
  info : ConstantInfo
  origin : Name
  edges : List Name

abbrev Graph := Std.HashMap Name Vertex

-- Follow the audit graph of the reference case, including opaque values.
private def edgesOf (c : ConstantInfo) : List Name :=
  let extra := match c with
    | .inductInfo ind => ind.ctors
    | _ => (c.value? true).toList.flatMap (·.getUsedConstants.toList)
  (c.type.getUsedConstantsAsSet ++ NameSet.ofList extra).toList

-- Reuse external edges only when this child's actual constant and its origin
-- agree exactly. Local occurrences are always re-read from their own child.
private def build (child : Kernel.Environment) (r : Root) (cache : Graph) :
    IO (Graph × Nat) := do
  let mut graph : Graph := {}
  let mut todo := r.data.constNames.toList
  let mut hits := 0
  while let n :: rest := todo do
    todo := rest
    if graph.contains n then continue
    let some c := child.find? n | throw <| IO.userError s!"missing dependency {n}"
    let idx := child.getModuleIdxFor? n
    let origin := (idx.map (child.header.moduleNames[·]!)).getD r.role
    require (idx.isSome != r.data.constNames.contains n) s!"bad origin {n}"
    let edges ← if let some old := cache[n]? then do
        require (idx.isSome && old.origin == origin && identical c old.info) s!"stale graph {n}"
        hits := hits + 1
        pure old.edges
      else pure (edgesOf c)
    graph := graph.insert n ⟨c, origin, edges⟩
    todo := edges ++ todo
  return (graph, hits)

private def closure (graph : Graph) (root : Name) : IO NameSet := do
  let mut used : NameSet := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if used.contains n then continue
    let some v := graph[n]? | throw <| IO.userError s!"incomplete graph at {n}"
    used := used.insert n
    todo := v.edges ++ todo
  return used

private def audit (graph : Graph) (r : Root) : IO (Array Json) := do
  let mut rows := #[]
  for c in r.data.constants, i in [:r.data.constants.size] do
    let used ← closure graph c.name
    let axioms := used.toList.filter fun n => graph[n]?.any (fun v => kind v.info == "axiom")
    let (required, forbidden) := policy c.name
    require (axioms.all (allowedAxioms.contains ·)) s!"unexpected axioms {c.name}: {axioms}"
    require (policyMatches (policy c.name) (required, forbidden) used) s!"closure policy failed at {c.name}"
    rows := rows.push <| Json.mkObj [
      ("index", toJson i), ("name", toJson c.name), ("kind", toJson (kind c)),
      ("disposition", "checked"), ("axioms", toJson axioms), ("closure", toJson used.size),
      ("required", toJson required), ("forbidden", toJson forbidden)]
  return rows

private def record (g : Graph) (r : Root) (base : Environment) : IO (Array Json × Array Json) := do
  let mut names : Std.HashSet String := {}
  let mut nodes := #[]
  for (n, v) in g do
    require (!names.contains n.toString) s!"ambiguous printed name {n}"
    names := names.insert n.toString
    nodes := nodes.push <| Json.arr #[toJson n, toJson v.origin, toJson (kind v.info), toJson v.edges]
  let mut occurrences := #[]
  for d in base.header.moduleData, m in base.header.moduleNames do
    for n in d.constNames, i in [:d.constNames.size] do
      if let some v := g[n]? then
        let c := d.constants[i]!
        let tag := if m == v.origin then "imported" else "import-duplicate"
        require (identical c v.info) s!"ambiguous imported payload {m}/{n}"
        occurrences := occurrences.push <| Json.arr #[toJson m, toJson i, toJson n, toJson (kind c),
          toJson tag]
  require (occurrences.size + r.data.constants.size >= nodes.size) "incomplete import occurrences"
  return (nodes, occurrences)

private def replaceOne (r : Root) (c : ConstantInfo) : Root :=
  let constants := r.data.constants.map fun old => if old.name == c.name then c else old
  { r with data := { r.data with constants } }

private def complains (check : IO Kernel.Environment) (about : String) : IO Bool := do
  try
    discard check
    return false
  catch e => return e.toString.contains about

-- Each mutation is made in memory. Never extend the immutable base with any
-- sibling when checking an actual role or use the controls to discharge it.
private def controls (base : Kernel.Environment) (body facts caller : Root) : IO Unit := do
  require (!compatible body caller) "different imports accepted"
  let checked ← submit base body
  require (!untouched checked body facts) "sibling environment accepted"
  let some (.thmInfo th) := checked.find? `Campaign.implementation
    | throw <| IO.userError "missing provider"
  let some (.defnInfo spec) := facts.data.constants.find? (·.name == `Campaign.Spec)
    | throw <| IO.userError "missing specification"
  let leak := ConstantInfo.defnInfo { spec with
    value := .letE `forbidden th.type (.const th.name []) spec.value true }
  -- Only this edge is new. Confirm a closed, otherwise identical term passes.
  let neutral := ConstantInfo.defnInfo { spec with
    value := .letE `control spec.type spec.value (.bvar 0) false }
  discard <| submit base (replaceOne facts neutral)
  require (← complains (submit base (replaceOne facts leak)) "Campaign.implementation")
    "sibling reference accepted"

  let changed := ConstantInfo.thmInfo { th with
    value := .letE `same th.type th.value (.bvar 0) false }
  require (changed.type.equal th.type && !identical changed (.thmInfo th)) "changed proof conflated"
  discard <| submit base (replaceOne body changed)

  -- Same name, type, universe parameters and theorem group. The stock replay
  -- API silently retains the first proof on collision, even with an invalid body.
  let invalid := ConstantInfo.thmInfo { th with value := mkConst `True.intro }
  require (← complains (submit base (replaceOne body invalid)) "Campaign.implementation")
    "malformed proof passed"
  require (disposition checked invalid == "skip-duplicate") "missed duplicate"
  let ignored ← checked.replay (({} : Std.HashMap Name ConstantInfo).insert th.name invalid)
  require ((ignored.find? th.name).any (identical (.thmInfo th))) "duplicate replaced proof"
  require (← complains (submit checked (replaceOne body invalid)) "skip-duplicate")
    "credit for skipped proof"

  let mut skipped := #[]
  for (n, safety, tag) in [(`probeUnsafe, DefinitionSafety.unsafe, "skip-unsafe"),
      (`probePartial, DefinitionSafety.partial, "skip-partial")] do
    let c := ConstantInfo.defnInfo { spec with name := n, all := [n], safety }
    require (disposition base c == tag) s!"unclassified {n}"
    let probe ← base.replay (({} : Std.HashMap Name ConstantInfo).insert n c)
    require ((probe.find? n).isNone) s!"unexpected replay {n}"
    skipped := skipped.push (n, tag)
  let (g, _) ← build checked body {}
  let used ← closure g th.name
  let expected := policy th.name
  let stale := (expected.1, expected.2.drop 1)
  require (policyMatches expected expected used && !policyMatches expected stale used &&
    policyMatches stale stale used) "stale policy accepted or wrong verdict"
  let banned := (expected.1, `Campaign.program :: expected.2)
  let unmet := (`Campaign.caller :: expected.1, expected.2)
  require (!policyMatches banned banned used && !policyMatches unmet unmet used) "ignored policy"
  line <| Json.mkObj [
    ("controls", toJson ["mismatched-imports", "changed-body", "stale-policy", "sibling-leak",
      "shadowed-payload", "forbidden-edge", "missing-required"]),
    ("changedAcceptedByKernel", true), ("invalidRejectedInIsolation", true),
    ("duplicate", toJson (th.name, "skip-duplicate")), ("skipped", toJson skipped),
    ("mismatchedImports", toJson caller.data.imports)]

def run (arm : String) (source : System.FilePath) : IO Unit := do
  let start ← IO.monoNanosNow
  let body ← load `Body source
  let facts ← load `Facts source
  require (compatible body facts) "ineligible import pair"
  let mut repeated := #[]
  for a in body.data.constants do
    if let some b := facts.data.constants.find? (·.name == a.name) then
      repeated := repeated.push (a.name, identical a b)
  if arm == "controls" then
    controls (← construct body).toKernelEnv body facts (← load `Caller source)
    return
  require (["isolated", "immutable-base", "shared-graph"].contains arm) "unknown arm"
  let eligibility ← elapsed start
  let mut common : Option Environment := none
  let mut cache : Graph := {}
  for r in [body, facts] do
    let t ← IO.monoNanosNow
    let first := common.isNone
    let base ← if let some old := common then pure old else construct r
    let construction ← elapsed t
    let t ← IO.monoNanosNow
    let env := base.toKernelEnv
    require (untouched env body facts && base.header.imports == r.data.imports) s!"dirty {r.role}"
    let files ← parts base
    let resolution ← elapsed t
    let t ← IO.monoNanosNow
    let child ← submit env r
    let checking ← elapsed t
    require (untouched env body facts) s!"mutated parent {r.role}"
    let other := if r.role == `Body then facts else body
    for name in other.data.constNames do
      unless r.data.constNames.contains name do
        require ((child.find? name).isNone) s!"leaked sibling {name}"
    let t ← IO.monoNanosNow
    let (g, hits) ← build child r cache
    if arm == "shared-graph" && r.role == `Body then
      cache := g.filter fun _ v => v.origin != r.role
    let graph ← elapsed t
    let t ← IO.monoNanosNow
    let roots ← audit g r
    let auditTime ← elapsed t
    let t ← IO.monoNanosNow
    let (nodes, origins) ← record g r base
    let inventory ← elapsed t
    let times := Json.mkObj [("construction", toJson construction), ("parts", toJson resolution),
      ("checking", toJson checking), ("graph", toJson graph), ("audit", toJson auditTime),
      ("inventory", toJson inventory)]
    line <| Json.mkObj [
      ("role", toJson r.role), ("arm", toJson arm), ("file", toJson r.path.toString),
      ("localDuplicates", toJson repeated),
      ("eligibility_ns", toJson eligibility), ("newBase", toJson first), ("cacheHits", toJson hits),
      ("ns", times), ("imports", toJson r.data.imports), ("parts", toJson files),
      ("roots", toJson roots), ("nodes", toJson nodes), ("origins", toJson origins)]
    if arm == "immutable-base" then common := some base

end Shadow

def main (args : List String) : IO Unit := do
  let [arm, source] := args | throw <| IO.userError "arm and pinned source folder required"
  initSearchPath (← findSysroot)
  Shadow.run arm source
