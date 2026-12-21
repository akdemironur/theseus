import SourcePackage

/-! Incremental development on a trusted, local, verified Both output.
The only reusable objects implement the unchanged B provider. They are
replayed against rebuilt inputs before compiling the edited links. -/
namespace Relink
open System Lean SourcePackage

def providers := ["OwnerDestroy","Reset","Replace","OwnerTransfer","OwnerProvider"]

def changes := ["examples/deterministic/a/accumulator.hpp", "tests/framework/Accumulator.lean",
  "tests/framework/clients/AccumulatorMethods.lean","tests/framework/AdvanceRegion.lean"]

def envPath (key : String) : IO FilePath := do
  let some p ← IO.getEnv key | throw (IO.userError s!"set {key}")
  requireThat ((FilePath.mk p).isAbsolute && !p.contains ':') s!"need absolute path for {key}"
  return p

def status (root : FilePath) (id : String) : IO Json := do
  let dir := root / "logs" / id
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "status.json")))
  let code : Nat ← IO.ofExcept (j.getObjValAs? Nat "exit")
  requireThat (code == 0 && (← IO.FS.readFile (dir / "stderr")).isEmpty)
    s!"failed prior step {id}"
  return j

def verifyPrior (prior : FilePath) (bundles : List Bundle) : IO Unit := do
  let old : List Bundle ← readData (prior / "inputs.json")
  let plans := bundles.map (·.plan)
  requireThat (plans.map (·.name) == ["A","B","Both"] &&
    toJson (old.map (·.plan)) == toJson plans) "changed package recipes"
  let mut modified := []
  for previous in old, current in bundles do
    requireThat (previous.pins == current.pins && previous.files.map Prod.fst == current.plan.files)
      "changed verifier or source inventory"
    for (path, digest) in previous.files, (_, after) in current.files do
      requireThat ((← hash (← fileBytes prior path)) == digest) s!"stale prior source {path}"
      if digest != after then modified := path :: modified
  requireThat (modified.mergeSort == changes.mergeSort) "expected exactly the four edit inputs"
  let actual : List String ← readData (prior / "verified.json")
  requireThat (actual == plans.flatMap fun p => p.roots ++ p.controls) "incomplete prior verification"
  let some owner := plans.find? (·.name == "B") | throw (IO.userError "missing B")
  let expected := (owner.parts.filter (·.role == "provider")).flatMap (·.modules)
  requireThat (expected == providers) "different B proof set"
  discard <| status prior "replay"
  let output ← IO.FS.readFile (prior / "logs/replay/stdout")
  let modules := "PackageAudit" :: plans.flatMap (·.modules) ++ tools
  requireThat ((output.trimAscii.toString.splitOn "\n").mergeSort ==
    (modules.map ("replaying " ++ ·)).mergeSort) "missing prior replay"

def reuse (b : Build) (prior : FilePath) : IO Unit := do
  -- The translation is regenerated from the current B package, with
  -- declarations, links and input hashes. No prior native module is copied.
  for name in ["B","ClientTransferB","ClientRecoverB"] do
    let src := "native/" ++ name ++ ".lean"
    requireThat ((← fileBytes prior src) == (← fileBytes b.root src))
      s!"changed translation {name}"
  let mut saved := 0
  let mut objects : Array (String × String) := #[]
  for m in providers do
    let src := "proofs/" ++ moduleFile m "olean"
    let bytes ← fileBytes prior src
    let log ← status prior m
    let expected ← IO.ofExcept (log.getObjValAs? String "sha256")
    requireThat ((← hash bytes) == expected) s!"stale provider object {m}"
    saved := saved + (← IO.ofExcept (log.getObjValAs? Nat "elapsedMs"))
    objects := objects.push (m, expected)
    newFile (b.root / src) bytes
  let output ← b.run "revalidateB" "leanchecker" ("-v" :: providers) ["proofs","native"]
  requireThat ((output.trimAscii.toString.splitOn "\n").mergeSort ==
    (providers.map ("replaying " ++ ·)).mergeSort) "incomplete provider replay"
  let record := Json.mkObj [("prior", toJson prior.toString),("objects",toJson objects),
    ("avoidedMs",toJson saved)]
  newFile (b.root / "reuse.json") record.pretty.toUTF8

def run : IO Unit := do
  let project ← envPath "RELINK_PROJECT"
  let prior ← IO.FS.realPath (← envPath "RELINK_PRIOR")
  let out ← envPath "RELINK_OUT"
  let bs ← closure (← installed project) "Both"
  verifyPrior prior bs
  let lake ← IO.currentDir
  let plans := bs.map (·.plan)
  let paths := [lake / ".lake/packages/Qq/.lake/build/lib/lean",
    lake / ".lake/packages/batteries/.lake/build/lib/lean",
    lake / ".lake/packages/iris/Iris/.lake/build/lib/lean",
    lake / ".lake/build/lib/lean",(← getBuildDir) / "lib/lean"]
  let search := String.intercalate ":" (paths.map (·.toString))
  let original ← IO.ofExcept (Json.parse (← IO.FS.readFile (prior / "logs/B/command.json")))
  requireThat ((← IO.ofExcept (original.getObjValAs? String "LEAN_PATH")) == search)
    "changed Lake path"
  for m in plans.flatMap (·.modules) ++ tools ++ ["PackageAudit"] do
    for path in paths do
      requireThat (!(← (path / moduleFile m "olean").pathExists)) s!"shadowed module {m}"
  IO.FS.createDir out
  let root ← IO.FS.realPath out
  let b : Build := ⟨root, lake / ".lake/build/bin/theseus", search, plans⟩
  newFile (root / "inputs.json") (toJson bs).pretty.toUTF8
  newFile (root / "lean-toolchain") (← fileBytes lake "lean-toolchain")
  newFile (root / "lakefile.toml") "name = \"consumer\"\n".toUTF8
  for pkg in bs do
    for (s, h) in pkg.files do
      let bytes ← fileBytes (project / "packages" / pkg.plan.name / "src") s
      requireThat ((← hash bytes) == h) s!"changed source {s}"
      newFile (root / s) bytes
  IO.FS.createDir (root / "native")
  b.phase "public"
  for p in plans do
    for t in p.translations do b.translate t
  b.phase "selector"
  reuse b prior
  let changed := { b with plans := plans.filter (·.name != "B") }
  changed.phase "provider"
  for role in ["link","witness","result"] do b.phase role
  for m in tools do
    let path := moduleFile m "lean"
    newFile (root / path) (← fileBytes lake path)
    b.compile m "proofs" "." ["proofs"]
  b.phase "audit"
  b.audit
  let roots := plans.flatMap fun p => p.roots ++ p.controls
  newFile (root / "verified.json") (toJson roots).pretty.toUTF8
  IO.println s!"relinked {roots.length} claims with {providers.length} revalidated B providers"

#eval run

end Relink
