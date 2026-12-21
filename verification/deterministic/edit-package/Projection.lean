import SourcePackage

/-! Install the automatically projected consumer on a verified Both output
    before or after the edit. Only trusted local package objects qualify.
    The opening step has a separate path with no implementation modules. -/
namespace Projection
open System Lean SourcePackage

def visible := ["AccumulatorPublic","AccumulatorClient","OwnerPublic","OwnerClient",
  "OwnerLifetime","CombinedClient","tests.framework.invoke.Region","tests.framework.invoke.PairScope",
  "tests.framework.invoke.Cursor","tests.framework.invoke.Compose","CombinedBindings"] ++ tools
def native := ["AB","BA","ClientAB","ClientBA"]
def opening := ["DerivedShape","DerivedCombined","ProjectedOpen"]
def binding := ["BridgeMode","BridgeLink","BridgeControls"]
def finalChecks := ["BridgeResults","ProjectedEdit"]
def providerB := ["OwnerDestroy","Reset","Replace","OwnerTransfer","OwnerProvider"]

def trusted (root : FilePath) (id : String) : IO Json := do
  let base := "logs/" ++ id ++ "/"
  let some text := String.fromUTF8? (← fileBytes root (base ++ "status.json"))
    | throw (IO.userError "invalid log encoding")
  let data ← IO.ofExcept (Json.parse text)
  requireThat ((← IO.ofExcept (data.getObjValAs? Nat "exit")) == 0 &&
    (← fileBytes root (base ++ "stderr")).isEmpty) s!"failed local command {id}"
  return data

def object (root : FilePath) (dir m : String) : IO ByteArray := do
  let data ← trusted root m
  let bytes ← fileBytes root (dir ++ "/" ++ moduleFile m "olean")
  let digest : String ← IO.ofExcept (data.getObjValAs? String "sha256")
  requireThat ((← hash bytes) == digest) s!"stale local module {m}"
  return bytes

def acknowledgements (text : String) (mods : List String) : IO Unit := do
  let lines := text.trimAscii.toString.splitOn "\n"
  requireThat (lines.mergeSort == (mods.map ("replaying " ++ ·)).mergeSort) "incomplete replay"

def envRoot (name : String) : IO FilePath := do
  let some s ← IO.getEnv name | throw (IO.userError s!"missing {name}")
  let p : FilePath := ⟨s⟩
  requireThat (p.isAbsolute && !s.contains ':') s!"invalid {name}"
  return p

def input (project root : FilePath) (edited : Bool) : IO (List Plan) := do
  let packages ← closure (← installed project) "Both"
  let plans := packages.map (·.plan)
  let original : List Bundle ← readData (root / "inputs.json")
  requireThat (plans.map (·.name) == ["A","B","Both"] && toJson packages == toJson original)
    "unexpected installation"
  for b in packages do
    let recipe : Plan ← readData ("verification/deterministic/packages/" ++ b.plan.name ++ ".json")
    requireThat (toJson b.plan == toJson recipe) "different package plan"
    for (s,h) in b.files do
      requireThat ((← hash (← fileBytes root s)) == h) s!"changed package file {s}"
  let claims : List String ← readData (root / "verified.json")
  requireThat (claims == plans.flatMap fun p => p.roots ++ p.controls) "missing package claims"
  let modules := "PackageAudit" :: plans.flatMap (·.modules) ++ tools
  unless edited do
    requireThat (!(← (root / "reuse.json").pathExists)) "initial build includes a reuse record"
    discard <| trusted root "replay"
    acknowledgements (← IO.FS.readFile (root / "logs/replay/stdout")) modules
    return plans
  let some text := String.fromUTF8? (← fileBytes root "reuse.json")
    | throw (IO.userError "missing reuse record")
  let record ← IO.ofExcept (Json.parse text)
  let refs : List (String × String) ← IO.ofExcept (record.getObjValAs? _ "objects")
  requireThat (refs.map Prod.fst == providerB) "wrong revalidated modules"
  for (m,h) in refs do
    let bytes ← fileBytes root ("proofs/" ++ moduleFile m "olean")
    requireThat ((← hash bytes) == h) s!"stale B provider {m}"
  for (step,names) in [("revalidateB",providerB),("replay",modules)] do
    discard <| trusted root step
    acknowledgements (← IO.FS.readFile (root / "logs" / step / "stdout")) names
  return plans

def phase (b : Build) (label : String) (modules dirs : List String) : IO Unit := do
  for m in modules do b.compile m "objects" "src" dirs
  let result ← b.run ("check-" ++ label) "leanchecker" ("-v" :: modules) dirs
  acknowledgements result modules

def run : IO Unit := do
  let edited := (← IO.getEnv "PROJECT_EDIT").isSome
  let origin ← IO.FS.realPath (← envRoot (if edited then "PROJECT_EDIT" else "PROJECT_PAIR"))
  let root ← if edited then pure (origin / "work") else IO.FS.realPath (← envRoot "PROJECT_BUILD")
  let out ← envRoot "PROJECT_OUT"
  let plans ← input (if edited then origin / "installed" else origin) root edited
  let lake ← IO.currentDir
  let paths := [lake / ".lake/packages/Qq/.lake/build/lib/lean",
    lake / ".lake/packages/batteries/.lake/build/lib/lean",
    lake / ".lake/packages/iris/Iris/.lake/build/lib/lean",
    lake / ".lake/build/lib/lean",(← getBuildDir) / "lib/lean"]
  let search := String.intercalate ":" (paths.map (·.toString))
  let prior ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "logs/B/command.json")))
  requireThat ((← IO.ofExcept (prior.getObjValAs? String "LEAN_PATH")) == search)
    "different verifier path"
  let results := if edited then finalChecks else ["BridgeResults","ProjectedOriginal"]
  let units := opening ++ binding ++ results
  for m in units ++ plans.flatMap (·.modules) ++ tools do
    for dir in paths do
      requireThat (!(← (dir / moduleFile m "olean").pathExists)) s!"shadowed {m}"
  IO.FS.createDir out
  let dest ← IO.FS.realPath out
  for (dir,mods) in [("proofs",visible),("native",native)] do
    for m in mods do
      newFile (dest / "public" / moduleFile m "olean") (← object root dir m)
  let publicFiles := (visible ++ native).map (moduleFile · "olean")
  inventory (dest / "public") publicFiles
  let mut sources := #[]
  for m in units do
    let base := if m.startsWith "Projected" then "verification/deterministic/edit-package"
      else "tests/framework/derived"
    let file := m ++ ".lean"
    let bytes ← fileBytes lake (base ++ "/" ++ file)
    newFile (dest / "src" / file) bytes
    sources := sources.push (m,← hash bytes)
  let b : Build := ⟨dest,lake / ".lake/build/bin/theseus",search,plans⟩
  let provenance := if edited then [("edit",toJson origin.toString)] else
    [("project",toJson origin.toString),("build",toJson root.toString)]
  let inputs := Json.mkObj (provenance ++ [("sources",toJson sources),
    ("public",toJson publicFiles),("roles",toJson [opening,binding,results])])
  newFile (dest / "inputs.json") inputs.pretty.toUTF8
  phase b "open" opening ["objects","public"]
  let providers := [dest / "objects", root / "proofs", root / "native"]
  let linked := fun extra => String.intercalate ":" (((providers ++ extra).map FilePath.toString) ++ [search])
  phase {b with deps := linked []} "link" binding []
  let extra := if edited then [root / "witness",origin / "controls"] else [root / "witness"]
  phase {b with deps := linked extra} "results" results []
  inventory (dest / "objects") (units.map (moduleFile · "olean"))
  newFile (dest / "projected.json") (toJson units).pretty.toUTF8

#eval run
end Projection
