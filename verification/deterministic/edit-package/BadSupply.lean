import SourcePackage

/-! Stage the two-operand edit in a local package copy. Only the public
    method contract may accompany the incompatible native translation. -/
namespace WrongIncrement
open System Lean SourcePackage

def native := ["A","AB","ClientAB","BA","ClientBA"]
def source := "examples/deterministic/a/accumulator.hpp"
def issuer := "tests/framework/Accumulator.lean"

def location (key : String) : IO FilePath := do
  let some raw ← IO.getEnv key | throw <| IO.userError s!"missing {key}"
  let p : FilePath := ⟨raw⟩
  requireThat (p.isAbsolute && !(raw.contains ':')) s!"invalid {key}"
  return p

def context : IO (Build × FilePath) := do
  let project ← IO.FS.realPath (← location "EDIT_PACKAGE")
  let root := project / "work"
  let bundles ← closure (← installed (project / "installed")) "Both"
  let original : List Bundle ← readData (root / "inputs.json")
  let plans := bundles.map (·.plan)
  requireThat (toJson original == toJson bundles && plans.map (·.name) == ["A","B","Both"])
    "unexpected installation"
  let claims : List String ← readData (root / "verified.json")
  requireThat (claims == plans.flatMap fun p => p.roots ++ p.controls) "missing verified claims"
  for bundle in bundles do
    let plan : Plan ← readData ("verification/deterministic/packages/" ++ bundle.plan.name ++ ".json")
    requireThat (toJson plan == toJson bundle.plan) "wrong role or translation"
    for (file,digest) in bundle.files do
      requireThat ((← hash (← fileBytes root file)) == digest) s!"changed package source {file}"
  let repo ← IO.currentDir
  let paths := [repo / ".lake/packages/Qq/.lake/build/lib/lean",
    repo / ".lake/packages/batteries/.lake/build/lib/lean",
    repo / ".lake/packages/iris/Iris/.lake/build/lib/lean",
    repo / ".lake/build/lib/lean",(← getBuildDir) / "lib/lean"]
  let search := String.intercalate ":" (paths.map (·.toString))
  let prior ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "logs/B/command.json")))
  requireThat ((← IO.ofExcept (prior.getObjValAs? String "LEAN_PATH")) == search) "different tool path"
  for dir in paths do
    for m in native ++ ["Accumulator","AccumulatorPublic","BadSites"] do
      requireThat (!(← (dir / moduleFile m "olean").pathExists)) s!"shadowed {m}"
  return (⟨← location "EDIT_REJECTION",repo / ".lake/build/bin/theseus",search,plans⟩,root)

def mismatch (bytes : ByteArray) : IO ByteArray := do
  let some text := String.fromUTF8? bytes | throw <| IO.userError "header encoding"
  let [before,after] := text.splitOn "value = 1 + value;"
    | throw <| IO.userError "require a single edited increment"
  return (before ++ "value = 2 + value;" ++ after).toUTF8

def publicContract (root : FilePath) : IO ByteArray := do
  let bytes ← fileBytes root "proofs/AccumulatorPublic.olean"
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "logs/AccumulatorPublic/status.json")))
  requireThat ((← IO.ofExcept (data.getObjValAs? Nat "exit")) == 0 &&
    (← IO.ofExcept (data.getObjValAs? String "sha256")) == (← hash bytes)) "different contract"
  return bytes

def translationInputs (b : Build) : IO (List Translation × List String) := do
  let units := (b.plans.flatMap (·.translations)).filter fun t => native.contains t.mod
  requireThat (units.map (·.mod) == native && units.all fun t => t.headers.contains source)
    "incomplete header dependency"
  return (units,(units.flatMap Translation.files).eraseDups)

def stage : IO Unit := do
  let (b,root) ← context
  let (units,files) ← translationInputs b
  IO.FS.createDir b.root
  IO.FS.createDir (b.root / "native")
  for f in files ++ [issuer,"lean-toolchain","lakefile.toml"] do
    let input ← fileBytes root f
    newFile (b.root / f) (← if f == source then mismatch input else pure input)
  newFile (b.root / "proofs/AccumulatorPublic.olean") (← publicContract root)
  for unit in units do b.translate unit
  let result ← b.run "nativeReplay" "leanchecker" ("-v" :: native) ["native"]
  requireThat ((result.trimAscii.toString.splitOn "\n").mergeSort ==
    (native.map ("replaying " ++ ·)).mergeSort) "native object replay"
  let changed ← hash (← fileBytes b.root source)
  let provider ← hash (← fileBytes b.root issuer)
  let exe ← hash (← IO.FS.readBinFile b.cli)
  let doc := Json.mkObj [("units",toJson units),("changed",toJson changed),
    ("issuer",toJson provider),("cli",toJson exe)]
  newFile (b.root / "input.json") doc.pretty.toUTF8

end WrongIncrement
