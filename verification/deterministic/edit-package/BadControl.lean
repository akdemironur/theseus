import BadSupply

/-! Local negative control for the increment that adds two.
    A failed compilation cannot supply any proof or assumption report. -/
namespace WrongIncrement
open System Lean SourcePackage

def digestAt (b : Build) (file : String) : IO String := do
  hash (← fileBytes b.root file)

def readLog (b : Build) (name : String) : IO String := do
  let some text := String.fromUTF8? (← fileBytes b.root ("logs/" ++ name))
    | throw <| IO.userError s!"invalid log encoding {name}"
  return text

def outcome (b : Build) (id : String) (code : Nat) (artifact : Option String) : IO Unit := do
  let status ← IO.ofExcept (Json.parse (← readLog b (id ++ "/status.json")))
  let digest ← artifact.mapM (digestAt b)
  let result ← IO.ofExcept (status.getObjValAs? Nat "exit")
  let output ← IO.ofExcept (status.getObjValAs? (Option String) "sha256")
  requireThat (result == code && output == digest && (← readLog b (id ++ "/stderr")).isEmpty)
    s!"unexpected result {id}"

def checkInputs (b : Build) (root : FilePath) : IO Unit := do
  let (units,files) ← translationInputs b
  for f in files ++ [issuer,"lean-toolchain","lakefile.toml"] do
    let input ← fileBytes root f
    let expected ← if f == source then mismatch input else pure input
    requireThat ((← fileBytes b.root f) == expected) s!"wrong input {f}"
  requireThat ((← fileBytes b.root "proofs/AccumulatorPublic.olean") == (← publicContract root))
    "incorrect public contract"
  let doc := Json.mkObj [("units",toJson units),("changed",toJson (← digestAt b source)),
    ("issuer",toJson (← digestAt b issuer)),("cli",toJson (← hash (← IO.FS.readBinFile b.cli)))]
  requireThat ((← fileBytes b.root "input.json") == doc.pretty.toUTF8) "different input record"
  for m in native do
    for tag in ["write-","check-"] do
      outcome b (tag ++ m) 0 (some ("native/" ++ m ++ ".lean"))
    outcome b m 0 (some ("native/" ++ m ++ ".olean"))
  outcome b "nativeReplay" 0 none
  requireThat (((← readLog b "nativeReplay/stdout").trimAscii.toString.splitOn "\n").mergeSort ==
    (native.map ("replaying " ++ ·)).mergeSort) "missing input replay"

def failedProof (b : Build) : IO Unit := do
  let obj := b.root / "proofs/Accumulator.olean"
  let cmd := Json.mkObj [("cmd",toJson "lean"),("cwd",toJson b.root.toString),
    ("args",toJson ["-j1","-R","tests/framework","-o",obj.toString,issuer]),
    ("LEAN_PATH",toJson (String.intercalate ":" [(b.root / "proofs").toString,
      (b.root / "native").toString,b.deps]))]
  requireThat ((← IO.ofExcept (Json.parse (← readLog b "Accumulator/command.json"))) == cmd)
    "different provider command"
  outcome b "Accumulator" 1 none
  requireThat (!(← obj.pathExists)) "failed provider produced an object"
  let out ← readLog b "Accumulator/stdout"
  requireThat (out.startsWith (issuer ++ ":111:39: error: Application type mismatch: The argument\n  Eval.lit\n") &&
    out.contains (source ++ ":12:13\" } 2)") && out.contains "(Value.num 1)" &&
    (← hash out.toUTF8) == "de78a71aa79a1d3e55abd53b0b4ac2d4d6548543229bc77a41bd84d0919d0938")
    "expected the exact edited-provider literal error"

def challenge (b : Build) : IO Unit := do
  let failed ← try
    b.compile "Accumulator" "proofs" "tests/framework" ["proofs","native"]
    pure false
  catch _ => pure true
  requireThat failed "unsound provider acceptance"
  failedProof b

def siteSource := "tests/framework/edited/BadSites.lean"
def claims := ["positions","incompatible","prefixes","observedAB","observedBA",
  "refute","rejectAB","rejectBA"].map ("BadSites." ++ ·)

def verifySites (b : Build) : IO Unit := do
  requireThat ((← fileBytes b.root siteSource) == (← fileBytes (← IO.currentDir) siteSource))
    "different controls"
  outcome b "BadSites" 0 (some "controls/BadSites.olean")
  let reports := claims.map fun n =>
    "'" ++ n ++ "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
  requireThat ((← readLog b "BadSites/stdout") == String.join reports) "wrong control reports"
  let log ← b.run "sitesReplay" "leanchecker" ["-v","BadSites"] ["controls","native"]
  requireThat (log == "replaying BadSites\n") "missing control replay"
  let result := Json.mkObj [("claims",toJson claims),("compiled",toJson false),
    ("diagnostic",toJson (← digestAt b "logs/Accumulator/stdout")),
    ("control",toJson (← digestAt b siteSource)),("inputs",toJson (← digestAt b "input.json")),
    ("proof",toJson (← digestAt b "controls/BadSites.olean"))]
  newFile (b.root / "bad.json") result.pretty.toUTF8
  IO.println "Rejected increment at Eval.lit, refuted 7 in both linked clients"

def run : IO Unit := do
  stage
  let (b,root) ← context
  checkInputs b root
  challenge b
  newFile (b.root / siteSource) (← fileBytes (← IO.currentDir) siteSource)
  b.compile "BadSites" "controls" "tests/framework/edited" ["native"]
  verifySites b

end WrongIncrement
