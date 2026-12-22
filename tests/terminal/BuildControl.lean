import Lean.Data.Json

/-! End-to-end acceptance through the installed executable only.
    lake env lean --run tests/terminal/BuildControl.lean /absolute/path/to/sdk/bin/theseus -/
open Lean System

private def requireThat (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw <| IO.userError msg

private def field := Json.getObjValD
private def str (j : Json) (k : String) := (field j k).getStr?.toOption.getD ""

private def command (exe dir : FilePath) (args : Array String) (expected : String) : IO Json := do
  let start ← IO.monoMsNow
  let p ← IO.Process.output {cmd := exe.toString, cwd := some dir, args := args.push "--json"}
  let .ok j := Json.parse p.stdout | throw <| IO.userError s!"{args}: {p.stdout} {p.stderr}"
  IO.println s!"{args} -> {str j "status"} ({(← IO.monoMsNow) - start} ms)"
  (← IO.getStdout).flush
  let success := ["initialized","selected","generated","checked","locked","verified"].contains expected
  requireThat (str j "schema" == "theseus.project/v1" && str j "status" == expected &&
      (p.exitCode == 0) == success) s!"Expected {expected}, saw {(p.stdout.take 1500).toString}"
  return j

private def configure (app build : FilePath) : IO Unit := do
  discard <| IO.Process.run {cmd := "cmake", args := #["-G","Ninja","-S",app.toString,
    "-B",build.toString,"-DCMAKE_CXX_COMPILER=clang++-22"]}
  discard <| IO.Process.run {cmd := "cmake", args := #["--build",build.toString]}

/-- Convert the actual reported argv to the array form. Rewrite only the
    include path to be relative to the original CMake directory. -/
private def argumentsEntry (entry : Json) (dst : FilePath) : IO Unit := do
  let dir := str entry "directory"
  let args ← IO.ofExcept (entry.getObjValAs? (Array String) "argv")
  let argv := args.map fun a => if a == "-I" ++ dir ++ "/generated headers" then "-Igenerated headers" else a
  requireThat (argv.contains "-Igenerated headers") "Missing CMake include directory"
  let row := Json.mkObj [("directory",.str dir),("file",field entry "file"),("arguments",toJson argv)]
  IO.FS.writeFile dst (toJson [row]).pretty

private def exercise (exe root : FilePath) : IO Unit := do
  let sdk := (exe.parent.bind FilePath.parent).getD "."
  let app := root / "real app"
  let inner := app / "build"
  let outer := root / "separate tree"
  let db := inner / "compile_commands.json"
  let generated := inner / "generated headers/config.hpp"
  let source := app / "selected value.cpp"
  let case := app / "verification/chosen"
  let run := command exe app
  let expect := fun args code => discard (run args code)
  discard <| IO.Process.run {cmd := "cp", args := #["-R","--",
    (sdk / "examples/terminal/configuration").toString,app.toString]}
  expect #["init"] "missing_input"
  configure app inner
  configure app outer
  let ambiguous ← run #["init"] "ambiguous"
  let entries ← IO.ofExcept (field ambiguous "choices").getArr?
  let some seven := entries.findIdx? (fun e => (field e "argv").compress.contains "-DCHOICE=7")
    | throw <| IO.userError "CMake did not supply case7"
  let other ← run #["init","--compile-commands",(outer/"compile_commands.json").toString] "ambiguous"
  let choices ← IO.ofExcept (field other "choices").getArr?
  let some eight := choices.findIdx? (fun e => (field e "argv").compress.contains "-DCHOICE=8")
    | throw <| IO.userError "CMake did not supply case8"
  let auto := #["init","--entry",toString seven]
  let explicit := #["init","--compile-commands",(outer/"compile_commands.json").toString,"--entry",toString eight]
  let begin ← run auto "initialized"
  let selected ← run #["inspect","--target","chosen","--function","configured(int)"] "selected"
  let initial ← run #["generate"] "generated"
  let old ← IO.FS.readFile (case / "Imported.lean")
  let spec ← IO.FS.readFile (app / "Spec.lean")
  let proof ← IO.FS.readFile (app / "Proof.lean")
  let data ← IO.FS.readFile source
  let database ← IO.FS.readFile db
  let header ← IO.FS.readFile generated
  expect #["lock"] "draft"
  IO.FS.writeFile (case / "Spec.lean") spec
  IO.FS.writeFile (case / "Proof.lean") proof
  let first ← run #["lock"] "locked"
  let verified ← run #["verify"] "verified"
  requireThat (str selected "translation" == str initial "translation" &&
    str verified "lock" == str first "lock") "identity drift"
  -- Invalidate previous evidence on a *transitive* generated header edit,
  -- even with an unchanged AST, and identify a missing generated file.
  IO.FS.writeFile generated (header ++ "// regenerated\n")
  expect #["replay"] "stale"
  IO.FS.removeFile generated
  let missing ← run #["replay"] "import_failure"
  requireThat ((str missing "message").contains "config.hpp") "No missing-header diagnostic"
  IO.FS.writeFile generated header
  IO.FS.writeFile db "{"
  expect #["check"] "invalid_input"
  IO.FS.writeFile db (database.replace "-DCHOICE=7" "-DCHOICE=8")
  expect #["replay"] "stale"
  IO.FS.writeFile db (database.replace "-DCHOICE=7" "-fwrapv -DCHOICE=7")
  expect auto "unsupported_option"
  IO.FS.writeFile db database
  let argFile := root / "array.json"
  argumentsEntry (field begin "entry") argFile
  expect #["init","--compile-commands",argFile.toString] "initialized"
  expect #["check"] "stale"
  expect #["generate","--apply"] "generated"
  let equivalent ← IO.FS.readFile (case / "Imported.lean")
  requireThat ((equivalent.splitOn "\n").tail == (old.splitOn "\n").tail)
    "Quoted command and relative arguments differ on the program"
  expect #["check","--fresh"] "checked"
  -- A preserving edit still requires an explicit source revision.
  expect auto "initialized"
  IO.FS.writeFile source (data.replace "return ANSWER" "return (ANSWER)")
  expect #["generate"] "stale"
  expect #["generate","--apply"] "generated"
  expect #["check","--changed"] "checked"
  expect #["replay"] "stale"
  expect #["lock","--update-source"] "locked"
  expect #["replay"] "verified"
  IO.FS.writeFile source data
  -- Same declaration, other configuration. Keep the seven claim unchanged.
  expect explicit "initialized"
  let stale ← run #["replay"] "stale"
  requireThat ((str stale "diff").contains "8))]") "Configuration change not visible in the diff"
  expect #["generate","--apply"] "generated"
  requireThat ((← IO.FS.readFile (case/"Spec.lean")) == spec &&
               (← IO.FS.readFile (case/"Proof.lean")) == proof) "Lost author edits"
  expect #["lock","--update-source"] "locked"
  let failed ← run #["verify"] "lean_error"
  requireThat ((field failed "diagnostics").compress.contains "Value.num 7")
    "Expected a failure on the result obligation"
  -- A different, explicitly named theorem establishes the other actual value.
  expect #["inspect","--target","eight","--function","configured(int)"] "selected"
  expect #["generate"] "generated"
  let second := app / "verification/eight"
  IO.FS.writeFile (second/"Spec.lean") (spec.replace ".num 7" ".num 8")
  IO.FS.writeFile (second/"Proof.lean") (proof.replace ".num 7" ".num 8")
  expect #["lock"] "locked"
  expect #["verify"] "verified"
  -- Restore original build, source, proof and lock. No substitution by name.
  expect auto "initialized"
  expect #["generate","--target","chosen","--apply"] "generated"
  let restored ← run #["lock","--target","chosen","--update-source"] "locked"
  requireThat (str restored "lock" == str first "lock") "Original lock did not return"
  let replay ← run #["replay","--target","chosen"] "verified"
  requireThat (str replay "translation" == str verified "translation") "Original translation did not return"
  IO.println "Both concrete calls replayed. Incompatible configuration rejected for the locked claim."

def main (args : List String) : IO Unit := do
  let [exe] := args | throw <| IO.userError "Pass the installed theseus executable"
  IO.FS.withTempDir (exercise (← IO.FS.realPath exe))
