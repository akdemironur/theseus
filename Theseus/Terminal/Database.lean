import Lean

/-! Clang compilation databases. Treat a recorded command as data. Only the
installed Clang driver is called, with a checked list of compilation options.
All subprocesses use argv, including dependency hashing. -/

namespace Theseus.Terminal.Database

open Lean System

private def error {α : Type} (status message : String) (extra : List (String × Json) := []) :
    IO α :=
  throw <| IO.userError (Json.mkObj (("status",.str status) :: ("message",.str message) :: extra)).compress

private def singleLine (s : String) : Bool :=
  !s.toList.any fun c => c == '\n' || c == '\r' || c.toNat == 0

/-- GNU make prerequisites from Clang's single -MD or -MM rule with -MT unit.
Reject unescaped Make variables and additional rules. No shell expansion. -/
def makeWords (text : String) : Except String (Array String) := do
  let text := text.replace "\\\n" ""
  let text := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  unless text.startsWith "unit:" do throw "Expected one Clang dependency rule with -MT unit"
  let mut words := #[]
  let mut word := ""
  let mut escaped := false
  let mut dollar := false
  for c in (text.drop 5).toString.toList do
    if c == '\n' || c == '\r' || c.toNat == 0 then throw "Invalid multi-line dependency"
    if dollar then
      unless c == '$' do throw "Unexpected Make variable in dependency path"
      word := word.push c
      dollar := false
    else if escaped then
      if !c.isWhitespace && c != '#' && c != '\\' then word := word.push '\\'
      word := word.push c
      escaped := false
    else if c == '\\' then escaped := true
    else if c == '$' then dollar := true
    else if c.isWhitespace then
      unless word.isEmpty do
        words := words.push word
        word := ""
    else word := word.push c
  if escaped || dollar then throw "Truncated Make escape in path"
  unless word.isEmpty do words := words.push word
  return words

/-- POSIX quoting for the Linux Clang database profile, including quoted
spaces, mixed quote segments, empty arguments and escaped double quotes.
Shell syntax outside quotes and expansion in double quotes is unsupported. -/
def splitCommand (text : String) : Except String (Array String) := do
  unless singleLine text do throw "Expected a single-line command"
  let mut words := #[]
  let mut word := ""
  let mut started := false
  let mut quote : Option Char := none
  let mut escaped := false
  for c in text.toList do
    if escaped then
      if quote == some '"' && !['"','\\','$','`'].contains c then word := word.push '\\'
      word := word.push c
      escaped := false
    else if c == '\\' && quote != some '\'' then
      started := true
      escaped := true
    else if quote == some c then quote := none
    else if quote == some '\'' then word := word.push c
    else if c == '$' || c == '`' then throw "Unsupported shell expansion"
    else if quote.isSome then word := word.push c
    else if c == '\'' || c == '"' then
      quote := some c
      started := true
    else if c.isWhitespace then
      if started then
        words := words.push word
        started := false
        word := ""
    else
      if ";|&<>()*?[]".toList.contains c || (!started && (c == '~' || c == '#')) then
        throw s!"Unsupported unquoted shell character {c}"
      started := true
      word := word.push c
  if escaped || quote.isSome then throw "Unterminated quote or escape"
  if started then words := words.push word
  return words


private def field (j : Json) (name : String) : String :=
  (j.getObjValAs? String name).toOption.getD ""

private def hashOK (s : String) := s.length == 64 && s.toList.all Char.isHexDigit

private def digest (text : String) : IO String := do
  let p ← IO.Process.output { cmd := "sha256sum" } text
  let hash := (p.stdout.take 64).toString
  unless p.exitCode == 0 && hashOK hash do error "import_failure" "Could not hash build input"
  return hash

private def regular (path : FilePath) : IO Bool := do
  if !(← path.pathExists) then return false
  return (← path.metadata).type == .file

private def sameFile (a b : FilePath) : IO Bool := do
  unless (← regular a) && (← regular b) do return false
  return (← IO.FS.realPath a) == (← IO.FS.realPath b)

private def discover (path : Option String) : IO FilePath := do
  let cwd ← IO.Process.getCurrentDir
  if let some file := path then
    let p := cwd / file
    unless ← regular p do
      error "missing_input" s!"Missing {p}. Reconfigure your project or run init again."
    return p
  let paths := #[cwd / "compile_commands.json",cwd / "build" / "compile_commands.json"]
  let found ← paths.filterM regular
  let #[file] := found
    | error (if found.isEmpty then "missing_input" else "ambiguous")
          ("Select a database with init --compile-commands PATH. Generate one with cmake -S . -B build " ++
           "-G Ninja -DCMAKE_CXX_COMPILER=clang++-22 -DCMAKE_EXPORT_COMPILE_COMMANDS=ON")
          [("choices",toJson (found.map FilePath.toString))]
  return file

private def arguments (row : Json) : Except String (Array String) := do
  let argv ← match row.getObjVal? "arguments", row.getObjVal? "command" with
    | .ok args, .error _ => fromJson? (α := Array String) args
    | .error _, .ok (.str cmd) => splitCommand cmd
    | _, _ => throw "Supply exactly one of an arguments array or a command string"
  unless !argv.isEmpty && argv.all singleLine do throw "Expected nonempty argv of single-line strings"
  return argv

private def parseEntry (root : FilePath) (i : Nat) (row : Json) : Except String Json := do
  let dir := field row "directory"
  let file := field row "file"
  unless !dir.isEmpty && !file.isEmpty && singleLine dir && singleLine file do
    throw "Expected nonempty directory and file strings"
  let directory := root / dir
  -- A wrapper or unsupported shell expression on an unrelated target should
  -- remain visible among the choices without preventing a valid selection.
  let args := match arguments row with
    | .ok argv => ("argv",toJson argv)
    | .error e => ("argumentError",.str e)
  return Json.mkObj [("index",toJson i),("directory",.str directory.toString),
    ("file",.str (directory / file).toString),args,("output",row.getObjValD "output")]

/-- Resolve the installed compiler independently of command contents. -/
private def installed (name : String) : IO FilePath := do
  let path := (← IO.getEnv "PATH").getD ""
  for dir in path.splitOn ":" do
    let dir := FilePath.mk dir
    if dir.isAbsolute && (← regular (dir / name)) then return dir / name
  error "missing_input" s!"Install {name} on PATH. Configure CMake with -DCMAKE_CXX_COMPILER=clang++-22"

private def installedClang22 (recorded : String) : IO FilePath := do
  try installed "clang++-22"
  catch _ =>
    let missing : IO FilePath := error "missing_input"
      "Put the trusted Clang 22 bin directory first on PATH, then run theseus doctor. Check the selected CMake driver before retrying."
      [("driver",.str recorded)]
    let p ← try installed "clang++" catch _ => missing
    let v ← IO.Process.output { cmd := p.toString, args := #["--version"] }
    if v.exitCode == 0 && v.stdout.contains "version 22." then return p
    missing

private def dottedVersion (s : String) : Bool :=
  (s.splitOn ".").all fun part => !part.isEmpty && part.toList.all Char.isDigit

-- The native driver reports darwin, but -MJ records the macosx deployment
-- triple. Both spellings can select a driver configuration file.
private def macTarget (s : String) : Bool :=
  ["arm64-apple-darwin", "arm64-apple-macosx"].any fun os =>
    s == os || (s.startsWith os && dottedVersion (s.drop os.length).toString)

private def targetOK (s : String) : Bool :=
  ["x86_64-linux-gnu","x86_64-pc-linux-gnu","x86_64-unknown-linux-gnu"].contains s ||
  macTarget s

private def standardOK (s : String) : Bool :=
  ["c++20","gnu++20","c++2a","gnu++2a"].contains s

private def outputOptions := ["-o","-MF","-MT","-MQ","-MJ"]

private def singleFlag (arg : String) : Bool :=
  ["-O","-O0","-O1","-O2","-O3","-Og","-Os","-Oz","-g","-g0","-g1","-g2","-g3",
   "-m64","-fPIC","-fpic","-fPIE","-fpie","-fexceptions","-frtti","-fno-omit-frame-pointer",
   "-ffp-contract=off","-pedantic","-pedantic-errors","-pthread","-stdlib=libstdc++",
   "-stdlib=libc++","--no-default-config"].contains arg ||
  (arg.startsWith "--target=" && targetOK (arg.drop 9).toString) ||
  (["-mlinker-version=", "-mmacos-version-min=", "-mmacosx-version-min="].any fun opt =>
    arg.startsWith opt && dottedVersion (arg.drop opt.length).toString) ||
  (arg.startsWith "-W" && arg.toList.all fun c => c.isAlphanum || ['-','_','='].contains c) ||
  (arg != "-I-" && !arg.startsWith "-isystem-after" && !arg.startsWith "-include-" &&
    ["-I","-D","-U","-isystem","-iquote","-idirafter","-include","-imacros","-isysroot",
     "--sysroot="].any fun pre =>
      arg.startsWith pre && arg.length > pre.length)

/-- Preserve driver argument order and source spelling. Discard only outputs
and dependency-emission options. Unknown switches fail before invoking Clang. -/
private def configure (choice : Json) : IO Json := do
  let dir := FilePath.mk (field choice "directory")
  let src := FilePath.mk (field choice "file")
  unless (← dir.isDir) && (← regular src) do
    error "missing_input" s!"Missing translation unit {src} or directory {dir}. Rebuild the selected unit."
  let argv ← IO.ofExcept (choice.getObjValAs? (Array String) "argv")
  let raw := argv[0]!
  let base := (FilePath.mk raw).fileName.getD ""
  let driver ← installedClang22 raw
  let unsupported := "Expected the installed Clang 22 driver (clang++-22 or clang++)."
  -- Clang's own -MJ rows spell the resolved binary as clang, with
  -- --driver-mode=g++. In both forms require the very same installed file.
  let cppName := ["clang++","clang++-22"].contains base
  unless cppName || ["clang","clang-22"].contains base do
    error "unsupported_option" unsupported [("driver",.str raw)]
  let exe ← if raw.contains '/' then pure (dir / raw) else installed base
  unless ← sameFile exe driver do
    error "unsupported_option" unsupported [("driver",.str raw)]
  let mut flags := #[]
  let mut inputs := #[]
  let mut lang := false
  let mut valueFor := ""
  let mut forcedCpp := false
  let mut cppMode := cppName
  let mut endOptions := false
  for arg in argv.toList.tail do
    if arg.startsWith "@" then error "unsupported_option" s!"Unsupported response file {arg}"
    if endOptions then
      unless ← sameFile (dir / arg) src do
        error "unsupported_option" s!"Expected only the selected input after --, found '{arg}'"
      inputs := inputs.push arg
    else if !valueFor.isEmpty then
      if arg.isEmpty || arg.startsWith "-" then
        error "invalid_input" s!"Missing or unsupported value after {valueFor}"
      unless outputOptions.contains valueFor do
        if valueFor == "-x" then
          unless arg == "c++" && inputs.isEmpty do
            error "unsupported_option" "Expected -x c++ before the source"
          forcedCpp := true
        if valueFor == "-target" && !targetOK arg then
          error "unsupported_option" s!"Unsupported target {arg}"
        if valueFor == "-arch" && !["arm64","x86_64"].contains arg then
          error "unsupported_option" s!"Unsupported arch {arg}"
        if valueFor == "--std" then
          unless standardOK arg do error "unsupported_option" s!"Unsupported language standard {arg}"
          lang := true
        flags := (flags.push valueFor).push arg
      valueFor := ""
    else if arg == "--" then endOptions := true
    else if outputOptions.contains arg || ["-I","-D","-U","-isystem","-iquote","-idirafter",
             "-include","-imacros","-isysroot","--sysroot","-x","-target","-arch","--std"].contains arg then
      valueFor := arg
    else if ["-c","-MD","-MMD","-MP"].contains arg ||
        ["-MF","-MT","-MQ","-MJ"].any (arg.startsWith ·) then continue
    else if arg == "--driver-mode=g++" then
      cppMode := true
      flags := flags.push arg
    else if arg == "-xc++" && inputs.isEmpty then
      forcedCpp := true
      flags := flags.push arg
    else if ["-std=","--std="].any (fun pre => arg.startsWith pre &&
        standardOK (arg.drop pre.length).toString) then
      flags := flags.push arg
      lang := true
    else if singleFlag arg then flags := flags.push arg
    else if !arg.startsWith "-" && (← sameFile (dir / arg) src) then inputs := inputs.push arg
    else
      error "unsupported_option" s!"Cannot represent '{arg}' faithfully. Use a supported Clang C++20 build."
        [("entry",choice)]
  unless valueFor.isEmpty do error "invalid_input" s!"Missing value after {valueFor}"
  unless cppMode do error "unsupported_option" unsupported [("driver",.str raw)]
  let #[input] := inputs | error "unsupported_option" "Expected exactly one matching source input"
  unless lang && (forcedCpp || ["cpp","cc","cxx","C","c++"].contains ((FilePath.mk input).extension.getD "")) do
    error "unsupported_option" "Expected a C++ translation unit and explicit -std=c++20 or -std=gnu++20"
  return ((choice.setObjVal! "compiler" (.str driver.toString)).setObjVal! "flags"
    (toJson flags)).setObjVal! "input" (.str input)

private def loadEntries (path : Option String) : IO (FilePath × String × Array (Json × Json)) := do
  let db ← discover path
  let source ← try IO.FS.readFile db catch e => error "invalid_input" s!"Cannot read {db}: {e}"
  let .ok rows := (Json.parse source).bind Json.getArr?
    | error "invalid_input" s!"Expected an array of compile command objects in {db}"
  if rows.isEmpty then error "invalid_input" s!"Empty compilation database {db}"
  let mut entries := #[]
  for row in rows, i in [:rows.size] do
    let choice ← match parseEntry (db.parent.getD ".") i row with
      | .ok x => pure x
      | .error e => error "invalid_input" s!"{db} entry {i}: {e}"
    entries := entries.push (choice,row)
  return (db,source,entries)

private def prepareEntry (db : FilePath) (choice : Json) (id : String) : IO Json := do
  if let .str message := choice.getObjValD "argumentError" then
    error "invalid_input" s!"{db} entry {choice.getObjValD "index"}: {message}"
  configure ((choice.setObjVal! "database" (.str db.toString)).setObjVal! "id" (.str id))

/-- A second selection must still identify the saved row. An ambiguous
translation unit (e.g. two target configurations) needs an explicit index. -/
def selectEntry (path tu : Option String) (index : Option Nat) (expected : Option String) : IO Json := do
  let (db,_,entries) ← loadEntries path
  let mut selected := #[]
  for (choice,row) in entries, i in [:entries.size] do
    if let some n := index then
      if n != i then continue
    if let some unit := tu then
      let src := FilePath.mk (field choice "file")
      unless ← sameFile src unit do continue
    if expected.isSome && index.isNone then
      if (← digest row.compress) != expected.getD "" then continue
    selected := selected.push (choice,row)
  let mismatch := error (α := Json) (if expected.isSome then "stale" else "ambiguous")
    "Build entry changed, absent or ambiguous. Review choices and run init --compile-commands PATH --entry INDEX"
    [("database",.str db.toString),("choices",.arr (entries.map Prod.fst))]
  let #[(choice,row)] := selected | mismatch
  let id ← digest row.compress
  if let some old := expected then
    if id != old then return ← mismatch
  prepareEntry db choice id

/-- NUL-delimited, ordered GNU checksum output handles spaces and punctuation
without relying on shell quoting or on sha256sum's printable path escapes. -/
def hashes (files : Array String) : IO Json := do
  let mut rows := []
  for i in [:files.size:128] do
    let batch := files.extract i (i+128)
    let result ← IO.Process.output { cmd := "sha256sum", args := #["-z","--"] ++ batch }
    if result.exitCode != 0 then error "import_failure" result.stderr
    let lines := result.stdout.splitOn "\x00"
    unless lines.length == batch.size + 1 && lines.getLast? == some "" do
      error "import_failure" "Incomplete sha256sum output"
    for line in lines, file in batch do
      let hash := (line.take 64).toString
      unless hashOK hash && line == hash ++ "  " ++ file do
        error "import_failure" s!"Could not hash {file}"
      rows := (file,.str hash) :: rows
  return Json.mkObj rows

/-- Clang emits normalized diagnostic pragmas in -E output. A source pragma
can silence -Werror=date-time even when it follows all command-line flags. -/
private def maySuppressTimeWarning (output : FilePath) : IO Bool :=
  IO.FS.withFile output .read fun h => do
    repeat
      let line ← h.getLine
      if line.isEmpty then return false
      if line.startsWith "#pragma " && line.contains " diagnostic " &&
          (line.contains "\"-Wdate-time\"" || line.contains "\"-Weverything\"") then return true
    return false

/-- Re-read all dependencies and hash the preprocessed unit, including macro
definitions. A prerequisite list alone misses changes such as pragma-once
tracking of file identity. Only the digest of the temporary output survives. -/
private def capture (entry : Json) (databaseHash : Option String) : IO Json := IO.FS.withTempDir fun temp => do
  let db := field entry "database"
  let dir := FilePath.mk (field entry "directory")
  let file := FilePath.mk (field entry "file")
  let compiler ← installedClang22 (field entry "compiler")
  unless field entry "compiler" == compiler.toString do
    error "stale" "The installed compiler changed. Run init again."
  let flags ← IO.ofExcept (entry.getObjValAs? (Array String) "flags")
  let run (extra : Array String) (env : Array (String × Option String) := #[]) := IO.Process.output {
    env := env,
    cmd := "timeout", cwd := some dir, args := #["120",compiler.toString] ++ flags ++ extra ++
      #["--",field entry "input"] }
  -- Ask the same driver for its effective frontend plan, including implicit
  -- search roots and target. The plan is evidence only. Never execute it.
  if (← IO.getEnv "CCC_OVERRIDE_OPTIONS").isSome then
    error "unsupported_option" "Unset CCC_OVERRIDE_OPTIONS to use the recorded Clang arguments"
  let plan ← run #["-###","-fsyntax-only"]
  if plan.exitCode == 124 then error "budget_exhausted" "Clang driver exceeded 120 seconds"
  let lines := plan.stderr.splitOn "\n"
  let version := String.intercalate "\n" (lines.take 4)
  let isDarwin := lines.any (fun line => line.startsWith "Target: " && macTarget (line.drop 8).toString)
  unless plan.exitCode == 0 && version.contains "clang version 22." &&
      lines.any (fun line => line.startsWith "Target: " && targetOK (line.drop 8).toString) &&
      plan.stderr.contains "\"-cc1\"" do
    error "unsupported_option" s!"Expected LP64 Clang 22. Driver reported {plan.stderr}"
  let cfgFiles := lines.filterMap fun line =>
    (line.dropPrefix? "Configuration file: ").map (·.trimAscii.toString)
  if !cfgFiles.isEmpty && !isDarwin then
    error "unsupported_option" "Implicit Clang configuration files are unsupported"
      [("driverPlan",.str plan.stderr)]
  let cfgHashes ← if cfgFiles.isEmpty then pure (Json.mkObj []) else hashes cfgFiles.toArray
  if plan.stderr.contains "\"-include-pch\"" then
    error "unsupported_option" "Clang selected a precompiled header via -include. Use a build without .pch or .gch files."
      [("driverPlan",.str plan.stderr)]
  let temp ← IO.FS.realPath temp
  let output := (temp / "unit.ii").toString
  let timeCheck := if (← IO.getEnv "SOURCE_DATE_EPOCH").isSome then #[] else #["-Werror=date-time"]
  let fixTime := "Use the same fixed SOURCE_DATE_EPOCH in the project build and in Theseus."
  let result ← run (timeCheck ++ #["-E","-dD","-MD","-MT","unit","-MF","-","-o",output])
  if result.exitCode == 124 then error "budget_exhausted" "Clang dependency scan exceeded 120 seconds"
  if result.exitCode != 0 then
    if result.stderr.contains "-Wdate-time" then
      error "unsupported_option" (result.stderr.trimAscii.toString ++ "\n" ++ fixTime)
    let escaped := dir.toString.replace "'" "'\\''"
    error "import_failure" (result.stderr.trimAscii.toString ++
      s!"\nPrepare generated headers with cmake --build '{escaped}' or reconfigure the selected tree.")
  let names ← match makeWords result.stdout with
    | .ok paths => pure paths
    | .error e => error "import_failure" e
  let paths := names.map fun (name : String) => (dir / FilePath.mk name).toString
  let some first := paths[0]? | error "import_failure" "Missing source dependency"
  unless (← IO.FS.realPath (FilePath.mk first)) == (← IO.FS.realPath file) do
    error "import_failure" s!"Dependency rule does not start with {file}"
  let deps ← hashes paths
  let files := #[compiler.toString,output]
  let tools ← hashes (if databaseHash.isSome then files else files.push db)
  if !timeCheck.isEmpty && (← maySuppressTimeWarning output) then
    -- Probe only for suppressed diagnostics. Neither probe supplies the
    -- imported program, which always uses the real build environment.
    for epoch in ["0", "2147483647"] do
      let probe := (temp / "probe.ii").toString
      let alt ← run #["-E","-dD","-o",probe] #[("SOURCE_DATE_EPOCH",some epoch)]
      if alt.exitCode == 124 then error "budget_exhausted" "Clang time check exceeded 120 seconds"
      if alt.exitCode != 0 then error "import_failure" alt.stderr
      unless (← hashes #[probe]).getObjValD probe == tools.getObjValD output do
        error "unsupported_option" ("Preprocessing depends on the clock. " ++ fixTime)
  let mut environment := []
  for key in ["CPATH","CPLUS_INCLUDE_PATH","C_INCLUDE_PATH","GCC_EXEC_PREFIX",
      "COMPILER_PATH","SOURCE_DATE_EPOCH","GCC_INSTALL_PREFIX","SDKROOT"] do
    environment := (key,toJson (← IO.getEnv key)) :: environment
  return Json.mkObj [("entry",entry),("clang",.str version),
    ("dependencies",deps),("database",(databaseHash.map Json.str).getD (tools.getObjValD db)),
    ("configFiles",cfgHashes),
    ("driverPlanHash",.str (← digest plan.stderr)),("preprocessedHash",tools.getObjValD output),
    ("driverHash",tools.getObjValD compiler.toString),("environment",.mkObj environment)]

def evidence (entry : Json) : IO Json := do
  let db := field entry "database"
  let .ok i := entry.getObjValAs? Nat "index" | error "invalid_input" "Missing command index"
  let current ← selectEntry (some db) none (some i) (some (field entry "id"))
  unless current == entry do error "stale" "Build selection changed. Re-run init."
  capture current none

/-- Parse and hash the database once during discovery. Each callback can handle
    a failed configuration independently. The evidence action closes over a
    validated command only. Discard the whole scan if the database changes. -/
def mapEntries {α : Type} (path : Option String)
    (visit : Json → IO (Json × IO Json) → IO α) : IO (FilePath × Array α) := do
  let (db,source,entries) ← loadEntries path
  let id ← digest source
  let mut results := #[]
  for (choice,row) in entries do
    let prepare : IO (Json × IO Json) := do
      let entry ← prepareEntry db choice (← digest row.compress)
      return (entry,capture entry (some id))
    results := results.push (← visit choice prepare)
  let unchanged ← try pure ((← IO.FS.readFile db) == source) catch _ => pure false
  unless unchanged do
    error "stale" "Compilation database changed during discovery. Repeat the scan."
  return (db,results)

end Theseus.Terminal.Database
