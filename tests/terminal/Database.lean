import Theseus.Terminal.Database
import Theseus.Frontend.Project

/-! Run with lake env lean --run tests/terminal/Database.lean -/
open System Lean Theseus.Terminal.Database

private def checkThat (b : Bool) (why : String) : IO Unit := do
  unless b do throw <| IO.userError why

private def fails (status : String) (action : IO Json) (part : String := "") : IO Unit := do
  try discard action catch e =>
    let .ok j := Json.parse e.toString | throw e
    checkThat (j.getObjValD "status" == .str status && e.toString.contains part)
      s!"Expected {status} {part}, got {e}"
    return
  throw <| IO.userError s!"Expected failure {status}"

private def cmake := "cmake_minimum_required(VERSION 3.20)
project(Entries LANGUAGES CXX)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
set(CMAKE_CXX_EXTENSIONS OFF)
configure_file(generated.in \"generated headers/gen.hpp\" COPYONLY)
foreach(i IN ITEMS 7 8)
  add_library(case${i} STATIC \"source code.cpp\")
  target_compile_features(case${i} PRIVATE cxx_std_20)
  target_include_directories(case${i} PRIVATE \"${CMAKE_CURRENT_BINARY_DIR}/generated headers\")
  target_compile_options(case${i} PRIVATE -DOLD -UOLD -include \"${CMAKE_CURRENT_SOURCE_DIR}/force.hpp\")
  target_compile_definitions(case${i} PRIVATE SELECT=${i})
endforeach()
"

private def source := "#include \"gen.hpp\"
#if !defined(GENERATED) || !defined(FORCED) || defined(OLD)
#error wrong build
#endif
int test() {
#if SELECT == 7
  return 7;
#else
  return 8;
#endif
}
"

private def term (j : Json) : IO String := do
  let s ← Theseus.Frontend.Project.select j (some "test()")
  IO.ofExcept (s.getObjValAs? String "source")

/- Check against Clang's actual arguments format. -MJ writes one record
with a trailing comma for a build system to concatenate into an array. -/
private def clangEntry (args : Array String) (expected : String) : IO Unit := do
  discard <| IO.Process.run {
    cmd := "clang++-22", cwd := some "build",
    args := #["-MJ","fragment.json","-o","fragment.o"] ++ args.extract 1 args.size}
  let fragment := (← IO.FS.readFile "build/fragment.json").trimAscii
  checkThat (fragment.endsWith ",") "missing Clang database fragment"
  let db := "fragments.json"
  IO.FS.writeFile db ("[" ++ (fragment.dropEnd 1).toString ++ "]")
  let read := selectEntry (some db) none none none
  let entry ← read
  discard <| evidence entry
  checkThat ((← term entry) == expected) "Clang -MJ did not reproduce the selected translation"
  let argv ← IO.ofExcept (entry.getObjValAs? (Array String) "argv")
  let flags ← IO.ofExcept (entry.getObjValAs? (Array String) "flags")
  for arg in argv do
    if arg.startsWith "-mlinker-version=" || arg.startsWith "-mmacos" || arg.startsWith "--target=" then
      checkThat (flags.contains arg) s!"lost Clang -MJ flag {arg}"
  let stripped := argv.filter (· != "--driver-mode=g++")
  IO.FS.writeFile db (Json.arr #[entry.setObjVal! "arguments" (toJson stripped)]).compress
  fails "unsupported_option" read "clang++-22"

/- #pragma once uses file identity. Splitting a hard link changes the
translation without changing any file path or content in the dependency map. -/
private def preprocessing (entry : Json) : IO Unit := do
  let header := "#pragma once
#ifdef PICK
#undef PICK
#define PICK 8
#else
#define PICK 7
#endif
"
  IO.FS.writeFile "once.hpp" header
  discard <| IO.Process.run {cmd := "ln", args := #["once.hpp","again.hpp"]}
  IO.FS.writeFile "source code.cpp"
    "#include \"once.hpp\"\n#include \"again.hpp\"\nint test() {return PICK;}\n"
  let before ← evidence entry
  let body ← term entry
  checkThat (before == (← evidence entry)) "temporary preprocessing paths leaked into evidence"
  IO.FS.removeFile "again.hpp"
  IO.FS.writeFile "again.hpp" header
  let after ← evidence entry
  checkThat (body != (← term entry)) "expected distinct #pragma once translations"
  checkThat (before.getObjValD "dependencies" == after.getObjValD "dependencies" &&
    before.getObjValD "preprocessedHash" != after.getObjValD "preprocessedHash")
    "missed changed preprocessing with byte-identical dependencies"
  let silence := "#pragma clang diagnostic ignored \"-Wdate-time\"\n"
  IO.FS.writeFile "source code.cpp" (silence ++ "int test() {return 0;}\n")
  discard <| evidence entry
  for macroName in ["__TIME__", "__DATE__", "__TIMESTAMP__", silence ++ "__TIME__",
      "#pragma GCC diagnostic ignored \"-Weverything\"\n__DATE__"] do
    IO.FS.writeFile "source code.cpp" s!"const char *stamp =\n{macroName};\n"
    if (← IO.getEnv "SOURCE_DATE_EPOCH").isNone then
      fails "unsupported_option" (evidence entry) "SOURCE_DATE_EPOCH"
    else
      checkThat ((← evidence entry) == (← evidence entry)) "epoch did not stabilize active time macro"
  IO.FS.writeFile "source code.cpp" source
  discard <| IO.Process.run {
    cmd := "clang++-22",
    args := #["-std=c++20","-x","c++-header","force.hpp","-o","force.hpp.pch"]}
  fails "unsupported_option" (evidence entry) "precompiled header"
  IO.FS.removeFile "force.hpp.pch"

private def exercise : IO Unit := do
  let quoted ← IO.ofExcept (splitCommand "-I'path with spaces'/inc -DMSG=\\\"hello\\\" \"\" 'literal$'")
  checkThat (quoted == #["-Ipath with spaces/inc", "-DMSG=\"hello\"", "", "literal$"])
    "quoted argument boundaries changed"
  let prerequisites ← IO.ofExcept (makeWords "unit: main.cpp \\\n  unusual\\ directory/cost$$\\#1.hpp\n")
  checkThat (prerequisites == #["main.cpp", "unusual directory/cost$#1.hpp"])
    "escaped Make paths changed"
  checkThat ((← IO.ofExcept (makeWords "unit: file\\ \n")) == #["file "])
    "trailing space in dependency name was trimmed"
  for bad in ["unit: a.cpp $(more)", "unit: a.cpp\nother: b.cpp", "unit: a.cpp truncated\\"] do
    if let .ok _ := makeWords bad then throw <| IO.userError "accepted malformed Make input"
  let select := selectEntry none none none none
  fails "missing_input" select
  IO.FS.writeFile "CMakeLists.txt" cmake
  IO.FS.writeFile "generated.in" "#define GENERATED 1\n"
  IO.FS.writeFile "force.hpp" "#define FORCED 1\n"
  IO.FS.writeFile "source code.cpp" source
  discard <| IO.Process.run {
    cmd := "cmake", args := #["-S",".","-B","build","-G","Ninja","-DCMAKE_CXX_COMPILER=clang++-22"]}
  discard <| IO.Process.run {cmd := "cmake", args := #["--build","build"]}
  fails "ambiguous" select "choices"
  fails "ambiguous" (selectEntry none (some "source code.cpp") none none)
  let first ← selectEntry none (some "source code.cpp") (some 0) none
  let second ← selectEntry (some "build/compile_commands.json") none (some 1) none
  let id ← IO.ofExcept (first.getObjValAs? String "id")
  fails "stale" (selectEntry none none (some 1) (some id))
  checkThat ((← selectEntry none none (some 0) (some id)) == first) "lost saved selection"
  let original ← evidence first
  let (path,scan) ← mapEntries none fun _ prepare => do
    let (entry,live) ← prepare
    return (entry,← live)
  checkThat (scan == #[(first,original),(second,← evidence second)])
    "batch discovery must agree with individual build pins"
  let saved ← IO.FS.readFile path
  fails "stale" (do
    discard <| mapEntries none fun _ _ => IO.FS.writeFile path (saved ++ "\n")
    return .null) "database changed"
  IO.FS.writeFile path saved
  checkThat ((← evidence first) == original && !(original.getObjValD "driverPlanHash").isNull)
    "missing or unstable driver plan"
  checkThat ((← term first) != (← term second)) "selected macro did not affect the translation"
  let gen := "build/generated headers/gen.hpp"
  IO.FS.writeFile gen "#define GENERATED 2\n"
  checkThat ((← evidence first) != original) "generated header edit went unnoticed"
  IO.FS.removeFile gen
  fails "import_failure" (evidence first) "gen.hpp"
  IO.FS.writeFile gen "#define GENERATED 1\n"
  let db := "compile_commands.json"
  let writeEntry (body : Json) :=
    IO.FS.writeFile db (Json.arr #[(Json.mkObj [("directory",.str "build"),
      ("file",.str "../source code.cpp")]).mergeObj body]).compress
  let args := #["clang++-22","-std=c++20","-DSELECT=7","-I","generated headers",
    "-include","../force.hpp","-c","../source code.cpp"]
  let read := selectEntry (some db) none none none
  writeEntry (Json.mkObj [("arguments",toJson args)])
  fails "ambiguous" select
  let j ← read
  discard <| evidence j
  checkThat ((← term j) == (← term first)) "relative arguments disagreed with quoted CMake command"
  clangEntry args (← term first)
  preprocessing j
  let mixed := Json.arr #[Json.mkObj [("directory",.str "build"),("file",.str "other.cpp"),
    ("command",.str "echo unrelated && touch forbidden")],j.setObjVal! "arguments" (toJson args)]
  IO.FS.writeFile db mixed.compress
  fails "ambiguous" read "argumentError"
  fails "invalid_input" (selectEntry (some db) none (some 0) none) "Unsupported unquoted"
  checkThat ((← term (← selectEntry (some db) (some "source code.cpp") none none)) == (← term j))
    "unrelated shell syntax prevented translation"
  IO.FS.writeFile "build/macros.hpp" "#define SELECT 7\n"
  IO.FS.createDirAll "build/later"
  IO.FS.writeFile "build/later/gen.hpp" "#error wrong include order\n"
  -- Compare the same ABI. Darwin and Linux mangle test() differently.
  let target := (← IO.Process.run {cmd := "clang++-22", args := #["-dumpmachine"]}).trimAscii.toString
  let ordered := #["clang++-22","--std=c++20","-target",target,"-xc++",
    "-Igenerated headers","-Ilater","-DOLD","-UOLD","-imacrosmacros.hpp","-include../force.hpp",
    "-c","-MD","-MFforbidden.d","-MTunit","-MJforbidden.json","--","../source code.cpp"]
  writeEntry (Json.mkObj [("arguments",toJson ordered)])
  let joined ← read
  discard <| evidence joined
  checkThat ((← term joined) == (← term first)) "lost include order or joined arguments"
  for path in ["build/forbidden.d","build/forbidden.json"] do
    checkThat (!(← (FilePath.mk path).pathExists)) s!"emitted recorded compilation output {path}"
  writeEntry (Json.mkObj [("arguments",toJson (ordered.set! 5 "-Ilater"))])
  fails "import_failure" (do evidence (← read)) "wrong include order"
  let argv := "clang++-22 -std=c++20 -DSELECT=7 -I 'generated headers' -include ../force.hpp -c ../source\\ code.cpp"
  writeEntry (Json.mkObj [("command",.str argv)])
  fails "stale" (evidence j)
  checkThat ((← read).getObjValD "argv" == toJson args) "POSIX quoting mismatch"
  for bad in ["; touch forbidden"," $(touch forbidden)"," `touch forbidden`"," 'oops"] do
    writeEntry (Json.mkObj [("command",.str (argv ++ bad))])
    fails "invalid_input" read
  checkThat (!(← (FilePath.mk "forbidden").pathExists)) "shell executed"
  -- Exercise the Darwin fragment spellings even on the Linux CI runner.
  let mac := #["-mlinker-version=1266.8", "-mmacos-version-min=28", "--target=arm64-apple-macosx28.0.0"]
  writeEntry (Json.mkObj [("arguments",toJson (args ++ mac))])
  let flags ← IO.ofExcept ((← read).getObjValAs? (Array String) "flags")
  checkThat (flags.extract (flags.size - mac.size) flags.size == mac) "changed macOS driver options"
  let darwin := #["-mmacosx-version-min=14", "--target=arm64-apple-darwin23.0.0"]
  writeEntry (Json.mkObj [("arguments",toJson (args ++ darwin))])
  discard read
  for bad in ["-mlinker-version=","-mlinker-version=1.foo","-mlinker-version=1..2",
      "-mlinker-version=1.","-mmacos-version-min=","-mmacosx-version-min=12beta",
      "--target=arm64-apple-macosx28..0","--target=arm64-apple-darwinbad","--target=arm64-apple-ios18.0",
      "-m32","-fwrapv","-Xclang","@rsp","-include-pch","-include-pchFILE",
      "-I-","-isystem-afterDIR","--target","--target=aarch64-linux-gnu","--driver-mode=cl"] do
    writeEntry (Json.mkObj [("arguments",toJson (args.push bad))])
    fails "unsupported_option" read
  writeEntry (Json.mkObj [("arguments",toJson args),("command",.str argv)])
  fails "invalid_input" read
  writeEntry (Json.mkObj [("arguments",toJson (args.set! 0 "/bin/true"))])
  fails "unsupported_option" read
  IO.FS.writeFile db "{"
  fails "invalid_input" read
  IO.FS.writeFile db "[]"
  fails "invalid_input" read

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let old ← IO.Process.getCurrentDir
  try
    IO.Process.setCurrentDir dir
    exercise
    IO.println "Clang database integration passed"
  finally IO.Process.setCurrentDir old
