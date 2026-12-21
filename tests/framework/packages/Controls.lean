import SourcePackage

/-! Exercise the installer on generated data. No package proof is run here. -/
namespace PackageControls
open System Lean SourcePackage

def refuses (reason : String) (attempt : IO Unit) : IO Unit := do
  let failure ← try
      attempt
      pure none
    catch err => pure (some err.toString)
  let some msg := failure | throw (IO.userError s!"missing rejection {reason}")
  requireThat (msg.contains reason) s!"wrong reason {msg}, expected {reason}"
  IO.println s!"rejected {reason}"

def fixture (out : FilePath) (tag : String) (p : Plan) : IO FilePath := do
  let dir := out / tag
  validate p
  publish "." dir p
  return dir

def test : IO Unit := do
  let some folder ← IO.getEnv "PACKAGE_CONTROLS" | throw (IO.userError "set PACKAGE_CONTROLS")
  let out : FilePath := folder
  IO.FS.createDir out
  let recipes : FilePath := "verification/deterministic/packages"
  let a : Plan ← readData (recipes / "A.json")
  let b : Plan ← readData (recipes / "B.json")
  let both : Plan ← readData (recipes / "Both.json")
  let project := out / "client"
  let first ← fixture out "first" a
  let second ← fixture out "second" b
  let combined ← fixture out "combined" both
  install first project
  install first project
  refuses "missing dependency B" (install combined project)
  let conflict ← fixture out "conflict" { b with exports := ["Accumulator"] }
  refuses "conflicting declaration Accumulator" (install conflict project)
  let changed ← fixture out "changed" { a with version := 2 }
  refuses "conflicting package A" (install changed project)
  install second project
  let old ← fixture out "old" { both with needs := [⟨"A", 2⟩, ⟨"B", 1⟩] }
  refuses "incompatible version A" (install old project)
  let absent := "examples/deterministic/b/owner.hpp"
  let short ← fixture out "short" { b with sources := b.sources.erase absent }
  refuses ("missing source dependency " ++ absent) (install short (out / "missing"))
  let altered ← fixture out "altered" b
  IO.FS.writeFile (altered / "src" / absent) "// changed\n"
  refuses ("stale input " ++ absent) (install altered project)
  let binary ← fixture out "binary" b
  newFile (binary / "src" / "B.olean") ByteArray.empty
  refuses "unexpected member src/B.olean" (install binary project)
  let wrong ← fixture out "pins" b
  let prior ← readBundle wrong
  IO.FS.writeFile (wrong / "bundle.json") (toJson { prior with pins := [] }).pretty
  refuses "incompatible verifier" (install wrong project)
  refuses "invalid source path" (validate { b with sources := ["../owner.hpp"] })
  refuses "invalid module group" (validate { a with parts := [⟨"link","/tmp",["Bad"]⟩] })
  refuses "incompatible package format" (validate { a with schema := 99 })
  install combined project
  let order := (← closure (← installed project) "Both").map (·.plan.name)
  requireThat (order == ["A", "B", "Both"]) "dependency order"
  IO.println "checked 12 installation controls"

#eval test

end PackageControls
