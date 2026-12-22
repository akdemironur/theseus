import Theseus.Terminal.Feedback

/-! A client of final verification for defined singleton lower_bound cases.
The JSON selects observations to check. It cannot provide the evidence.
Native replay is a separate opt-in observation of trusted project code. -/
namespace Theseus.Terminal.Playback

open Lean System

private def integer (j : Json) (name : String) : IO Int := do
  let .ok n := j.getObjValAs? Int name | reject "invalid_input" s!"Expected an integer in {name}"
  unless -2147483648 ≤ n && n ≤ 2147483647 do
    reject "invalid_input" s!"Expected a signed 32-bit value for {name}"
  return n

/-- Bind the requested trace to a checked conjunct of precisely this target. -/
private def witness (value key observed : Int) : String :=
  "import Proof\nimport Theseus.Framework.Playback\nopen Theseus Framework.Playback\n" ++
  "theorem playbackWitness : Reaches App.program .all " ++
  s!"(start App.symbol (singleton ({value})) ({key})) (.final (.normal ({observed}))) := by\n" ++
  "  first | exact App.result | exact App.result.1 | exact App.result.2 | exact App.result.2.1 " ++
  "| exact App.result.2.2.1 | exact App.result.2.2.2.1\n"

private def regression (value key expected : Int) : String :=
  "#include <cstdio>\nint lower_bound(const int*, int, int);\n" ++
  "int main() {\n  const int xs[] = {" ++ toString value ++ "};\n" ++
  s!"  int got = lower_bound(xs, 1, {key});\n" ++
  "  std::printf(\"%d\\n\", got);\n  return got == " ++ toString expected ++ " ? 0 : 1;\n}\n"

private def execute (p : Project) (timeout : Nat) (source : String) (expected observed : Int) :
    IO Json := IO.FS.withTempDir fun dir => do
  let flags ← IO.ofExcept (p.entry.getObjValAs? (Array String) "flags")
  let compiler := str p.entry "compiler"
  let build := FilePath.mk (str p.entry "directory")
  let object := (dir / "unit.o").toString
  let sample := (dir / "regression.cpp").toString
  let exe := (dir / "regression").toString
  IO.FS.writeFile sample source
  let invoke (cwd : FilePath) (argv : Array String) := IO.Process.output {
    cmd := "timeout", args := #["--kill-after=2",toString timeout] ++ argv, cwd := some cwd }
  for (cwd,argv) in [(build,#[compiler] ++ flags ++ #["-o",object,"-c","--",str p.entry "input"]),
                    (dir,#[compiler,"-std=c++20",sample,object,"-o",exe])] do
    let r ← invoke cwd argv
    if r.exitCode != 0 then
      return status (if r.exitCode == 124 then "budget_exhausted" else "compilation_failure")
        [("diagnostic",js r.stderr)]
  let r ← invoke dir #[exe]
  let got := r.stdout.trimAscii.toString.toInt?
  let ok := got.isSome && r.exitCode == (if got == some expected then 0 else 1)
  let code := if !ok then "inconclusive" else if got != some observed then "different_observation"
    else if observed == expected then "passed" else "regression_reproduced"
  return status code [("actual",toJson got),("exit",toJson r.exitCode.toNat),("diagnostic",js r.stderr)]

def run (p : Project) (timeout : Nat) (native : Bool) : IO Json := do
  unless str p.decl "signature" == "lower_bound(const int *, int, int)" &&
      str p.decl "result" == "int" && (field p.decl "receiver").isNull do
    reject "unsupported" "Playback expects lower_bound(const int*, int, int) and a singleton witness"
  let snap ← p.snapshot
  let request ← read (p.dir / "playback.json")
  unless num request "schema" == 1 do reject "invalid_input" "Expected playback.json schema 1"
  let value ← integer request "value"
  let key ← integer request "key"
  let observed ← integer request "observed"
  let expected : Int := if value < key then 1 else 0
  let source := witness value key observed
  let checked ← p.check "verify" true timeout (some ("TerminalWitness",source))
  if str checked "status" != "verified" then return checked
  p.current snap
  let test := regression value key expected
  let result ← if native then execute p timeout test expected observed else pure (status "disabled")
  p.current snap
  return (status "played" [
    ("input",request),("expected",toJson expected),("observed",toJson observed),
    ("model",js (if observed == expected then "matching_sample" else "witnessed_mismatch")),
    ("scope",js "One permitted modeled invocation. Native execution is corroboration only."),
    ("evidence",js source),("regression_cpp",js test),("native",result),
    ("lock",field checked "lock"),("replayed",field checked "replayed"),
    ("kernel_ms",field checked "kernel_ms")]).mergeObj p.summary

end Theseus.Terminal.Playback
