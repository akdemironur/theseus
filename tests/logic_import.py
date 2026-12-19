"""Exercise the path importer, including a source-only edit."""
from pathlib import Path
import subprocess
import sys
import tempfile

with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / "0x123 source file.cpp"
    dst = Path(tmp) / "Demo.lean"
    cmd = [sys.executable, "scripts/logic_import.py", str(src), str(dst), "--name", "Trial.demo"]
    src.write_text(Path("examples/reference.cpp").read_text())
    subprocess.run([*cmd, "--write"], check=True)
    subprocess.run(cmd, check=True)
    old = dst.read_text()
    if str(src) not in old:
        raise RuntimeError("Source path was damaged during ID normalization")
    dst.write_text(old.replace('"d0"', '"d999"', 1))
    modified = subprocess.run(cmd, capture_output=True, text=True)
    if modified.returncode == 0 or "stale translation" not in modified.stderr:
        raise RuntimeError("An edited translation passed the recheck")
    dst.write_text(old)
    src.write_text(src.read_text() + "// trailing comment\n")
    stale = subprocess.run(cmd, capture_output=True, text=True)
    if stale.returncode == 0 or "stale translation" not in stale.stderr or dst.read_text() != old:
        raise RuntimeError("Source-only change escaped stale check")
    src.write_text("int main() { return 0; }\n")
    subprocess.run([*cmd, "--write"], check=True)

    # A path import followed by two calls, with a stale precondition between
    # them. The frame and the referent have distinct locations.
    src.write_text("""int step(int& x) { --x; x++; ++x; x--; ++x; return x; }
int main() {
  int x = 1;
  int y = 4;
  int a = step(x);
  int b = step(x);
  return a + b + y;
}
""")
    subprocess.run([*cmd, "--write"], check=True)
    proof = """open Theseus Theseus.Logic

theorem step_spec (n : Int) (lo : Fits (n-1)) (hi : Fits (n+1)) :
    cpp_ref Trial.demo "step" [n ↦ n+1] returns n+1 := by
  cpp_function
  all_goals repeat (cpp_store; first | cpp_range | skip)
  cpp_return <;> omega

set_option maxHeartbeats 2000000 in
example : VerifiedMain Trial.demo (· = 9) (fun _ => False) := by
  have first := step_spec 1 (by cpp_range) (by cpp_range)
  have next := step_spec 2 (by cpp_range) (by cpp_range)
  cpp_main
  cpp_local x
  cpp_local y
  fail_if_success cpp_use first framing x
  cpp_use first framing y
  fail_if_success cpp_use first
  cpp_use next
  cpp_finish
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                   input="import Theseus.Logic\n" + dst.read_text() + "\n" + proof)

    # A returned postfix increment has no lvalue-to-rvalue cast. The old
    # value is the result, even when the caller also reads the new value.
    src.write_text("""int f(int& x) { return x++; }
int main() {
  int x = 2;
  int a = f(x);
  return a + x;
}
""")
    subprocess.run([*cmd, "--write"], check=True)
    proof = """open Theseus Theseus.Logic

theorem post_spec (n : Int) (lo : Fits n) (hi : n < 2147483647) :
    cpp_ref Trial.demo "f" [n ↦ n+1] returns n := by
  cpp_function
  cpp_return
  · guard_target = Fits (n+1)
    fail_if_success (clear hi; cpp_range)
    cpp_range
  · rfl
  · rfl

set_option maxHeartbeats 2000000 in
example : VerifiedMain Trial.demo (· = 5) (fun _ => False) := by
  cpp_main
  cpp_local x
  cpp_use (post_spec 2 (by cpp_range) (by cpp_range))
  cpp_finish
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], text=True, check=True,
                   input="import Theseus.Logic\n" + dst.read_text() + "\n" + proof)
