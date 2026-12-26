"""Run after lake build theseus Theseus.Repairability.Candidate Theseus.Repairability.DiscoveryFinite."""
import os
from pathlib import Path
import subprocess
import tempfile


here = Path(__file__).resolve().parent
repo = here.parents[2]
cli = repo / ".lake/build/bin/theseus"

with tempfile.TemporaryDirectory() as tmp:
    out = Path(tmp)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, text=True)
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + paths.strip(), LEAN_NUM_THREADS="1")

    def run(*cmd):
        subprocess.run(cmd, cwd=repo, env=env, check=True)

    run(cli, "import", here / "patch.cpp", out / "Fixture.lean", "--name", "App.program",
        "--library", "--write")
    run("lean", "--root", tmp, "-o", out / "Fixture.olean", out / "Fixture.lean")
    run("lean", "-DwarningAsError=true", "--run", here / "Check.lean", tmp)
    run("lean", "-DwarningAsError=true", "--root", tmp, out / "Spec.lean")

    # The readable C++ uses positional parameter names. Exercise the same
    # two rows as the certified AST as well as the default branch.
    with (out / "patch.cpp").open("a") as cpp:
        cpp.write("""
int decode(int input) { return replacement_1(replacement_0(replacement_0(input)), 9); }
int main() { return decode(0) != 1 || decode(1) != 0 || replacement_1(0, 8) != 0; }
""")
    run("clang++", "-std=c++20", "-pedantic-errors", out / "patch.cpp", "-o", out / "test")
    run(out / "test")
