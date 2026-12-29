"""Check the imported call sites, then compare complete result sets at the CLI."""
from itertools import permutations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/theseus"
SOURCE = Path("tests/argument_events.cpp")


def prove(work):
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + path.strip())

    def run(*args):
        subprocess.run(args, cwd=ROOT, env=env, check=True)

    imported = work / "Calls.lean"
    run(CLI, "import", SOURCE, imported, "--name", "Example.calls", "--library", "--write")
    for src in [imported, Path("tests/ArgumentEvents.lean")]:
        run("lean", "-DwarningAsError=true", "-R", src.parent, "-o", work / (src.stem + ".olean"), src)
    run("leanchecker", "--fresh", "-v", "ArgumentEvents")


def results(work, call, first, all_results):
    file = work / "run.cpp"
    file.write_text((ROOT / SOURCE).read_text() + f"\nint main() {{ return {call}; }}\n")
    for flags, want in [([], {first}), (["--all"], all_results)]:
        actual = subprocess.check_output([CLI, *flags, file], cwd=ROOT, text=True).splitlines()
        expected = {f"ok {v}" for v in want}
        if flags:
            expected.add("complete")
        if set(actual) != expected:
            raise AssertionError((call, flags, actual, expected))
    print(f"{call} returned {first} by default and {sorted(all_results)} across all orders")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="theseus-calls-") as tmp:
        work = Path(tmp).resolve()
        results(work, "two(0)", 1, {1, 11})
        results(work, "three(0)", 12, {100*a + 10*b + c for a, b, c in permutations(range(3))})
        results(work, "filter(0,100,200,false)", 100, {75, 100, 125})
        results(work, "filter(0,100,200,true)", 100, {100})
        prove(work)
