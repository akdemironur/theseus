"""Produce and independently replay the three proof bundles for the blur example."""
import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parents[1] / ".lake/build/bin/theseus"


def check(work, source, cli, compiler):
    def run(*args):
        result = subprocess.run([cli, *args, "--json"], cwd=work,
                                capture_output=True, text=True)
        if result.returncode:
            raise SystemExit(result.stderr + result.stdout)
        return json.loads(result.stdout)

    work.mkdir()
    src = work / source
    shutil.copyfile(HERE / source, src)
    shutil.copyfile(HERE / "reference.json", work / "reference.json")
    command = dict(file=str(src), directory=str(work),
                   arguments=[compiler, "-std=c++20", "-c", str(src)])
    (work / "compile_commands.json").write_text(json.dumps([command]))
    run("init")
    run("inspect", "--target", "demo", "--function", "filter(int, int, int)")
    run("generate", "--target", "demo")
    seed = json.loads((work / "reference.json").read_text())["permutations"]
    inputs = set(itertools.permutations(seed))
    fixed = source == "sequenced.cpp"
    analyses = ["requirements"] if fixed else ["repairability", "requirements"]
    for mode in analyses:
        print(f"{source}  {mode}", flush=True)
        r = run(mode, "--target", "demo", "--editable", "blur",
                "--request", "reference.json", "--out", mode)
        if r.get("trust", {}).get("replay") != "empty-kernel" or r["boundary"]["profile"] != "semantic":
            raise SystemExit(f"Missing replay. {r.get('message')}")
        rows = r["derivedCases"]
        if len(rows) != 6 or {tuple(xs) for xs, _ in rows} != inputs:
            raise SystemExit("Missing permutation")
        if any((a + b + b + c) // 4 != value for (a, b, c), value in rows):
            raise SystemExit("Unexpected reference value")
        if fixed:
            if not r.get("originalMatches") or "counterexample" in r:
                raise SystemExit("Sequenced entry must agree on every order")
        else:
            diff = r["counterexample"]
            if diff["args"] != seed or diff["expected"] != 100 or diff["actual"] not in (75, 125):
                raise SystemExit("Missing original execution")
        if mode == "repairability":
            if r["status"] != "impossible" or r.get("inhabited") is not True:
                raise SystemExit("Missing non-vacuous impossibility proof")
            a, b = r["conflict"]
            if a["key"] != b["key"] or a["expected"] == b["expected"]:
                raise SystemExit("Missing conflict")
        elif r["status"] != "minimum_information" or r["bits"] != (0 if fixed else 2):
            raise SystemExit("Unexpected information bound")
        print(r["status"], r["trust"]["replay"])
        for line in r["details"]:
            print(" ", line)
        print(" ", work / mode / "Spec.lean", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Keep bundles in a new directory")
    parser.add_argument("--cli", type=Path, default=DEFAULT)
    args = parser.parse_args()
    cli = args.cli.resolve()
    cxx = shutil.which(os.getenv("CXX", "clang++-22")) or shutil.which("clang++")
    if not cli.is_file() or not cxx:
        raise SystemExit("Build Theseus and select Clang 22 with CXX")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    with tempfile.TemporaryDirectory() as tmp:
        work = (args.out or Path(tmp)).resolve()
        if args.out:
            work.mkdir(parents=True)
        for source in ("blur.cpp", "sequenced.cpp"):
            check(work / Path(source).stem, source, cli, cxx)
        if not args.out:
            print("Temporary proof bundles checked. Pass --out NEW_DIR to retain them.")


if __name__ == "__main__":
    main()
