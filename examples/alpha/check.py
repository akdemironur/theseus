"""Check the alpha grouping limit from a clean C++ import and a native oracle."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DEFAULT = HERE.parents[1] / ".lake/build/bin/theseus"


def check(root, cli, cxx):
    def run(*args):
        result = subprocess.run([cli, *args, "--json"], cwd=root, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stderr + result.stdout)
        return json.loads(result.stdout)

    src = root / "over.cpp"
    shutil.copyfile(HERE / src.name, src)
    shutil.copyfile(HERE / "grouping.json", root / "grouping.json")
    entry = dict(directory=str(root), file=str(src), arguments=[cxx, "-std=c++20", "-c", str(src)])
    (root / "compile_commands.json").write_text(json.dumps([entry]))
    subprocess.run([cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
                    src, HERE / "native.cpp", "-o", root / "native"], check=True)
    native = subprocess.check_output([root / "native"], text=True)
    print(native, end="", flush=True)
    run("init")
    run("inspect", "--target", "alpha", "--function", "over(unsigned int, unsigned int)")
    run("generate", "--target", "alpha")
    result = run("grouping", "--target", "alpha", "--request", "grouping.json", "--out", "answer")
    if (result["status"] != "grouping_limit" or result["lastPossible"] != 26
            or result["firstImpossible"] != 27 or result["trust"]["replay"] != "empty-kernel"
            or result["boundary"]["profile"] != "semantic"):
        raise SystemExit("Missing sharp certificate")
    spec = (root / "answer/Spec.lean").read_text()
    if "¬ HasAssociative p symbol 255" not in spec:
        raise SystemExit("Missing the full-domain statement")
    counts = " ".join(map(str, result["widths"]))
    witness = " ".join(map(str, result["witness"]))
    if ("Distinct histories, lengths 1 through 27: " + counts + "\n" not in native
            or "Through 26 layers " + witness + "\n" not in native):
        raise SystemExit("The two searches disagree")
    print(result["message"])
    print("Replay", result["trust"]["replay"], "·", result["theorem"])
    print("Lock", result["lock"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=DEFAULT)
    parser.add_argument("--out", type=Path, help="Keep the proof bundle in a new directory")
    args = parser.parse_args()
    cli = args.cli.resolve()
    cxx = shutil.which(os.environ.get("CXX", "clang++-22")) or shutil.which("clang++")
    if not cli.is_file() or not cxx:
        raise SystemExit("Build Theseus and select Clang 22 with CXX")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    with TemporaryDirectory() as tmp:
        work = (args.out or Path(tmp)).resolve()
        if args.out:
            work.mkdir(parents=True)
        check(work, cli, cxx)
        if args.out:
            print("Review", work / "answer/Spec.lean")


if __name__ == "__main__":
    main()
