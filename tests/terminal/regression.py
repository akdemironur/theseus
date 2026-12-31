"""Prove a duplicate-key regression, then replay the restored search under its original lock."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
SEARCH = HERE.parents[1] / "examples/terminal/search/search.cpp"


def exercise(root, exe):
    def cli(*args, expect, code=0):
        proc = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                              text=True, timeout=420)
        assert proc.stdout, proc.stderr
        result = json.loads(proc.stdout)
        print(*args, result["status"], flush=True)
        assert (proc.returncode, result["status"]) == (code, expect), str(result)[:3000]
        return result

    def lock(target):
        data = cli("lock", "--target", target, expect="locked")
        assert data["boundary"]["profile"] == "semantic"
        return data["lock"]

    def replay(target, digest):
        data = cli("trust", "--target", target, "--expect-lock", digest, expect="verified")
        assert data["trust"]["replay"] == "empty-kernel" and data["lock"] == digest

    def operators(target):
        points = json.loads((target / "source.json").read_text())["occurrences"]
        return {p["path"]: p for p in points if p["kind"] == "BinaryOperator"}

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    path = root / "search.cpp"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(path),
        "arguments": [compiler, "-std=c++20", "-c", str(path)]
    }]))
    original = SEARCH.read_text()
    assert original.count("data[mid] < key") == 1
    path.write_text(original)
    query = ["--function", "lower_bound", "--contract", "lower-bound"]
    cli("start", "--target", "original", *query, expect="generated")
    base = root / "verification/original"
    spec = (base / "Spec.lean").read_text()
    approved = lock("original")
    old = (base / "contract.lock.json").read_bytes()

    path.write_text(original.replace("data[mid] < key", "data[mid] <= key"))
    cli("check", "--target", "original", expect="stale", code=1)
    cli("start", "--target", "regression", *query, expect="generated")
    test = root / "verification/regression"
    assert (test / "Spec.lean").read_text() == spec
    before, after = operators(base), operators(test)
    assert before.keys() == after.keys()
    change, = [k for k in before if before[k]["opcode"] != after[k]["opcode"]]
    old_op, new_op = before[change], after[change]
    assert (old_op["opcode"], new_op["opcode"]) == ("<", "<=")
    print(f"search.cpp:{new_op['line']}  {old_op['expression']} → {new_op['expression']}", flush=True)
    # Give the original proposition a name and check its negation separately.
    # Never use a failure of proof search as evidence of an incorrect program.
    assert spec.count("def Claim (") == 1
    (test / "Spec.lean").write_text(spec.replace("def Claim (", "def Expected (") +
        "\ndef App.Claim (p : Theseus.Program) := ¬ App.Expected p\n")
    shutil.copyfile(HERE / "Regression.lean.in", test / "Proof.lean")
    cli("check", "--target", "regression", expect="checked")
    replay("regression", lock("regression"))
    print("Proved the changed method returns 2 on [2, 2] at key 2. Required index 0.", flush=True)

    path.write_text(original)
    assert (base / "contract.lock.json").read_bytes() == old
    replay("original", approved)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
