"""Archive a negative return witness and replay it after restoring the C++."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


REPO = Path(__file__).resolve().parents[2]


def standalone(exe, bundle, digest, *, failure=None):
    sdk = exe.parent.parent
    env = os.environ.copy()
    if (sdk / "scripts/Trust.lean").is_file():
        cwd = sdk
        env["LEAN_PATH"] = str(sdk / "lib/lean")
        cmd = ["lean"]
    else:
        cwd = REPO
        cmd = ["lake", "env", "lean"]
    run = subprocess.run([*cmd, "--run", "scripts/Trust.lean", bundle, digest],
                         cwd=cwd, env=env, capture_output=True, text=True, timeout=420)
    if failure:
        assert run.returncode != 0 and failure in run.stderr, run.stderr
        return
    assert run.returncode == 0, run.stderr
    report = json.loads(run.stdout)
    assert report["replay"] == "empty-kernel" and report["lock"] == digest
    return report["translation"]


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "search.cpp"
    baseline = (REPO / "examples/terminal/search/search.cpp").read_text()
    assert baseline.count("++count;") == 1
    source.write_text(baseline)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    target = ["--target", "counts"]
    cli("start", *target, "--function", "count_equal", "--contract", "count-equal",
        expect="generated")
    original = cli("lock", *target, expect="locked")["lock"]
    source.write_text(baseline.replace("++count;", "--count;"))
    empty = cli("counterexample", *target, "--expect-lock", original, "--from-examples",
                expect="invalid_input", code=1)
    assert "no examples" in empty["message"]
    bundle = root / "saved refutation"
    search = ["counterexample", *target, "--expect-lock", original,
              "--values", "[-7,2]", "--out", bundle.name]
    exhausted = cli(*search, "--fuel", "1", expect="inconclusive", code=2)
    assert exhausted["reason"] == "fuel_exhausted" and not bundle.exists()

    found = cli(*search, expect="counterexample")
    assert found["witness"] == dict(xs=[-7], key=-7, expected=1, observed=-1)
    assert found["lock"] == original and found["trust"]["replay"] == "empty-kernel"
    digest = found["refutationLock"]
    assert digest != original and Path(found["directory"]) == bundle
    assert {p.name for p in bundle.iterdir()} == {
        "Imported.lean", "Proof.lean", "Spec.lean", "source.json", "contract.lock.json"}
    proof = bundle / "Proof.lean"
    assert proof.read_text() == found["proof"]
    spec = bundle / "Spec.lean"
    statement = spec.read_text()
    assert json.loads((bundle / "contract.lock.json").read_text())["spec"] == statement
    for part in [original, "def input : List Int := [-7]", "def queryKey : Int := -7",
                 "def expectedValue : Nat := 1", "def observedValue : Int := -1",
                 "(¬ Expected p)", "Reaches p .all"]:
        assert part in statement, part
    replay = ["trust", *target, "--bundle", bundle.name, "--expect-lock"]
    verified = cli(*replay, digest, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"
    cli(*replay, original, expect="stale", code=1)

    # Change one file to distinguish refusal from overwriting with identical bytes.
    archive = proof.read_bytes()
    proof.write_bytes(archive + b"\n-- Preserve my annotation.\n")
    before = {p.name: p.read_bytes() for p in bundle.iterdir()}
    cli(*search, expect="invalid_input", code=1)
    assert {p.name: p.read_bytes() for p in bundle.iterdir()} == before
    proof.write_bytes(archive)

    source.write_text(baseline)
    cli(*replay, digest, expect="stale", code=1)
    assert standalone(exe, bundle, digest) == found["translation"]
    # Both the statement's selected witness and the execution proof matter.
    spec.write_text(statement.replace("def observedValue : Int := -1", "def observedValue : Int := -2"))
    standalone(exe, bundle, digest, failure="Spec.lean differs from approved lock")
    spec.write_text(statement)
    assert archive.count(b".normal observedValue") == 1
    proof.write_bytes(archive.replace(b".normal observedValue", b".normal (-2)"))
    standalone(exe, bundle, digest, failure="Proof.lean failed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
