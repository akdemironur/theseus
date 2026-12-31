"""Generate and verify in-place array contracts, then change only the C++ body."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        actual = (run.returncode, data["status"])
        if expect == "failed_proof":
            assert actual in [(1, "lean_error"), (2, "open")], str(data)[:2500]
            assert data["module"] == "Proof" and data["diagnostics"]
        else:
            assert actual == (code, expect), str(data)[:2500]
        return data

    start = ["start", "--target", "mirror", "--function", "mirror_samples",
             "--transform", "reverse"]
    for extra in [["--transform", "reverse"], ["--contract", "count-equal"],
                  ["--infer-slice"], ["--infer-transform"],
                  ["--from-query", "missing", "--expect-lock", "0" * 64]]:
        cli(*start, *extra, expect="invalid_input", code=1)
    cli(*start, "--examples", "missing.json", expect="missing_input", code=1)
    cli("generate", "--transform", "reverse", "--apply", expect="invalid_input", code=1)
    cli("start", "--target", "unknown", "--function", "f", "--transform", "partial-sort",
        expect="invalid_input", code=1)
    assert not list(root.iterdir())

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    source = root / "transform.cpp"
    shutil.copyfile(base / "examples/terminal/transform" / source.name, source)
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    cli("start", "--target", "wrong", "--function", "drop_code",
        "--transform", "reverse", expect="unsupported", code=1)
    preview = cli(*start, "--preview", expect="preview")
    verification = root / "verification"
    assert not verification.exists() and not (root / ".theseus/project.json").exists()

    for target, function, operation, roles, slots in [
            ("mirror", "mirror_samples", "reverse", ["data", "length"], 5),
            ("compact", "drop_code", "remove-key", ["data", "length", "key"], 5),
            ("partition", "split_below", "partition-lt", ["key", "data", "length"], 6)]:
        select = ["--target", target]
        transform = ["--transform", operation]
        request = ["start", *select, "--function", function, *transform]
        generated = cli(*request, expect="generated")
        contract = generated["contract"]
        assert (contract["name"], contract["roles"], contract["slots"]) == (operation, roles, slots)
        assert (contract["family"], contract["profile"]) == ("transform", "library")
        assert set(generated["created"]) == {"Spec.lean", "Proof.lean"}
        folder = verification / target
        spec, proof = (folder / "Spec.lean").read_text(), (folder / "Proof.lean").read_text()
        assert "THESEUS_DRAFT" not in spec
        if target == "mirror":
            assert (spec, proof) == (preview["spec"], preview["proof"])
            cli(*request, expect="conflict", code=1)
        assert cli("generate", *select, *transform, expect="generated")["created"] == []
        locked = cli("lock", *select, expect="locked")
        assert locked["boundary"]["profile"] == "library"
        result = cli("verify", *select, "--expect-lock", locked["lock"], expect="verified")
        assert result["lock"] == locked["lock"] and "trust" not in result
        assert "Proof" in result["replayed"]

    # Both keyed transforms have the same signature. A new selector must
    # not silently replace the reviewed predicate or its proof.
    compact = ["--target", "compact"]
    folder = verification / "compact"
    files = [folder / name for name in ("Spec.lean", "Proof.lean", "contract.lock.json")]
    original = [file.read_bytes() for file in files]
    cli("generate", *compact, "--transform", "partition-lt", expect="conflict", code=1)

    # Keeping only matches reverses the meaning of the existing contract.
    text = source.read_text()
    assert text.count("values[read] != code") == 1
    source.write_text(text.replace("values[read] != code", "values[read] == code"))
    cli("check", *compact, expect="stale", code=1)
    assert cli("generate", *compact, "--apply", expect="generated")["created"] == []
    assert [file.read_bytes() for file in files] == original
    cli("check", *compact, "--fresh", expect="failed_proof")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
