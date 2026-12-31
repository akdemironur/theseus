"""Review a custom locked statement without loading the proof or trusting old objects."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(exe, app):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=app, check=False,
                             text=True, capture_output=True, timeout=360)
        result = json.loads(run.stdout)
        assert (result["status"], run.returncode) == (expect, code), (args, run.stdout[:800])
        return result

    source = app / "search.cpp"
    shutil.copy(exe.parents[1] / "examples/terminal/search/search.cpp", source)
    compiler = shutil.which(os.getenv("CLANGXX", "clang++-22")) or shutil.which("clang++")
    (app / "compile_commands.json").write_text(json.dumps([{
        "directory": str(app), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]}]))

    target = ["--target", "count"]
    start = ["start", *target, "--function", "count_equal", "--contract", "count-equal"]
    cli(*start, "--check", expect="invalid_input", code=1)
    preview = cli(*start, "--preview", expect="preview")
    cli(*start, "--expect-build", "0" * 64, expect="stale", code=1)
    cli(*start, "--expect-build", preview["build"], expect="generated")
    folder = app / "verification/count"
    spec, lock = folder / "Spec.lean", folder / "contract.lock.json"
    custom = preview["spec"].replace("def objective", "def occurrences")
    custom = custom.replace("theorem nonempty",
                            "def objective := occurrences\n\ntheorem nonempty")
    spec.write_text(custom)
    (folder / "Proof.lean").write_text("This proof is not Lean.\n")
    (folder / "Spec.olean").write_text("Never load this object.")
    digest = cli("lock", *target, expect="locked")["lock"]
    pinned = lock.read_bytes()
    flags = ["--expect-lock", digest]
    cli("review", *target, expect="invalid_input", code=1)
    cli("review", *target, "--expect-lock", "0" * 64, expect="stale", code=1)
    checked = cli("review", *target, *flags, expect="reviewed")
    assert checked["spec"] == custom and checked["lock"] == digest
    assert checked["boundary"]["profile"] == "semantic"
    assert checked["review"] == "statement-only" and "proof" not in checked
    cli("trust", *target, *flags, expect="lean_error", code=1)
    spec.write_text(custom.replace("xs.count key", "0"))
    cli("review", *target, *flags, expect="stale", code=1)
    spec.write_text(custom)
    source.write_text(source.read_text().replace("== key", "!= key"))
    cli("review", *target, *flags, expect="stale", code=1)
    archive = cli("review", "--bundle", folder, *flags, expect="reviewed")
    assert archive["spec"] == custom and archive["translation"] == checked["translation"]
    (folder / "tasks.json").write_text("{}")
    cli("review", "--bundle", folder, *flags, expect="stale", code=1)
    assert pinned == lock.read_bytes()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        exercise(Path(sys.argv[1]).resolve(strict=True), Path(root).resolve())
