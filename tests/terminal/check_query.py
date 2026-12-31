"""Check two versions of a new codebase using only a packed query and its digest."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    def cli(cwd, *args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=cwd, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    old, new, archive = root / "A", root / "B", root / "reviewed query.json"
    for folder in [old, new]:
        folder.mkdir()
        path = folder / "search.cpp"
        (folder / "compile_commands.json").write_text(json.dumps([{
            "directory": str(folder), "file": str(path),
            "arguments": [compiler, "-std=c++20", "-c", str(path)]
        }]))
    source = (Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp").read_text()
    (old / "search.cpp").write_text(source)
    row = dict(xs=[-7, 3, -7], key=-7, expected=2)
    (old / "cases.json").write_text(json.dumps([row]))
    target = ["--target", "counts"]
    original = cli(old, "start", *target, "--function", "count_equal", "--contract", "count-equal",
                   "--examples", "cases.json", expect="generated")
    digest = cli(old, "lock", *target, expect="locked")["lock"]
    spec = (old / "verification/counts/Spec.lean").read_bytes()
    cli(old, "pack-query", *target, "--expect-lock", digest, "--out", archive, expect="packed")
    packed = archive.read_bytes()
    old.rename(root / "moved")

    count = source[source.index("int count_equal("):]
    hits = count.replace("count_equal", "hits")
    swapped = count.replace("count_equal", "swapped").replace("int size, int key", "int key, int size")
    current = new / "search.cpp"
    current.write_text(hits + "\n" + swapped)
    flags = ["--function", "hits", "--from-query", archive, "--expect-lock", digest]
    for request in [flags[2:], flags[:2] + flags[4:], flags[:4], [*flags, "--target", "old"],
                    [*flags, "--preview"], [*flags, "--contract", "count-equal"]]:
        cli(new, "check-query", *request, expect="invalid_input", code=1)
    assert not (new / ".theseus").exists() and not (new / "verification").exists()

    def check(status, function="hits", lock=digest):
        out = new / status
        result = cli(new, "check-query", "--function", function, "--from-query", archive,
                     "--tu", current.name, "--compile-commands", "compile_commands.json",
                     "--expect-lock", lock, "--out", out.name, expect=status,
                     code=0 if status == "verified" else 1)
        assert not (new / ".theseus").exists() and not (new / "verification").exists()
        assert archive.read_bytes() == packed
        if status in ("verified", "refuted"):
            assert Path(result["directory"]) == out
            assert result["selectionMode"] == "local" and result["signature"].startswith("hits(")
            assert result["originalSelection"]["signature"].startswith("count_equal(")
            assert result["reviewedLock"] == digest != result["lock"] and len(result["lock"]) == 64
            assert result["originalTranslation"] == original["translation"] != result["translation"]
            assert result["trust"]["replay"] == "empty-kernel"
            assert result["trust"]["translation"] == result["translation"]
            assert sha256((out / "Imported.lean").read_bytes()).hexdigest() == result["translation"]
            derived = json.loads((out / "contract.lock.json").read_text())
            assert derived["translation"] == result["translation"]
            assert derived["boundary"] == result["trust"]["statement"]
        else:
            assert not out.exists()
        return result

    check("stale", lock="0" * 64)
    check("unsupported", function="swapped")
    verified = check("verified")
    assert (new / "verified/Spec.lean").read_bytes() == spec
    current.write_text(hits.replace("data[i] == key", "data[i] != key") + "\n" + swapped)
    refuted = check("refuted")
    assert refuted["lock"] != verified["lock"] and refuted["translation"] != verified["translation"]
    assert refuted["origin"]["xs"] == row["xs"] and refuted["origin"]["attempts"] > 0
    assert refuted["witness"] == dict(xs=[-7], key=-7, expected=1, observed=0)
    assert "query(xs, 1, -7) == 1" in refuted["regression_cpp"]

    # A portable check may run next to an unrelated, even broken, project.
    # Use the directory form and an unrelated proposal on an inconclusive search.
    state = new / ".theseus/project.json"
    state.parent.mkdir()
    state.write_text("unrelated local configuration")
    (new / "draft.lean").write_text("import Spec\nexample : True := trivial\n")
    pending = cli(new, "check-query", "--function", "hits", "--expect-lock", digest,
                  "--from-query", root / "moved/verification/counts", "--proof", "draft.lean",
                  "--max-length", "0", "--out", "absent", expect="inconclusive", code=2)
    assert pending["proofAttempt"]["phase"] == "audit"
    assert pending["reason"] == "no_mismatch" and pending["tested"] == 3
    assert state.read_text() == "unrelated local configuration"
    assert not (new / "absent").exists() and not (new / "verification").exists()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
