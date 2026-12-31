"""Export only the reviewed query and preview it after the source tree moves."""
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
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2000]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    old, new = root / "old", root / "new"
    for folder in [old, new]:
        folder.mkdir()
        source = folder / "search.cpp"
        shutil.copyfile(Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp", source)
        (folder / "compile_commands.json").write_text(json.dumps([{
            "directory": str(folder), "file": str(source),
            "arguments": [compiler, "-std=c++20", "-c", str(source)]
        }]))

    target = ["--target", "counts"]
    cli(old, "start", *target, "--function", "count_equal", "--contract", "count-equal",
        expect="generated")
    digest = cli(old, "lock", *target, expect="locked")["lock"]
    folder = old / "verification/counts"
    spec = (folder / "Spec.lean").read_text()
    marker = "AUTHOR_UNFINISHED_PROOF_2917"
    (folder / "Proof.lean").write_text(marker)
    path = root / "reviewed query.json"
    pack, approved, out = ["pack-query", *target], ["--expect-lock", digest], ["--out", path]
    cli(old, *pack, *approved, expect="invalid_input", code=1)
    cli(old, *pack, *out, expect="invalid_input", code=1)
    cli(old, *pack, "--expect-lock", "0" * 64, *out, expect="stale", code=1)
    assert not path.exists()
    result = cli(old, *pack, *approved, *out, expect="packed")
    assert result["reviewedLock"] == digest and result["review"] == "statement-only"
    raw = path.read_text()
    assert marker not in raw
    assert json.loads(raw) == dict(
        format="theseus.query/v1", lock=json.loads((folder / "contract.lock.json").read_text()),
        source=json.loads((folder / "source.json").read_text()), imported=(folder / "Imported.lean").read_text())
    path.write_bytes(b"preserve existing file")
    cli(old, *pack, *approved, *out, expect="conflict", code=1)
    assert path.read_bytes() == b"preserve existing file"
    path.write_text(raw)

    old.rename(root / "moved")
    preview = ["start", "--target", "fresh", "--from-query", path, *approved,
               "--function", "count_equal", "--preview"]
    assert cli(new, *preview, expect="preview")["spec"] == spec
    for field in ["imported", "source", "lock"]:
        edited = json.loads(raw)
        if field == "imported":
            edited[field] += "-- changed\n"
        elif field == "source":
            edited[field]["signature"] = "other(int)"
        else:
            edited[field]["translation"] = "0" * 64
        path.write_text(json.dumps(edited))
        cli(new, *preview, expect="stale", code=1)
    assert not (new / ".theseus").exists() and not (new / "verification").exists()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
