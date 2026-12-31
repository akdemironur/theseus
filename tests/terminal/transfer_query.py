"""Transfer a reviewed query to a renamed function after the original project moves."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"

    def project(folder, text):
        folder.mkdir()
        source = folder / "search.cpp"
        source.write_text(text)
        (folder / "compile_commands.json").write_text(json.dumps([{
            "directory": str(folder), "file": str(source),
            "arguments": [compiler, "-std=c++20", "-c", str(source)]
        }]))

    def cli(cwd, *args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=cwd, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    old, new, bundle = root / "A", root / "B", root / "reviewed query"
    source = (Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp").read_text()
    project(old, source)
    (old / "cases.json").write_text(json.dumps([dict(xs=[2, -1, 2], key=2, expected=2)]))
    original = cli(old, "start", "--target", "counts", "--function", "count_equal",
                   "--contract", "count-equal", "--examples", "cases.json", expect="generated")
    digest = cli(old, "lock", "--target", "counts", expect="locked")["lock"]
    target = old / "verification/counts"
    script = (target / "Proof.lean").read_bytes()
    assert b"Audit.call0" in script
    bundle.mkdir()
    for name in ["Spec.lean", "Imported.lean", "source.json", "contract.lock.json"]:
        shutil.copyfile(target / name, bundle / name)
    (bundle / "Proof.lean").write_text("import Spec\ntheorem unfinished : (\n")
    archived = {p.name: p.read_bytes() for p in bundle.iterdir()}
    old.rename(root / "moved")

    # Same signature, but a swap of the two integer roles. The existing
    # lower_bound in search.cpp has matching roles and one additional slot.
    count = source[source.index("int count_equal("):]
    swapped = count.replace("count_equal", "swapped").replace("int size, int key", "int key, int size")
    project(new, source.replace("count_equal", "hits") + "\n" + swapped)
    start = ["start", "--from-query", bundle, "--target", "fresh", "--function"]
    approved = ["--expect-lock", digest]

    def trial(function, *args, expect="invalid_input"):
        result = cli(new, *start, function, *args, expect=expect, code=0 if expect == "preview" else 1)
        assert not (new / ".theseus").exists() and not (new / "verification").exists()
        return result

    trial("hits")
    trial("hits", *approved, "--examples", root / "moved/cases.json")
    trial("hits", *approved, "--contract", "count-equal")
    trial("hits", "--expect-lock", "0" * 64, expect="stale")
    (bundle / "Spec.lean").write_bytes(archived["Spec.lean"] + b"-- edited\n")
    trial("hits", *approved, expect="stale")
    (bundle / "Spec.lean").write_bytes(archived["Spec.lean"])
    for incompatible in ["swapped", "lower_bound"]:
        trial(incompatible, *approved, expect="unsupported")

    preview = trial("hits", *approved, "--preview", expect="preview")
    assert preview["spec"].encode() == archived["Spec.lean"] and preview["proof"].encode() == script
    generated = cli(new, *start, "hits", *approved, expect="generated")
    for report in [preview, generated]:
        assert report["reviewedLock"] == digest
        assert report["originalTranslation"] == original["translation"] != report["translation"]
    fresh = new / "verification/fresh"
    assert (fresh / "Spec.lean").read_bytes() == archived["Spec.lean"]
    assert (fresh / "Proof.lean").read_bytes() == script
    assert not (fresh / "contract.lock.json").exists()
    local = cli(new, "lock", "--target", "fresh", expect="locked")["lock"]
    assert local != digest
    checked = cli(new, "trust", "--target", "fresh", "--expect-lock", local, expect="verified")
    assert checked["lock"] == local and checked["trust"]["replay"] == "empty-kernel"
    assert checked["trust"]["translation"] == generated["translation"]
    assert {p.name: p.read_bytes() for p in bundle.iterdir()} == archived


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
