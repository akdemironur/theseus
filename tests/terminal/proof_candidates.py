"""Compare proof proposals under one lock, then refute a change if they all fail."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


def exercise(root, exe):
    def cli(command, *args, expect, code=0):
        run = subprocess.run([exe, command, "--target", "counts", *args, "--json"],
                             cwd=root, capture_output=True, text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(command, *args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "search.cpp"
    original = (Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp").read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    (root / "cases.json").write_text(json.dumps([dict(xs=[7, 7], key=7, expected=2)]))
    cli("start", "--function", "count_equal", "--contract", "count-equal",
        "--examples", "cases.json", expect="generated")
    digest = cli("lock", expect="locked")["lock"]
    folder = root / "verification/counts"
    generated = (folder / "Proof.lean").read_text()
    scripts = {
        "bad.lean": "import Spec\ntheorem unrelated : True := trivial\n",
        "good proof.lean": generated.replace("cpp_readonly_plan selected", "-- first solution"),
        "another.lean": generated + "\n-- second solution\n",
        "broken.lean": "import Spec\ntheorem unfinished : (\n",
    }
    for name, text in scripts.items():
        (root / name).write_text(text)

    def snapshot():
        paths = [root / ".theseus/project.json", *root.glob("*.lean"), *folder.rglob("*")]
        return {p: p.read_bytes() for p in paths if p.is_file()}

    before = snapshot()
    check = ["check-change", "--expect-lock", digest, "--proofs"]
    for invalid in ["[", "[]", "[1]", '["bad.lean","bad.lean"]',
                    json.dumps([f"{i}.lean" for i in range(9)])]:
        cli(*check, invalid, expect="invalid_input", code=1)
    cli(*check, '["bad.lean"]', "--proof", "another.lean", expect="invalid_input", code=1)
    cli(*check, '["bad.lean","missing.lean"]', expect="missing_input", code=1)
    assert snapshot() == before

    def trial(names, status, code):
        start = time.monotonic()
        data = cli(*check, json.dumps(names), "--out", status, expect=status, code=code)
        assert snapshot() == before
        assert data["reviewedLock"] == digest and data["trust"]["replay"] == "empty-kernel"
        attempts = data["proofAttempts"]
        print(status, "elapsed seconds", round(time.monotonic() - start, 2),
              "candidate ms", [a["elapsedMs"] for a in attempts], flush=True)
        assert len(attempts) == len(names)
        for i, (name, attempt) in enumerate(zip(names, attempts)):
            assert attempt["index"] == i and root / attempt["file"] == root / name
            assert attempt["script"] == scripts[name] and attempt["elapsedMs"] >= 0
            assert attempt["proofHash"] == sha256(scripts[name].encode()).hexdigest()
            assert attempt["phase"] == ("elaboration" if name == "broken.lean" else "audit")
            failed = name in ("bad.lean", "broken.lean")
            assert attempt["status"] == ("lean_error" if failed else "checked")
            assert bool(attempt["diagnostics"]) == failed
        return data

    source.write_text(original.replace("data[mid] < key", "data[mid] <= key"))
    passed = trial(["bad.lean", "good proof.lean", "another.lean"], "verified", 0)
    assert passed["selectedProof"] == 1 and passed["proofHash"] == passed["proofAttempts"][1]["proofHash"]
    assert (root / "verified/Proof.lean").read_bytes() == scripts["good proof.lean"].encode()

    source.write_text(original.replace("data[i] == key", "data[i] != key"))
    refuted = trial(["bad.lean", "broken.lean"], "refuted", 1)
    assert "selectedProof" not in refuted and refuted["tested"] == 1
    assert [p["search"] for p in refuted["phases"]] == ["examples"]
    assert refuted["witness"] == dict(xs=[7], key=7, expected=1, observed=0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
