"""Recheck a locked query against new C++ while the author's proof is broken."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    def cli(command, *args, expect, code=0):
        run = subprocess.run([exe, command, "--target", "counts", *args, "--json"],
                             cwd=root, capture_output=True, text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(command, *args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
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
    (root / "cases.json").write_text(json.dumps([dict(xs=[-7, 3, -7], key=-7, expected=2)]))
    generated = cli("start", "--function", "count_equal", "--contract", "count-equal",
                    "--examples", "cases.json", expect="generated")
    reviewed = cli("lock", expect="locked")["lock"]
    folder = root / "verification/counts"
    script = (folder / "Proof.lean").read_bytes()
    assert b"Audit.call0" in script
    (folder / "Proof.lean").write_text("import Spec\ntheorem unfinished : (\n")
    proposal = root / "proposal lean.lean"
    candidate = script.replace(b"cpp_readonly_plan selected", b"-- custom candidate")
    assert candidate != script
    proposal.write_bytes(candidate)
    broken = root / "broken.lean"
    broken.write_text("import Spec\ntheorem proposal : (\n")
    unrelated = root / "unrelated.lean"
    unrelated.write_text("import Spec\ntheorem proposal : True := trivial\n")

    def snapshot():
        files = [root / ".theseus/project.json", proposal, broken, unrelated, *folder.rglob("*")]
        return {p: p.read_bytes() for p in files if p.is_file()}

    before = snapshot()

    def check(status, code, *args, digest=reviewed, destination=None):
        out = root / (destination or status)
        data = cli("check-change", "--expect-lock", digest, "--out", out.name, *args,
                   expect=status, code=code)
        assert snapshot() == before
        if status in ("verified", "refuted"):
            assert data["reviewedLock"] == reviewed != data["lock"]
            assert Path(data["directory"]) == out and data["trust"]["replay"] == "empty-kernel"
            assert data["boundary"]["profile"] == "semantic"
            assert data["boundary"] == data["trust"]["statement"]
            current = sha256((out / "Imported.lean").read_bytes()).hexdigest()
            assert current == data["translation"] == data["trust"]["translation"]
            assert current != generated["translation"]
        else:
            assert not out.exists()
        return data

    source.write_text(original.replace("data[mid] < key", "data[mid] <= key"))
    check("stale", 1, digest="0" * 64)
    check("missing_input", 1, "--proof", "missing.lean")
    cli("counterexample", "--expect-lock", reviewed, "--proof", proposal.name,
        expect="invalid_input", code=1)
    assert snapshot() == before
    verified = check("verified", 0)
    assert verified["proofSource"] == "generated"
    assert "regression_cpp" not in verified
    assert (root / "verified/Spec.lean").read_bytes() == before[folder / "Spec.lean"]
    assert (root / "verified/Proof.lean").read_bytes() == script
    custom = check("verified", 0, "--proof", proposal.name, destination="custom")
    assert custom["proofSource"] == "file"
    assert custom["proofHash"] == sha256(candidate).hexdigest()
    assert (root / "custom/Proof.lean").read_bytes() == candidate
    incomplete = check("inconclusive", 2, "--proof", unrelated.name, "--max-length", "0")
    attempt = incomplete["proofAttempt"]
    assert attempt["phase"] == "audit" and attempt["script"] == unrelated.read_text()
    assert any("App.result" in msg["data"] for msg in attempt["diagnostics"])
    assert incomplete["reason"] == "no_mismatch" and "trust" not in incomplete

    source.write_text(original.replace("data[i] == key", "data[i] != key"))
    undecided = check("inconclusive", 2, "--max-length", "0")
    assert undecided["reason"] == "no_mismatch" and undecided["proofAttempt"]["diagnostics"]
    assert undecided["proofAttempt"]["script"].encode() == script
    assert not ({"lock", "trust", "witness"} & undecided.keys())
    refuted = check("refuted", 1, "--from-examples", "--proof", broken.name)
    assert refuted["proofAttempt"]["script"] == broken.read_text()
    assert refuted["proofAttempt"]["phase"] == "elaboration"
    assert refuted["proofAttempt"]["diagnostics"]
    assert refuted["lock"] != verified["lock"]
    assert refuted["origin"]["xs"] == [-7, 3, -7]
    assert refuted["witness"] == dict(xs=[-7], key=-7, expected=1, observed=0)
    assert "query(xs, 1, -7) == 1" in refuted["regression_cpp"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
