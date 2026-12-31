"""Check the ordered fallback after a proof attempt leaves a query open."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from boundary_search import SOURCE


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("phases"), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "readings.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    cases = root / "cases.json"
    cases.write_text(json.dumps([dict(xs=[50, 50], key=50, expected=2)]))
    predicate = ["--count-where", '[[">=",42],["<=","key"]]']
    boundaries = cli("spec", *predicate, expect="suggestions")["coverage"]["probed"]
    target = ["--target", "readings"]
    cli("start", *target, "--function", "accepted", *predicate, "--examples", cases.name,
        expect="generated")
    digest = cli("lock", *target, expect="locked")["lock"]
    cases.unlink()

    def check(reasons, *args):
        refuted = reasons[-1] == "candidate"
        data = cli("check-change", *target, "--expect-lock", digest, *args,
                   expect="refuted" if refuted else "inconclusive", code=1 if refuted else 2)
        phases = data["phases"]
        assert data["search"] == "auto" and data["reviewedLock"] == digest
        assert [p["reason"] for p in phases] == reasons
        assert [p["search"] for p in phases] == ["examples", "boundaries", "bounded"][:len(reasons)]
        assert [p["pairs"] for p in phases] == [1, boundaries, 363][:len(reasons)]
        assert data["tested"] == sum(p["tested"] for p in phases)
        assert data["excluded"] == sum(p["excluded"] for p in phases) == 0
        for p in phases:
            assert 1 <= p["tested"] <= p["pairs"]
            if p["reason"] == "no_mismatch":
                assert p["tested"] == p["pairs"]
        if refuted:
            assert data["trust"]["replay"] == "empty-kernel"
            return data["witness"]
        assert data["reason"] == reasons[-1] and "trust" not in data and "witness" not in data

    source.write_text(SOURCE.replace(">= 42", "> 42"))
    witness = check(["no_mismatch", "candidate"])
    assert witness == dict(xs=[42], key=42, expected=1, observed=0)

    source.write_text(SOURCE)
    (root / "broken.lean").write_text("import Spec\ntheorem unfinished : (\n")
    proposal = ["--proof", "broken.lean"]
    check(["fuel_exhausted"], *proposal, "--fuel", "1")
    check(["no_mismatch"] * 3, *proposal)

    # Neither the reviewed pair nor the singleton probes include an empty input.
    source.write_text(SOURCE.replace("return hits;", "if (n == 0) return 1;\n    return hits;"))
    witness = check(["no_mismatch", "no_mismatch", "candidate"], *proposal)
    assert witness == dict(xs=[], key=0, expected=0, observed=1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
