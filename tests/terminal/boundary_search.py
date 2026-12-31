"""Find an edited literal boundary outside the default values, without examples."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """int accepted(const int *p, int n, int limit) {
    int i = 0;
    int hits = 0;
    while (i < n) {
        if (p[i] >= 42)
            if (p[i] <= limit)
                ++hits;
        ++i;
    }
    return hits;
}
"""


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
    source = root / "readings.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    predicate = ["--count-where", '[[">=",42],["<=","key"]]']
    pairs = cli("spec", *predicate, expect="suggestions")["coverage"]["probed"]
    target = ["--target", "readings"]
    cli("start", *target, "--function", "accepted", *predicate, expect="generated")
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    source.write_text(SOURCE.replace(">= 42", "> 42"))
    search = ["counterexample", *approved]
    default = cli(*search, expect="inconclusive", code=2)
    assert default["reason"] == "no_mismatch" and default["tested"] == 363

    search.append("--from-boundaries")
    for flags in [("--from-examples",), ("--max-length", "1"), ("--values", "[42]"),
                  ("--from-boundaries",)]:
        cli(*search, *flags, expect="invalid_input", code=1)
    found = cli(*search, expect="counterexample")
    assert found["search"] == "boundaries" and 1 <= found["tested"] <= found["pairs"] == pairs <= 68
    assert found["witness"] == dict(xs=[42], key=42, expected=1, observed=0)
    assert found["lock"] == digest and found["trust"]["replay"] == "empty-kernel"

    # A bad proof for the restored function must not produce a counterexample.
    source.write_text(SOURCE)
    (root / "broken.lean").write_text("import Spec\ntheorem unfinished : (\n")
    result = cli("check-change", *approved, "--from-boundaries", "--proof", "broken.lean",
                 expect="inconclusive", code=2)
    assert result["search"] == "boundaries" and result["reason"] == "no_mismatch"
    assert result["tested"] == result["pairs"] == pairs and result["proofAttempt"]["diagnostics"]
    assert not ({"witness", "trust", "regression_cpp"} & result.keys())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
