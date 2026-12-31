"""Specify an inclusive range before import, then refute a changed endpoint."""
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
        if (p[i] >= 0)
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

    xs = [-1, 0, 5, 5, 6]
    rows = [dict(xs=xs, key=5, expected=3), dict(xs=xs, key=-1, expected=0),
            dict(xs=[], key=5, expected=0)]
    cases = root / "cases.json"
    cases.write_text(json.dumps(rows))
    predicate = ["--count-where", '[[">=",0],["<=","key"]]']
    intent = [*predicate, "--examples", cases.name]
    choice = cli("spec", *intent, expect="suggestions")
    assert choice["decision"] == "explicit" and choice["objective"]
    for malformed in ["[", "[]", '[["<"]]', '[["<",1,2]]', '[["?",0]]', '[["<",true]]',
                      '[["<",2147483648]]', '[["==","key) --"]]', '[["<; exact True",0]]']:
        cli("spec", "--count-where", malformed, expect="invalid_input", code=1)
    cli("spec", *predicate, *predicate, expect="invalid_input", code=1)
    target = ["--target", "readings"]
    start = ["start", *target, "--function", "accepted", *intent]
    cli(*start, "--contract", "count-le", expect="invalid_input", code=1)
    cases.write_text(json.dumps([{**rows[0], "expected": 2}]))
    cli("spec", *intent, expect="inconsistent", code=1)
    cases.write_text(json.dumps(rows))
    assert not (root / ".theseus").exists() and not (root / "verification").exists()

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "readings.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    preview = cli(*start, "--preview", expect="preview")
    folder = root / "verification/readings"
    assert not folder.exists()
    generated = cli(*start, expect="generated")
    assert generated["contract"]["objective"] == choice["objective"]
    assert choice["objective"] in preview["spec"]
    assert (folder / "Spec.lean").read_text() == preview["spec"]
    assert (folder / "Proof.lean").read_text() == preview["proof"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    verified = cli("trust", *approved, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"

    cases.unlink()
    source.write_text(SOURCE.replace("<= limit", "< limit"))
    result = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert result["reviewedLock"] == digest and result["trust"]["replay"] == "empty-kernel"
    assert result["origin"]["xs"] == xs
    assert result["witness"] == dict(xs=[5], key=5, expected=1, observed=0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
