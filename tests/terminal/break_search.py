"""Prove first-hit searches with break and refute an inverted exit condition."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """int find_key(const int *p, int n, int key) {
    int i = 0;
    while (i < n) {
        if (p[i] == key) break;
        ++i;
    }
    return i;
}

int find_band(const int *p, int n, int key) {
    int i = 0;
    for (; i < n; i++) {
        if (p[i] >= key && p[i] <= 5) { break; }
    }
    return i;
}
"""


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:2500]
        return result

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "search.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    cases = root / "cases.json"
    inputs = [([], 0), ([-2], -2), ([9, 5, -2, -2], -2), ([8, -7, 4, 4], 4),
              ([3, 6], 4), ([6, 7], 6)]
    for fn, clauses, answers in [
        ("find_key", '[["==","key"]]', [0, 0, 2, 2, 2, 0]),
        ("find_band", '[["<=",5],[">=","key"]]', [0, 0, 1, 2, 2, 2]),
    ]:
        rows = [dict(xs=xs, key=key, expected=n) for (xs, key), n in zip(inputs, answers)]
        cases.write_text(json.dumps(rows))
        start = cli("start", "--target", fn, "--function", fn, "--find-where", clauses,
                    "--examples", cases.name, expect="generated")
        assert start["contract"]["name"] == "find-where" and start["contract"]["slots"] == 4
        assert start["contract"]["examples"] == len(inputs)
    cases.unlink()
    cli("check", "--target", "find_band", expect="checked")

    # Omit examples so the universal proof must reject the wrong predicate.
    cli("start", "--target", "wrong", "--function", "find_key", "--find-where",
        '[["!=","key"]]', expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "find_key"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    source.write_text(SOURCE.replace("p[i] == key", "p[i] != key"))
    changed = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert changed["reviewedLock"] == digest != changed["lock"]
    assert changed["search"] == "examples" and changed["origin"]["sample"] == 1
    assert changed["witness"] == dict(xs=[-2], key=-2, expected=0, observed=1)
    assert changed["trust"]["replay"] == "empty-kernel"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
