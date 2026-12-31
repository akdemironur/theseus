"""Prove equivalent short-circuit guards and refute a changed upper endpoint."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """int first_while(const int *p, int n, int key) {
    int i = 0;
    while (i < n && (p[i] < key || p[i] > 5)) ++i;
    return i;
}

int first_for(const int *p, int n, int key) {
    int i = 0;
    for (; i < n && !(p[i] >= key && p[i] <= 5); i++) {}
    return i;
}

int count_band(const int *p, int n, int key) {
    int hits = 0;
    for (int i = 0; i < n; ++i) {
        if (!(p[i] < key || p[i] > 5)) ++hits;
    }
    return hits;
}
"""


COLD = """int cold(const int *p, int n, int key) {
    int i = 0;
    while (i < n && (p[i] < -5 || p[i] > key)) ++i;
    return i;
}
int cold_count(const int *p, int n, int key) {
    int hits = 0;
    for (int i=0; i<n; ++i) if (-5 <= p[i] && p[i] <= key) ++hits;
    return hits;
}
int cold_min(const int *p, int n, int key) {
    int i = 0;
    for (; i < n; ++i) {
        if (p[i] == (-2147483647 - 1)) break;
    }
    return i;
}
"""


def signed_thresholds(cli, source, cases):
    # Infer both the operation and the signed band without looking at the source.
    calls = [([-6, -5], -4, 1), ([-4, -6], -4, 0), ([-4, -6], -5, 2), ([-4, -6, -4], -4, 0)]
    cases.write_text(json.dumps([dict(xs=xs, key=k, expected=y) for xs, k, y in calls]))
    answer = cli("spec", "--infer-scan", "[-5]", "--examples", cases.name, expect="suggestions")
    band = '[[">=",-5],["<=","key"]]'
    assert answer["decision"] == "unique"
    assert answer["arguments"] == ["--find-where", band, "--examples", cases.name]
    source.write_text(COLD)
    end = '[["==",-2147483648]]'
    for fn, args in [("cold", answer["arguments"]), ("cold_count", ["--count-where", band]),
                     ("cold_min", ["--find-where", end])]:
        cli("start", "--target", fn, "--function", fn, *args, expect="generated")
        cli("check", "--target", fn, expect="checked")
    cases.unlink()

    # The constant has the same mathematical value but overflows before cancellation.
    source.write_text(COLD.replace("(-2147483647 - 1)", "((-2147483647 - 1) - 1 + 1)"))
    bad = cli("start", "--target", "overflow", "--function", "cold_min", "--find-where", end,
              expect="unsupported", code=1)
    assert "comparison constant overflows signed int" in bad["message"]
    assert not (source.parent / "verification" / "overflow").exists()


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
    source = root / "range.cpp"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    signed_thresholds(cli, source, root / "negative.json")
    source.write_text(SOURCE)
    # Put the upper bound first in the requirement, opposite to the C++ guards.
    clauses = '[["<=",5],[">=","key"]]'
    inputs = [([], -7), ([5], 4), ([3, 8, 1], 4), ([9, -7, -2], -2),
              ([-3, 5, -4, 0, 6], -3), ([5, 6, 7], 6)]
    cases = root / "cases.json"
    for fn, kind, slots in [("first_while", "find-where", 4), ("first_for", "find-where", 4),
                            ("count_band", "count-where", 5)]:
        rows = []
        for xs, key in inputs:
            hits = [i for i, x in enumerate(xs) if key <= x <= 5]
            first = hits[0] if hits else len(xs)
            rows.append(dict(xs=xs, key=key, expected=first if kind == "find-where" else len(hits)))
        cases.write_text(json.dumps(rows))
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, "--" + kind, clauses,
                    "--examples", cases.name, expect="generated")
        contract = start["contract"]
        assert contract["name"] == kind and contract["slots"] == slots
        assert contract["roles"] == ["data", "length", "key"] and contract["examples"] == len(rows)
        if fn != "first_while":
            cli("check", *target, expect="checked")
    cases.unlink()

    # Omit examples so the wrong endpoint reaches the universal proof check.
    cli("start", "--target", "wrong", "--function", "first_while", "--find-where",
        '[["<",5],[">=","key"]]', expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "first_while"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    source.write_text(SOURCE.replace("p[i] > 5", "p[i] >= 5", 1))
    changed = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert changed["reviewedLock"] == digest != changed["lock"]
    assert changed["search"] == "examples" and changed["origin"]["sample"] == 1
    assert changed["witness"] == dict(xs=[5], key=4, expected=0, observed=1)
    assert changed["trust"]["replay"] == "empty-kernel"
    assert changed["trust"]["translation"] == changed["translation"] != trusted["trust"]["translation"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
