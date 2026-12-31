"""Prove early returns for find, any and all, then refute a wrong hit index."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """int find_key(const int *p, int n, int key) {
    for (int i = 0; i < n; ++i)
        if (p[i] == key) return i;
    return n;
}

int first_negative(int n, const int *p) {
    for (int i = 0; i < n; ++i)
        if (p[i] < 0) return i;
    return n;
}

int positives(const int *p, int n) {
    int count = 0;
    for (int i = 0; i < n; ++i)
        if (p[i] > 0) ++count;
    return count;
}

int any_in_band(const int *p, int n, int key) {
    int i = 0;
    while (i < n) {
        if (p[i] >= key && p[i] <= 5) return 1;
        ++i;
    }
    return 0;
}

int all_in_band(const int *p, int n, int key) {
    for (int i = 0; i < n; ++i) {
        if (p[i] < key || p[i] > 5) return 0;
    }
    return 1;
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
    source = root / "early.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    cases = root / "cases.json"
    inputs = [([], 0), ([-2], -2), ([9, -2, -2], -2), ([3, 6], 4),
              ([4, 5, 4], 3), ([5, 6], 5), ([8, -1, 4], 4)]
    band = '[[">=","key"],["<=",5]]'
    for fn, kind, clauses, predict in [
        ("find_key", "find-where", '[["==","key"]]', lambda xs, k: xs.index(k) if k in xs else len(xs)),
        ("any_in_band", "any-where", band, lambda xs, k: any(k <= x <= 5 for x in xs)),
        ("all_in_band", "all-where", band, lambda xs, k: all(k <= x <= 5 for x in xs)),
    ]:
        rows = [dict(xs=xs, key=k, expected=int(predict(xs, k))) for xs, k in inputs]
        cases.write_text(json.dumps(rows))
        start = cli("start", "--target", fn, "--function", fn, "--" + kind, clauses,
                    "--examples", cases.name, expect="generated")
        contract = start["contract"]
        assert contract["name"] == kind and contract["slots"] == 4
        assert contract["roles"] == ["data", "length", "key"] and contract["examples"] == len(rows)
    for fn, kind, condition, predict, roles, slots in [
        ("first_negative", "--find-where", '[["<",0]]',
         lambda xs: next((i for i, x in enumerate(xs) if x < 0), len(xs)), ["length", "data"], 3),
        ("positives", "--count-where", '[[">",0]]',
         lambda xs: sum(x > 0 for x in xs), ["data", "length"], 4),
    ]:
        rows = [dict(xs=xs, expected=predict(xs)) for xs, _ in inputs]
        cases.write_text(json.dumps(rows))
        start = cli("start", "--target", fn, "--function", fn, kind, condition,
                    "--examples", cases.name, expect="generated")
        assert start["contract"]["roles"] == roles and start["contract"]["slots"] == slots
        cli("check", "--target", fn, expect="checked")
    cli("spec", "--contract", "count-gt", "--examples", cases.name, expect="invalid_input", code=1)
    cli("start", "--function", "positives", "--target", "needs_key", "--count-where",
        '[[">","key"]]', expect="unsupported", code=1)
    cases.unlink()
    for fn in ["any_in_band", "all_in_band"]:
        cli("check", "--target", fn, expect="checked")

    # Without examples the wrong predicate must fail in the proof itself.
    cli("start", "--target", "wrong", "--function", "find_key", "--find-where",
        '[["!=","key"]]', expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    # A correct hit predicate cannot justify the wrong fallback or a skipped element.
    for name, edit in [("fallback", SOURCE.replace("return n;", "return 0;")),
                       ("skip", SOURCE.replace("++i)", "i += 2)", 1))]:
        source.write_text(edit)
        cli("start", "--target", name, "--function", "find_key", "--find-where",
            '[["==","key"]]', expect="generated")
        failed = cli("check", "--target", name, expect="lean_error", code=1)
        assert failed["module"] == "Proof" and failed["diagnostics"]
    source.write_text(SOURCE)
    target = ["--target", "find_key"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    source.write_text(SOURCE.replace("return i;", "return n;"))
    changed = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert changed["reviewedLock"] == digest != changed["lock"]
    assert changed["search"] == "examples" and changed["origin"]["sample"] == 1
    assert changed["witness"] == dict(xs=[-2], key=-2, expected=0, observed=1)
    assert changed["trust"]["replay"] == "empty-kernel"
    assert changed["trust"]["translation"] == changed["translation"] != trusted["trust"]["translation"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
