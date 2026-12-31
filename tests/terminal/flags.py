"""Prove integer any/all flags and replay a wrong empty-input result."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


SOURCE = """int contains_key(const int *p, int n, int key) {
    int found = 0;
    for (int i = 0; i < n; ++i)
        if (p[i] == key) found = 1;
    return found;
}

int all_in_band(const int *p, int n, int key) {
    int ok = 1;
    int i = 0;
    while (i < n) {
        if (p[i] < key || p[i] > 5) ok = 0;
        ++i;
    }
    return ok;
}
"""


def exercise(root, exe):
    app = root / "app"
    app.mkdir()

    def cli(*args, expect, code=0, cwd=app):
        run = subprocess.run([exe, *args, "--json"], cwd=cwd, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:2500]
        return result

    cases = app / "cases.json"
    equal, band = '[["==","key"]]', '[[">=","key"],["<=",5]]'
    domain = cli("spec", "--count-where", band, expect="suggestions")["domain"]
    cases.write_text(json.dumps([dict(xs=[], key=-2, expected=0)]))
    error = cli("spec", "--all-where", band, "--examples", cases.name, expect="inconsistent", code=1)
    assert error["index"] == 0

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = app / "flags.cpp"
    source.write_text(SOURCE)
    (app / "compile_commands.json").write_text(json.dumps([{
        "directory": str(app), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    inputs = [([], -2), ([-2, -2, 5], -2), ([4, 5, 4], 3), ([2, 3, 4], 3),
              ([5, 6], 5), ([9, -7], 0), ([6], 6)]
    for fn, kind, clauses, predict in [
        ("contains_key", "any-where", equal, lambda xs, k: k in xs),
        ("all_in_band", "all-where", band, lambda xs, k: all(k <= x <= 5 for x in xs)),
    ]:
        rows = [dict(xs=xs, key=k, expected=int(predict(xs, k))) for xs, k in inputs]
        cases.write_text(json.dumps(rows))
        start = cli("start", "--target", fn, "--function", fn, "--" + kind, clauses,
                    "--examples", cases.name, expect="generated")
        contract = start["contract"]
        assert contract["name"] == kind and contract["domain"] == domain
        assert contract["slots"] == 5 and contract["examples"] == len(rows)
    cases.unlink()
    cli("check", "--target", "contains_key", expect="checked")

    # Without samples the proof itself must rule out the opposite predicate.
    cli("start", "--target", "wrong", "--function", "contains_key",
        "--any-where", '[["!=","key"]]', expect="generated")
    wrong = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert wrong["module"] == "Proof" and wrong["diagnostics"]

    target = ["--target", "all_in_band"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trust = cli("trust", *approved, expect="verified")
    assert trust["lock"] == digest and trust["trust"]["replay"] == "empty-kernel"
    archive, bundle = root / "all.json", root / "refuted"
    packed = cli("pack-query", *approved, "--out", archive, expect="packed")
    assert packed["reviewedLock"] == digest and packed["review"] == "statement-only"
    edited = SOURCE.replace("int ok = 1;", "int ok = 0;")
    source.write_text(edited)
    changed = cli("check-change", *approved, "--from-examples", "--out", bundle,
                  expect="refuted", code=1)
    assert changed["reviewedLock"] == digest != changed["lock"]
    assert changed["search"] == "examples" and changed["origin"]["sample"] == 0
    assert changed["witness"] == dict(xs=[], key=-2, expected=1, observed=0)
    assert changed["trust"]["replay"] == "empty-kernel"

    app.rename(root / "moved")
    replay = cli("replay-query", "--from-query", archive, "--expect-lock", digest, "--bundle", bundle,
                 "--expect-bundle-lock", changed["lock"], cwd=root, expect="refuted", code=1)
    assert replay["scope"] == "archived-model" and replay["trust"]["replay"] == "empty-kernel"
    for field in ["reviewedLock", "lock", "translation", "witness", "regression_cpp"]:
        assert replay[field] == changed[field]
    alias = "\nconstexpr auto lower_bound = all_in_band;\n"
    check_regression(compiler, replay["regression_cpp"], SOURCE + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
