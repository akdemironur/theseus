"""Prove a signed first-hit index and replay a missing -1 sentinel."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


SOURCE = """int index_of(const int *p, int n, int key) {
    for (int i = 0; i < n; ++i)
        if (p[i] == key) return i;
    return -1;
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
    inputs = [([], -7), ([-1, -1, 2], -1), ([9, -2, -2, 4], -2),
              ([-3, 0, 7], 7), ([0, -3, 8], -1), ([1, 1], 0)]
    rows = [dict(xs=xs, key=k, expected=xs.index(k) if k in xs else -1) for xs, k in inputs]
    equal, different = '[["==","key"]]', '[["!=","key"]]'
    intent = ["--index-where", equal, "--examples", cases.name]
    # An empty slice is admitted. A miss returns -1, even when the length is zero.
    for wrong in [0, None]:
        cases.write_text(json.dumps([{**rows[0], "expected": wrong}]))
        assert cli("spec", *intent, expect="inconsistent", code=1)["index"] == 0
    cases.write_text(json.dumps(rows))
    choice = cli("spec", *intent, expect="suggestions")
    assert choice["decision"] == "explicit" and choice["candidates"] == ["index-where"]
    error = cli("spec", "--index-where", different, "--examples", cases.name,
                expect="inconsistent", code=1)
    assert error["index"] == 1

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = app / "index.cpp"
    source.write_text(SOURCE)
    (app / "compile_commands.json").write_text(json.dumps([{
        "directory": str(app), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    function = ["--function", "index_of"]
    target = ["--target", "index"]
    start = cli("start", *target, *function, *intent, expect="generated")
    contract = start["contract"]
    assert contract["name"] == "index-where" and contract["slots"] == 4
    assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)
    cases.unlink()
    cli("check", *target, expect="checked")
    cli("start", "--target", "wrong", *function, "--index-where", different, expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    archive, bundle = root / "index.json", root / "refuted"
    packed = cli("pack-query", *approved, "--out", archive, expect="packed")
    assert packed["reviewedLock"] == digest and packed["review"] == "statement-only"

    edited = SOURCE.replace("return -1;", "return 0;")
    source.write_text(edited)
    changed = cli("check-change", *approved, "--from-examples", "--out", bundle,
                  expect="refuted", code=1)
    assert changed["reviewedLock"] == digest != changed["lock"]
    assert changed["search"] == "examples" and changed["origin"]["sample"] == 0
    assert changed["witness"] == dict(xs=[], key=-7, expected=-1, observed=0)
    assert changed["trust"]["replay"] == "empty-kernel"

    app.rename(root / "moved")
    replay = cli("replay-query", "--from-query", archive, "--expect-lock", digest, "--bundle", bundle,
                 "--expect-bundle-lock", changed["lock"], cwd=root, expect="refuted", code=1)
    assert replay["scope"] == "archived-model" and replay["trust"]["replay"] == "empty-kernel"
    for field in ["reviewedLock", "lock", "translation", "witness", "regression_cpp"]:
        assert replay[field] == changed[field]
    alias = "\nconstexpr auto lower_bound = index_of;\n"
    check_regression(compiler, replay["regression_cpp"], SOURCE + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
