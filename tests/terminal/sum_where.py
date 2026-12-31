"""Check filtered signed sums and replay a strict comparison regression."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


SOURCE = """int sum_from(const int *p, int n, int key) {
    int total = 0;
    for (int i = 0; i < n; i++) {
        if (p[i] >= key) total += p[i];
    }
    return total;
}

int sum_outside(const int *p, int n, int key) {
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (p[i] < key || p[i] > 5) {}
        else total = p[i] + total;
    }
    return total;
}

int sum_band(int key, const int *p, int n) {
    int i = 0;
    int total = 0;
    while (i < n) {
        if (p[i] >= key)
            if (p[i] <= 5)
                total = total + p[i];
        ++i;
    }
    return total;
}
"""
LO, HI = -2**31, 2**31 - 1


def predict(xs, key, ceiling):
    total = 0
    for x in xs:
        if key <= x <= ceiling:
            total += x
            if not LO <= total <= HI:
                return None
    return total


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

    flag = "--sum-where"
    lower, band = '[[">=","key"]]', '[[">=","key"],["<=",5]]'
    plain = cli("spec", flag, lower, expect="suggestions")
    assert plain["decision"] == "explicit" and plain["candidates"] == ["sum-where"]
    cli("spec", flag, "[]", expect="invalid_input", code=1)
    for extra in [(flag, band), ("--count-where", lower), ("--contract", "seeded-sum"),
                  ("--infer-scan", "[5]"), ("--infer-fold",)]:
        cli("spec", flag, lower, *extra, expect="invalid_input", code=1)

    # The first list fits as an unfiltered sum. Skipping the negative values
    # overflows at input index 3, before the last element could cancel it.
    inputs = [([-9, HI, -8, 1, -1], -7), ([LO, -1, 1], LO), ([-9, -7, 0, -7, 2], -7),
              ([], -7), ([0, -1], 1), ([LO, -1, 1], -7), ([5, 6, 5], 5), ([HI], HI)]
    overflow = dict(index=3, accumulator=HI, operator="+", operand=1,
                    exactResult=str(HI + 1), prefix=[-9, HI, -8, 1])
    underflow = dict(index=1, accumulator=LO, operator="+", operand=-1,
                     exactResult=str(LO - 1), prefix=[LO, -1])
    cases = app / "cases.json"
    cases.write_text(json.dumps([dict(xs=inputs[0][0], key=-7, expected=HI)]))
    error = cli("spec", flag, lower, "--examples", cases.name, expect="inconsistent", code=1)
    assert error["index"] == 0 and error["predictions"][0]["overflow"] == overflow

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = app / "totals.cpp"
    source.write_text(SOURCE)
    (app / "compile_commands.json").write_text(json.dumps([{
        "directory": str(app), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    for fn, predicate, ceiling, roles in [
        ("sum_outside", band, 5, ["data", "length", "key"]),
        ("sum_band", band, 5, ["key", "data", "length"]),
        ("sum_from", lower, HI, ["data", "length", "key"]),
    ]:
        rows = [dict(xs=xs, key=k, expected=predict(xs, k, ceiling)) for xs, k in inputs]
        cases.write_text(json.dumps(rows))
        intent = [flag, predicate, "--examples", cases.name]
        choice = cli("spec", *intent, expect="suggestions")
        exclusions = [dict(sample=1, overflow=underflow)]
        if predicate == lower:
            exclusions.insert(0, dict(sample=0, overflow=overflow))
            assert choice["objective"] == plain["objective"]
        assert choice["exclusions"] == exclusions
        contract = cli("start", "--target", fn, "--function", fn, *intent, expect="generated")["contract"]
        assert contract["name"] == "sum-where" and contract["roles"] == roles and contract["slots"] == 5
        assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)
    cases.unlink()

    def draft(name, condition):
        preview = cli("start", "--target", name, "--function", "sum_from", flag, condition,
                      "--preview", expect="preview")
        path = app / (name + ".lean")
        path.write_text(preview["spec"])
        return path

    # Accepting zero changes the predicate, but no partial or final sum.
    nonnegative = draft("nonnegative", '[[">=",0]]')
    positive = draft("positive", '[[">",0]]')
    alias = cli("diff-query", "--before", nonnegative, "--after", positive,
                expect="query_changed", code=1)
    assert alias["returnComparison"] == "same_on_shared_int32"
    assert alias["domain"] == "same" and alias["returnWitness"] is None
    other = draft("negative", '[["<",0]]')
    changed = cli("diff-query", "--before", positive, "--after", other,
                  expect="query_changed", code=1)
    assert changed["returnComparison"] == "different"
    assert changed["domain"] == "incomparable"
    for name in ["domainWitness", "reverseDomainWitness", "returnWitness"]:
        w = changed[name]
        a = sum(x for x in w["xs"] if x > 0)
        b = sum(x for x in w["xs"] if x < 0)
        assert w["before"] == (a if a <= HI else None)
        assert w["after"] == (b if b >= LO else None)
        assert w["before"] != w["after"]
    cli("check", "--target", "sum_band", expect="checked")
    cli("check", "--target", "sum_outside", expect="checked")
    target = ["--target", "sum_from"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    archive, bundle = root / "reviewed.json", root / "refuted"
    cli("pack-query", *approved, "--out", archive, expect="packed")
    edited = SOURCE.replace(">= key", "> key", 1)
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", bundle,
                 expect="refuted", code=1)
    assert result["reviewedLock"] == digest != result["lock"] and result["trust"]["replay"] == "empty-kernel"
    assert result["excluded"] == 2 and result["origin"]["xs"] == inputs[2][0]
    # The reviewed total is -12. A single equality already distinguishes > from >=.
    assert result["witness"] == dict(xs=[-7], key=-7, expected=-7, observed=0)
    app.rename(root / "moved")
    replay = cli("replay-query", "--from-query", archive, "--expect-lock", digest, "--bundle", bundle,
                 "--expect-bundle-lock", result["lock"], cwd=root, expect="refuted", code=1)
    assert replay["scope"] == "archived-model" and replay["trust"]["replay"] == "empty-kernel"
    assert replay["witness"] == result["witness"] and replay["regression_cpp"] == result["regression_cpp"]
    alias = "\nconstexpr auto lower_bound = sum_from;\n"
    check_regression(compiler, replay["regression_cpp"], SOURCE + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
