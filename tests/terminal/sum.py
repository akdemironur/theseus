"""Prove signed sums with prefix bounds and replay a dropped-accumulator bug."""
from itertools import accumulate
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


SOURCE = """int sum_for(const int *p, int n, int seed) {
    int sum = seed;
    for (int i = 0; i < n; i++) {
        sum += p[i];
    }
    return sum;
}

int sum_while(const int *p, int n, int seed) {
    int i = 0;
    int sum = seed;
    while (i < n) {
        sum = sum + p[i];
        ++i;
    }
    return sum;
}
"""
LO, HI = -2**31, 2**31 - 1


def expected(xs, seed):
    if all(LO <= x <= HI for x in xs) and all(LO <= n <= HI for n in accumulate([seed, *xs])):
        return seed + sum(xs)
    return None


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

    # The same final total can hide an overflowing intermediate addition.
    inputs = [([1, -1], HI), ([-1, 1], LO), ([-3], -4), ([], -7),
              ([-1, 1], HI), ([1, -1], LO), ([HI, LO], 0)]
    rows = [dict(xs=xs, key=k, expected=expected(xs, k)) for xs, k in inputs]
    cases = app / "cases.json"
    intent = ["--contract", "seeded-sum", "--examples", cases.name]
    for i in [0, 1, 4, 5]:
        wrong = rows[i]["key"] if i < 2 else None
        cases.write_text(json.dumps([{**rows[i], "expected": wrong}]))
        assert cli("spec", *intent, expect="inconsistent", code=1)["index"] == 0
    cases.write_text(json.dumps(rows))
    choice = cli("spec", *intent, expect="suggestions")
    assert choice["decision"] == "explicit" and choice["candidates"] == ["seeded-sum"]

    inferred = cli("spec", "--infer-fold", "--examples", cases.name, expect="suggestions")
    assert inferred["decision"] == "unique" and inferred["arguments"] == intent

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = app / "sum.cpp"
    source.write_text(SOURCE)
    (app / "compile_commands.json").write_text(json.dumps([{
        "directory": str(app), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    for fn in ["sum_while", "sum_for"]:
        start = cli("start", "--target", fn, "--function", fn, *inferred["arguments"], expect="generated")
        contract = start["contract"]
        assert contract["name"] == "seeded-sum" and contract["slots"] == 5
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
    cases.unlink()
    cli("check", "--target", "sum_while", expect="checked")

    preview = cli("start", "--target", "peak", "--function", "sum_for",
                  "--contract", "seeded-max", "--preview", expect="preview")
    peak = app / "peak.lean"
    peak.write_text(preview["spec"])
    diff = cli("diff-query", "--before", peak, "--after", "verification/sum_for/Spec.lean",
               expect="query_changed", code=1)
    assert diff["domain"] == "narrower" and diff["returnComparison"] == "different"
    assert diff["after"]["examples"] == rows
    for field in ["domainWitness", "returnWitness"]:
        w = diff[field]
        xs, key = w["xs"], w["key"]
        assert all(LO <= x <= HI for x in [key, *xs])
        assert max([key, *xs]) == w["before"] != w["after"] == expected(xs, key)
        assert (w["after"] is None) == (field == "domainWitness")

    target = ["--target", "sum_for"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    archive, bundle = root / "sum.json", root / "refuted"
    cli("pack-query", *approved, "--out", archive, expect="packed")
    edited = SOURCE.replace("sum += p[i];", "sum = p[i];")
    source.write_text(edited)
    found = cli("check-change", *approved, "--from-examples", "--out", bundle,
                expect="refuted", code=1)
    assert found["excluded"] == 2 and found["origin"]["sample"] == 2
    assert found["witness"] == dict(xs=[-3], key=-4, expected=-7, observed=-3)
    assert found["reviewedLock"] == digest != found["lock"] and found["trust"]["replay"] == "empty-kernel"

    # The expected sum need not occur among the arguments, unlike a seeded extremum.
    app.rename(root / "moved")
    replay = cli("replay-query", "--from-query", archive, "--expect-lock", digest, "--bundle", bundle,
                 "--expect-bundle-lock", found["lock"], cwd=root, expect="refuted", code=1)
    assert replay["scope"] == "archived-model" and replay["trust"]["replay"] == "empty-kernel"
    assert replay["witness"] == found["witness"] and replay["regression_cpp"] == found["regression_cpp"]
    alias = "\nconstexpr auto lower_bound = sum_for;\n"
    check_regression(compiler, replay["regression_cpp"], SOURCE + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
