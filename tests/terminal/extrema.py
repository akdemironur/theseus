"""Check signed seeded extrema, then replay a portable negative return witness."""
from bisect import bisect_left
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


MINIMUM = """int minimum(const int *p, int n, int seed) {
    int i = 0;
    int best = seed;
    while (i < n) {
        if (p[i] < best) best = p[i];
        ++i;
    }
    return best;
}
"""
MAXIMUM = MINIMUM.replace("minimum(const int *p, int n, int seed)",
                          "maximum(int seed, const int *p, int n)").replace("< best", "> best")
LO, HI = -2**31, 2**31 - 1


def predict(name, xs, key):
    if name == "count-equal":
        return xs.count(key)
    if name == "lower-bound":
        return bisect_left(xs, key) if xs == sorted(xs) else None
    if all(LO <= x <= HI for x in [key, *xs]):
        return {"seeded-min": min, "seeded-max": max}[name]([key, *xs])
    return None


def exercise(root, exe):
    def cli(cwd, *args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=cwd, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:2500]
        return result

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    old, new = root / "producer", root / "consumer"
    for folder in [old, new]:
        folder.mkdir()
        source = folder / "extrema.cpp"
        (folder / "compile_commands.json").write_text(json.dumps([{
            "directory": str(folder), "file": str(source),
            "arguments": [compiler, "-std=c++20", "-c", str(source)]
        }]))
    (old / "extrema.cpp").write_text(MINIMUM + MAXIMUM)
    specs = {}
    inputs = [([], -7), ([-7, -7], LO), ([HI, LO, 0], -2), ([-8, -3, -6], -4),
              ([43, 42], 99), ([], HI), ([], LO)]
    for name, fn, roles in [("seeded-min", "minimum", ["data", "length", "key"]),
                            ("seeded-max", "maximum", ["key", "data", "length"])]:
        rows = [dict(xs=xs, key=k, expected=predict(name, xs, k)) for xs, k in inputs]
        cases = old / f"{fn}.json"
        intent = ["--contract", name, "--examples", cases.name]
        for invalid in [LO - 1, HI + 1]:
            cases.write_text(json.dumps([{**rows[0], "expected": invalid}]))
            cli(old, "spec", *intent, expect="invalid_input", code=1)
        for wrong in [0, None]:
            cases.write_text(json.dumps([{**rows[0], "expected": wrong}]))
            assert cli(old, "spec", *intent, expect="inconsistent", code=1)["index"] == 0
        cases.write_text(json.dumps(rows))
        choice = cli(old, "spec", *intent, expect="suggestions")
        assert choice["decision"] == "explicit" and choice["candidates"] == [name]
        assert cli(old, "spec", "--contract", name, expect="suggestions")["objective"] == choice["objective"]
        target = ["--target", fn]
        start = cli(old, "start", *target, "--function", fn, *intent, expect="generated")
        contract = start["contract"]
        assert contract["name"] == name and contract["roles"] == roles and contract["slots"] == 5
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
        assert cli(old, "generate", *target, *intent, expect="generated")["created"] == []
        specs[name] = old / "verification" / fn / "Spec.lean"
        cases.unlink()

    for name in ["count-equal", "lower-bound"]:
        preview = cli(old, "start", "--target", "draft", "--function", "minimum",
                      "--contract", name, "--preview", expect="preview")
        specs[name] = old / f"{name}.lean"
        specs[name].write_text(preview["spec"])

    def compare(a, b, domain):
        diff = cli(old, "diff-query", "--before", specs[a], "--after", specs[b],
                   expect="query_changed", code=1)
        assert diff["domain"] == domain and diff["returnComparison"] == "different"
        assert (diff["reverseDomainWitness"] is not None) == (domain == "incomparable")
        for field in ["returnWitness", "domainWitness", "reverseDomainWitness"]:
            w = diff[field]
            if w is None:
                assert field == "reverseDomainWitness" or (field == "domainWitness" and domain == "same")
                continue
            xs, key = w["xs"], w["key"]
            assert predict(a, xs, key) == w["before"] != w["after"] == predict(b, xs, key), w
            assert (None in (w["before"], w["after"])) == (field != "returnWitness")

    compare("seeded-min", "seeded-max", "same")
    compare("count-equal", "seeded-min", "narrower")
    compare("seeded-min", "count-equal", "wider")
    compare("lower-bound", "seeded-max", "incomparable")
    compare("seeded-min", "lower-bound", "incomparable")
    cli(old, "check", "--target", "minimum", expect="checked")
    target = ["--target", "maximum"]
    digest = cli(old, "lock", *target, expect="locked")["lock"]
    approved = ["--expect-lock", digest]
    verified = cli(old, "trust", *target, *approved, expect="verified")
    assert verified["trust"]["replay"] == "empty-kernel"
    archive = root / "reviewed max.json"
    packed = cli(old, "pack-query", *target, *approved, "--out", archive, expect="packed")
    assert packed["reviewedLock"] == digest and packed["review"] == "statement-only"
    old.rename(root / "producer moved")

    edited = MAXIMUM.replace("> best", "< best")
    (new / "extrema.cpp").write_text(edited)
    bundle = root / "refuted"
    review = ["--from-query", archive, *approved]
    found = cli(new, "check-query", "--function", "maximum", *review, "--from-examples",
                "--out", bundle, expect="refuted", code=1)
    assert found["reviewedLock"] == digest != found["lock"]
    assert found["trust"]["replay"] == "empty-kernel" and found["origin"]["xs"] == [-7, -7]
    assert found["witness"] == dict(xs=[-7], key=LO, expected=-7, observed=LO)
    assert not (new / ".theseus").exists() and not (new / "verification").exists()
    new.rename(root / "consumer moved")
    replay = cli(root, "replay-query", *review, "--bundle", bundle,
                 "--expect-bundle-lock", found["lock"], expect="refuted", code=1)
    assert replay["scope"] == "archived-model" and replay["trust"]["replay"] == "empty-kernel"
    for key in ["reviewedLock", "lock", "translation", "witness", "regression_cpp"]:
        assert replay[key] == found[key]
    # The shared regression harness calls a function pointer named lower_bound.
    alias = "\nconstexpr auto lower_bound = maximum;\n"
    check_regression(compiler, replay["regression_cpp"], MAXIMUM + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
