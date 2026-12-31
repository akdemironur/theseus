"""Infer comparisons with the preceding reading and refute a stale predecessor."""
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


OPS = {"count-rises": operator.gt, "count-falls": operator.lt,
       "count-repeats": operator.eq, "count-changes": operator.ne,
       "count-nondecreasing": operator.ge, "count-nonincreasing": operator.le}


def predict(name, xs, key):
    return sum(OPS[name](x, prev) for x, prev in zip(xs, [key, *xs]))


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/transitions"
    cases = root / "cases.json"
    cases.write_bytes((project / cases.name).read_bytes())
    interview = ["spec", "--infer-transition"]
    initial = cli(*interview, expect="suggestions")
    assert initial["decision"] == "ambiguous" and initial["considered"] == 6
    assert set(initial["candidates"]) == set(OPS) and "arguments" not in initial
    q = initial["question"]
    assert q["maxRemaining"] == 1
    assert json.loads(cases.read_text()) == [dict(xs=q["xs"], key=q["key"], expected=1)]
    assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
        (predict(name, q["xs"], q["key"]), [name]) for name in OPS)
    cli(*interview, "--infer-fold", expect="invalid_input", code=1)
    cli(*interview, "--contract", "count-rises", expect="invalid_input", code=1)
    for wrong in (None, 1):
        cases.write_text(json.dumps([dict(xs=[], key=-1, expected=wrong)]))
        error = cli(*interview, "--examples", cases.name, expect="inconsistent", code=1)
        assert error["index"] == 0

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "transitions.cpp"
    original = (project / source.name).read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # One rise, two falls and four repeats give six distinct counts.
    lo, hi = -2**31, 2**31 - 1
    inputs = [([1, 1, 1, 1, 1, 0, -1], 0), ([], -7), ([lo], lo),
              ([hi, lo, lo, hi], lo), ([lo, hi, hi, lo], hi), ([-1, -3, -2], -2)]
    for name in OPS:
        rows = [dict(xs=xs, key=k, expected=predict(name, xs, k)) for xs, k in inputs]
        cases.write_text(json.dumps(rows[:1]))
        choice = cli(*interview, "--examples", cases.name, expect="suggestions")
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, "--examples", cases.name]
        cases.write_text(json.dumps(rows))
        explicit = cli("spec", *choice["arguments"], expect="suggestions")
        for field in ["domain", "objective"]:
            assert choice[field] and choice[field] == explicit[field]
        if name in ("count-rises", "count-repeats"):
            fn = name.split("-")[1]
            start = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
            contract = start["contract"]
            assert contract["name"] == name and contract["slots"] == 6
            assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)
    # Comparing to the fixed key agrees on every singleton but misses
    # the change of predecessor when a sample is repeated.
    fixed = cli("start", "--target", "fixed", "--function", "rises", "--contract", "count-gt",
                "--preview", expect="preview")
    draft = root / "fixed.lean"
    draft.write_text(fixed["spec"])
    diff = cli("diff-query", "--before", "verification/rises/Spec.lean", "--after", draft,
               expect="query_changed", code=1)
    assert diff["domain"] == "same" and diff["returnComparison"] == "different"
    assert diff["returnWitness"] == dict(xs=[1, 1], key=0, before=1, after=2)
    cases.unlink()
    cli("check", "--target", "repeats", expect="checked")
    cli("start", "--target", "wrong", "--function", "rises", "--contract", "count-nondecreasing",
        expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "rises"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    edited = original.replace("        prev = p[i];\n", "", 1)
    source.write_text(edited)
    changed = cli("check-change", *approved, "--from-boundaries", expect="refuted", code=1)
    assert changed["search"] == "boundaries" and changed["reviewedLock"] == digest != changed["lock"]
    assert changed["trust"]["replay"] == "empty-kernel"
    witness = changed["witness"]
    xs, key = witness["xs"], witness["key"]
    assert witness["expected"] == predict("count-rises", xs, key) != witness["observed"]
    assert witness["observed"] == sum(x > key for x in xs)
    alias = "\nconstexpr auto lower_bound = rises;\n"
    check_regression(compiler, changed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
