"""Distinguish balance extrema from final totals and extrema of the adjustments."""
from itertools import accumulate
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression
from infer_fold import LO, HI, predictions as folds
from overflow import overflow


BALANCES = {"balance-min": min, "balance-max": max}


def predictions(xs, key):
    totals = list(accumulate(xs, initial=key))
    safe = all(LO <= n <= HI for n in totals)
    return {**folds(xs, key), **{name: op(totals) if safe else None for name, op in BALANCES.items()}}


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    interview = ["spec", "--infer-balance"]
    initial = cli(*interview)
    assert initial["decision"] == "ambiguous" and initial["considered"] == 6
    q = initial["question"]
    assert (q["xs"], q["key"], q["maxRemaining"]) == ([5, -4], -2, 1)
    answers = predictions(q["xs"], q["key"])
    assert set(initial["candidates"]) == set(answers) and "arguments" not in initial
    assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
        (value, [name]) for name, value in answers.items())
    for extra in [["--infer-fold"], ["--infer-balance"], ["--contract", "balance-min"]]:
        cli(*interview, *extra, expect="invalid_input", code=1)

    # Adding one overflows before the cancellation. Multiplying by 1 and -1 is safe.
    cases.write_text(json.dumps([dict(xs=[1, -1], key=HI, expected=None)]))
    assert set(cli(*interview, *examples)["candidates"]) == {*BALANCES, "seeded-sum"}

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/balances"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "balances.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    inputs = [([], -7), ([-5, 4], 2), ([1, -1], HI), ([-1, 1], HI),
              ([-1, -1, 1], LO + 1), ([1, -1], LO), ([LO, HI], 0), ([3, -8, 6, 1], -2)]
    for name, answer in answers.items():
        rows = [dict(xs=q["xs"], key=q["key"], expected=answer)]
        cases.write_text(json.dumps(rows))
        choice = cli(*interview, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples]
        assert choice["keyRole"] == "seed"
        if name not in BALANCES:
            continue
        rows += [dict(xs=xs, key=k, expected=predictions(xs, k)[name]) for xs, k in inputs]
        if name == "balance-max":
            assert json.loads((project / cases.name).read_text()) == rows[:5]
        # An excluded intermediate total cannot be accepted even if the final total fits.
        for i, wrong in [(3, HI), (4, None), (5, LO), (6, None)]:
            cases.write_text(json.dumps([{**rows[i], "expected": wrong}]))
            assert cli("spec", *choice["arguments"], expect="inconsistent", code=1)["index"] == 0
        cases.write_text(json.dumps(rows))
        excluded = [dict(sample=i, overflow=overflow("seeded-sum", rows[i])) for i in [3, 5]]
        for result in [cli(*interview, *examples), cli("spec", *choice["arguments"])]:
            assert result["exclusions"] == excluded
            assert result["objective"] == choice["objective"] and result["domain"] == choice["domain"]

        fn = name.replace("-", "_")
        start = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
        contract = start["contract"]
        assert contract["name"] == name and contract["roles"] == ["data", "length", "key"]
        assert contract["examples"] == len(rows) and contract["keyRole"] == "seed"
        folder = root / "verification" / fn
        assert "theorem Audit.sample3 : ¬ allowed" in (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        assert "theorem Audit.attained" in proof and "theorem Audit.optimal" in proof
        assert "theorem Audit.call3 " not in proof and "theorem Audit.call4 " in proof
        cli("check", "--target", fn, expect="checked")

        total = cli("start", "--target", "sum", "--function", fn,
                    "--contract", "seeded-sum", "--preview", expect="preview")
        draft = root / "sum.lean"
        draft.write_text(total["spec"])
        diff = cli("diff-query", "--before", draft, "--after", folder / "Spec.lean",
                   expect="query_changed", code=1)
        assert diff["domain"] == "same" and diff["returnComparison"] == "different"
        witness = diff["returnWitness"]
        out = predictions(witness["xs"], witness["key"])
        assert out["seeded-sum"] == witness["before"] != witness["after"] == out[name]

    cli("start", "--target", "wrong", "--function", "balance_max",
        "--contract", "balance-min", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    # A peak can be neither an element nor the seed. The negative theorem
    # and its archived replay must compute the same intermediate total.
    target = ["--target", "balance_max"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "peak.json", expect="packed")
    original = source.read_text()
    edited = original.replace("best = total;", "best = p[i];", 1)
    assert edited != original
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel"
    assert result["origin"]["sample"] == 0 and result["origin"]["xs"] == [5, -4]
    assert result["witness"] == dict(xs=[5], key=-2, expected=3, observed=5)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "peak.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    alias = "\nconstexpr auto lower_bound = balance_max;\n"
    check_regression(compiler, result["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
