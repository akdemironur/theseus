"""Interview the signed folds with no project or compiler available."""
from itertools import accumulate
import json
import operator
import os
from pathlib import Path
import subprocess
import sys
import tempfile


LO, HI = -2**31, 2**31 - 1


def predictions(xs, key):
    values = [key, *xs]

    def bounded(op):
        for n in accumulate(values, op):
            if not LO <= n <= HI:
                return None
        return n

    return {"seeded-min": min(values), "seeded-max": max(values),
            "seeded-sum": bounded(operator.add), "seeded-product": bounded(operator.mul)}


def exercise(root, exe):
    cases = root / "signed examples.json"
    flags = ["--infer-fold", "--examples", cases.name]

    def cli(*args, expect="suggestions"):
        run = subprocess.run([exe, "spec", *args, "--json"], cwd=root, env=dict(os.environ, PATH=""),
                             text=True, capture_output=True, timeout=20)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        assert (run.returncode, result["status"]) == (int(expect != "suggestions"), expect), (args, result)
        return result

    def interview(*rows):
        if rows:
            cases.write_text(json.dumps([dict(xs=xs, key=k, expected=n) for xs, k, n in rows]))
        options = set(predictions([], 0))
        for i, (xs, key, expected) in enumerate(rows):
            answers = predictions(xs, key)
            options = {name for name in options if answers[name] == expected}
            if not options:
                error = cli(*flags, expect="inconsistent")
                assert error["index"] == i and error["expected"] == expected
                return
        result = cli(*flags) if rows else cli("--infer-fold")
        assert result["considered"] == 4 and sorted(result["candidates"]) == sorted(options)
        if len(options) == 1:
            name, = options
            assert result["decision"] == "unique"
            assert result["arguments"] == ["--contract", name, "--examples", cases.name]
            explicit = cli(*result["arguments"])
            assert explicit["decision"] == "explicit" and explicit["candidates"] == [name]
            for field in ["objective", "domain"]:
                assert result[field] and result[field] == explicit[field]
            return
        assert result["decision"] == "ambiguous" and "arguments" not in result
        q = result["question"]
        assert (q["xs"], q["key"], q["maxRemaining"]) == ([-2], 3, 1)
        predicted = predictions(q["xs"], q["key"])
        assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
            (predicted[name], [name]) for name in options)

    assert set(cli()["candidates"]) == {"count-equal", "count-ne", "count-lt", "count-le",
                                        "count-gt", "count-ge", "lower-bound", "upper-bound"}
    interview()
    interview(([], -7, -7))
    # Every two-way ambiguity still has a one-element separating question.
    interview(([-1], 0, -1))
    interview(([1], 0, 1))
    interview(([-3], -3, -3))
    interview(([-1], 1, -1))
    interview(([1], 2, 2))
    interview(([2], 2, 4))
    for answer in [-2, 3, 1, -6]:
        interview(([-2], 3, answer))
    interview(([-1], 0, -1), ([-2], 3, 3))

    # Intermediate overflow excludes an input even when the final total fits.
    for key, step in [(HI, 1), (LO, -1)]:
        overflow = ([step, -step], key, None)
        interview(overflow, ([-step, step], key, key))
        interview(overflow, ([-step, step], key, None))
        interview(([step, -step], key, key))
    # A zero multiplier prevents a later overflow but cannot undo one.
    for key, factor in [(LO, -1), (HI, 2)]:
        interview(([factor, 0], key, None), ([0, factor], key, 0))

    for bad in [LO - 1, HI + 1]:
        for field, value in [("key", bad), ("xs", [bad]), ("expected", bad)]:
            cases.write_text(json.dumps([{**dict(xs=[], key=0, expected=0), field: value}]))
            cli(*flags, expect="invalid_input")
    for extra in [("--infer-fold",), ("--infer-count", "[]"), ("--infer-scan", "[0]"),
                  ("--contract", "seeded-min"), ("--count-where", '[["==","key"]]')]:
        cli("--infer-fold", *extra, expect="invalid_input")
    assert set(root.iterdir()) == {cases}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
