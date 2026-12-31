"""Check the filtered-sum interview against an independent signed-prefix oracle."""
from collections import Counter
from itertools import combinations
import json
import operator
import os
from pathlib import Path
import subprocess
import sys
import tempfile


LO, HI = -2**31, 2**31 - 1
OPS = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
       "<=": operator.le, ">": operator.gt, ">=": operator.ge}


def predict(clauses, xs, key):
    total = 0
    for x in xs:
        if all(OPS[op](x, key if rhs == "key" else rhs) for op, rhs in clauses):
            total += x
            if not LO <= total <= HI:
                return None
    return total


def exercise(root, exe):
    cases = root / "sum examples.json"

    def cli(*args, expect="suggestions"):
        run = subprocess.run([exe, "spec", *args, "--json"], cwd=root, env=dict(os.environ, PATH=""),
                             text=True, capture_output=True, timeout=60)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert (run.returncode, data["status"]) == (int(expect != "suggestions"), expect), (
            args, str(data)[:1500])
        return data

    def interview(values, rows=()):
        args = ["--infer-sum", json.dumps(values)]
        if rows:
            cases.write_text(json.dumps([dict(xs=xs, key=k, expected=n) for xs, k, n in rows]))
            args += ["--examples", cases.name]
        terms = [(op, rhs) for rhs in [*values, "key"] for op in OPS]
        options = [cs for n in (1, 2) for cs in combinations(terms, n)]
        total = len(options)
        for i, (xs, key, expected) in enumerate(rows):
            options = [cs for cs in options if predict(cs, xs, key) == expected]
            if not options:
                error = cli(*args, expect="inconsistent")
                assert error["index"] == i and error["expected"] == expected
                return error
        result = cli(*args)
        assert result["family"] == "sum-where" and result["considered"] == total
        encoded = [json.dumps(cs, separators=(",", ":")) for cs in options]
        assert sorted(result["filters"]) == sorted(encoded)
        if len(options) == 1:
            assert result["decision"] == "unique" and result["sumWhere"] == encoded[0]
            assert result["arguments"] == ["--sum-where", encoded[0], *args[2:]]
            explicit = cli(*result["arguments"])
            assert explicit["decision"] == "explicit" and explicit["candidates"] == ["sum-where"]
            for field in ["objective", "domain"]:
                assert result[field] and result[field] == explicit[field]
            return result
        assert result["decision"] == "ambiguous" and "arguments" not in result
        q = result["question"]
        if q is not None:
            assert 1 <= len(q["xs"]) <= 16 and all(LO <= x <= HI for x in [q["key"], *q["xs"]])
            groups = Counter(predict(cs, q["xs"], q["key"]) for cs in options)
            assert len(q["answers"]) == len(groups) > 1 and q["maxRemaining"] == max(groups.values())
            assert {g["expected"]: g["remaining"] for g in q["answers"]} == groups
            assert "int32Aliases" not in result
        return result

    for bad in ["[", "[0,0]", "[0,1,2,3,4]", "[-2147483649]", "[2147483648]", '["key"]', "[true]"]:
        cli("--infer-sum", bad, expect="invalid_input")
    for extra in [("--infer-sum", "[]"), ("--infer-count", "[]"), ("--infer-scan", "[0]"),
                  ("--infer-fold",), ("--contract", "seeded-sum"), ("--sum-where", '[[">",0]]')]:
        cli("--infer-sum", "[0]", *extra, expect="invalid_input")
    for field, value in [("xs", [HI + 1]), ("key", LO - 1), ("expected", True), ("expected", HI + 1)]:
        cases.write_text(json.dumps([{**dict(xs=[], key=0, expected=0), field: value}]))
        cli("--infer-sum", "[]", "--examples", cases.name, expect="invalid_input")
    for impossible in [None, -1]:
        interview([], [([], 0, 0), ([0], -1, impossible)])
    interview([], [([HI, 1, -1], 0, None)])

    # With no source and just the constant 5, two answers identify the
    # inclusive band in the SDK adjustments example.
    dialogue = []
    for remaining in [78, 2]:
        choice = interview([5], dialogue)
        assert len(choice["filters"]) == remaining
        q = choice["question"]
        expected = predict([(">=", "key"), ("<=", 5)], q["xs"], q["key"])
        dialogue.append((q["xs"], q["key"], expected))
    assert interview([5], dialogue)["sumWhere"] == '[["<=",5],[">=","key"]]'

    largest = interview([LO, 0, 5, HI])
    assert largest["considered"] == 465 and largest["question"]
    q = interview([0, 5])["question"]
    answer = predict([(">=", "key"), ("<=", 5)], q["xs"], q["key"])
    refined = interview([0, 5], [(q["xs"], q["key"], answer)])
    assert len(refined["filters"]) == next(g["remaining"] for g in q["answers"] if g["expected"] == answer)

    # The negative and upper endpoints are inclusive. Order decides whether
    # the running sum dips below INT_MIN before cancellation.
    rows = [([-2], -2, -2), ([5], 4, 5), ([-2], -1, 0), ([6], 4, 0),
            ([LO, -1, 1], LO, None), ([LO, 1, -1], LO, LO)]
    assert interview([5], rows)["sumWhere"] == '[["<=",5],[">=","key"]]'

    # A zero hit contributes nothing. Matching every relation to the key
    # on a positive element rules out every key-dependent comparison.
    tied = interview([0], [([1], k, 1) for k in (0, 1, 2)] + [([-1], 0, 0), ([0], 0, 0)])
    assert tied["question"] is None and {'[[">",0]]', '[[">=",0]]'} <= set(tied["filters"])
    aliases = tied["int32Aliases"]
    assert aliases["filter"] in tied["filters"] and aliases["alternatives"] == len(tied["filters"]) - 1
    assert aliases["arguments"] == ["--sum-where", aliases["filter"], "--examples", cases.name]
    assert cli(*aliases["arguments"])["decision"] == "explicit"
    assert set(root.iterdir()) == {cases}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
