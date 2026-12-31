"""Check a mixed interview against independent scan and signed-prefix oracles."""
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from infer_scan import FLAGS, INDICES, NAMES, RUNS, candidates, predict
from infer_sum import HI, LO, predict as sum_result


MODES = (*NAMES, *FLAGS, *INDICES, *RUNS[:2], "sum-where")


def answer(option, xs, key):
    return sum_result(option[1], xs, key) if option[0] == "sum-where" else predict(option, xs, key)


def exercise(root, exe):
    cases = root / "where examples.json"

    def cli(*args, expect="suggestions"):
        run = subprocess.run([exe, "spec", *args, "--json"], cwd=root, env=dict(os.environ, PATH=""),
                             text=True, capture_output=True, timeout=90)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert (run.returncode, data["status"]) == (int(expect != "suggestions"), expect), (
            args, str(data)[:1500])
        return data

    def interview(values, rows):
        args = ["--infer-where", json.dumps(values)]
        if rows:
            cases.write_text(json.dumps([dict(xs=xs, key=k, expected=n) for xs, k, n in rows]))
            args += ["--examples", cases.name]
        options = candidates(values, MODES)
        total = len(options)
        for i, (xs, k, expected) in enumerate(rows):
            results = [answer(s, xs, k) for s in options]
            options = [s for s, result in zip(options, results) if result == expected]
            if not options:
                error = cli(*args, expect="inconsistent")
                assert error["index"] == i and error["expected"] == expected
                assert set(error["possibleResults"]) == set(results)
                return error
        data = cli(*args)
        assert data["considered"] == total and len(data["scans"]) == len(options)
        assert {(s["name"], s["filter"]) for s in data["scans"]} == {
            (name, json.dumps(cs, separators=(",", ":"))) for name, cs in options}
        if len(options) == 1:
            assert data["decision"] == "unique"
            assert data["arguments"] == ["--" + options[0][0], data["scans"][0]["filter"], *args[2:]]
            explicit = cli(*data["arguments"])
            assert explicit["decision"] == "explicit"
            for field in ["objective", "domain"]:
                assert data[field] and data[field] == explicit[field]
            for row in data["suggestedExamples"]:
                assert row["expected"] == answer(options[0], row["xs"], row["key"])
        else:
            assert data["decision"] == "ambiguous" and "arguments" not in data
            q = data["question"]
            if q is not None:
                assert len(q["xs"]) <= 16 and all(LO <= x <= HI for x in [q["key"], *q["xs"]])
                groups = Counter(answer(s, q["xs"], q["key"]) for s in options)
                assert len(q["answers"]) == len(groups) > 1 and q["maxRemaining"] == max(groups.values())
                assert {g["expected"]: g["remaining"] for g in q["answers"]} == groups
                assert "int32Aliases" not in data
        return data

    for bad in ["[0,0]", "[2147483648]", "[0,1,2,3,4]", '["key"]']:
        cli("--infer-where", bad, expect="invalid_input")
    for flag in ["--infer-where", "--infer-scan", "--infer-index", "--infer-run", "--infer-sum"]:
        cli("--infer-where", "[]", flag, "[]", expect="invalid_input")
    cli("--infer-where", "[]", "--count-where", '[["==","key"]]', expect="invalid_input")
    widest = interview([0, 10, 50, 100], [])
    assert widest["considered"] == 5580 and widest["question"]
    interview([], [([], 0, None)])
    interview([], [([HI, 1, -1], HI, -2)])

    # The last two sums agree mathematically. Only one overflows before cancellation.
    for name, lower, rows in [
        ("longest-run-where", 0, []),
        ("last-index-where", 0, [([], 0, -1)]),
        ("sum-where", -2, [([HI, 1, -1], HI, None), ([HI, -1, 1], HI, HI)]),
    ]:
        target = (name, ((">=", lower), ("<=", "key")))
        for _ in range(16):
            choice = interview([lower], rows)
            if choice["decision"] == "unique":
                break
            q = choice["question"]
            assert q is not None, (name, rows, choice["scans"][:12])
            rows.append((q["xs"], q["key"], answer(target, q["xs"], q["key"])))
        assert choice["decision"] == "unique", (name, rows)
        assert choice["arguments"][:2] == ["--" + name, json.dumps(target[1], separators=(",", ":"))]

        if name == "sum-where":
            assert len(choice["exclusions"]) >= 1
            first = choice["exclusions"][0]
            assert first["sample"] == 0 and first["overflow"]["index"] == 1
            assert first["overflow"]["exactResult"] == "2147483648"

    # Including zero in a sum never changes a total or any intermediate bound.
    tied = interview([0], [([2], k, 2) for k in (1, 2, 3)] + [([-2], 0, 0)])
    assert tied["question"] is None and tied["int32Aliases"]["name"] == "sum-where"
    # A run of hits is a search for the first miss from the corresponding end.
    for run, search in [("prefix-where", "find-where"), ("suffix-where", "since-last-where")]:
        rows = [(xs, 2, predict((run, [("==", "key")]), xs, 2))
                for xs in [[], [1], [2], [3], [2, 2], [2, 1], [1, 2]]]
        tied = interview([], rows)
        assert {s["name"] for s in tied["scans"]} == {run, search}
        assert tied["question"] is None and tied["int32Aliases"]["name"] in {run, search}
        assert cli(*tied["int32Aliases"]["arguments"])["decision"] == "explicit"
    mixed = interview([], [([x], 2, 0) for x in (1, 2, 3)] + [([], 0, 0)])
    assert mixed["question"] is None and "int32Aliases" not in mixed
    assert set(root.iterdir()) == {cases}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
