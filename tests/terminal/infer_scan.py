"""Cross-check the scan interview without a project, source or compiler."""
from collections import Counter
from itertools import combinations, groupby, product
import json
import operator
from pathlib import Path
import subprocess
import sys
import tempfile


NAMES = ("count-where", "find-where", "since-last-where", "last-end-where", "longest-run-where")
FLAGS = ("any-where", "all-where")
SEARCHES = ("find-where", "index-where")
INDICES = ("index-where", "last-index-where")
RUNS = ("prefix-where", "suffix-where", "longest-run-where", "count-where")
OPS = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
       "<=": operator.le, ">": operator.gt, ">=": operator.ge}
RANGE = '[[">=",0],["<=","key"]]'


def candidates(values, names):
    terms = [(op, rhs) for rhs in [*values, "key"] for op in OPS]
    return [(name, clauses) for name in names for n in (1, 2) for clauses in combinations(terms, n)]


def predict(scan, xs, key):
    name, clauses = scan
    hits = [i for i, x in enumerate(xs)
            if all(OPS[op](x, key if rhs == "key" else rhs) for op, rhs in clauses)]
    end = hits[-1] + 1 if hits else 0
    return {"index-where": hits[0] if hits else -1,
            "last-index-where": hits[-1] if hits else -1,
            "prefix-where": next((i for i in range(len(xs)) if i not in hits), len(xs)),
            "suffix-where": next((i for i in range(len(xs)) if len(xs)-1-i not in hits), len(xs)),
            "any-where": int(bool(hits)), "all-where": int(len(hits) == len(xs)),
            "count-where": len(hits), "find-where": hits[0] if hits else len(xs),
            "since-last-where": len(xs) - end, "last-end-where": end,
            "longest-run-where": max((len(list(g)) for hit, g in groupby(
                i in hits for i in range(len(xs))) if hit), default=0)}[name]


def exercise(root, exe):
    cases = root / "examples.json"

    def cli(*args, expect="suggestions"):
        run = subprocess.run([exe, "spec", *args, "--json"], cwd=root, text=True,
                             capture_output=True, timeout=60)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert (run.returncode, data["status"]) == (int(expect != "suggestions"), expect), (
            args, str(data)[:1500])
        return data

    def interview(values, rows=(), *, family="scan"):
        args = ["--infer-" + family, json.dumps(values)]
        if rows:
            cases.write_text(json.dumps([dict(xs=xs, key=k, expected=n) for xs, k, n in rows]))
            args += ["--examples", cases.name]
        families = {"scan": NAMES, "flag": FLAGS, "search": SEARCHES, "index": INDICES, "run": RUNS}
        options = candidates(values, families[family])
        total = len(options)
        for i, (xs, key, expected) in enumerate(rows):
            results = [predict(scan, xs, key) for scan in options]
            options = [s for s, value in zip(options, results) if value == expected]
            if not options:
                error = cli(*args, expect="inconsistent")
                assert error["index"] == i and error["expected"] == expected
                assert sorted(error["possibleResults"]) == sorted(set(results))
                return error
        data = cli(*args)
        assert data["considered"] == total and len(data["scans"]) == len(options)
        assert {(s["name"], s["filter"]) for s in data["scans"]} == {
            (name, json.dumps(clauses, separators=(",", ":"))) for name, clauses in options}
        if len(options) == 1:
            assert data["decision"] == "unique"
            assert data["arguments"] == ["--" + options[0][0], data["scans"][0]["filter"], *args[2:]]
            explicit = cli(*data["arguments"])
            assert explicit["decision"] == "explicit" and explicit["objective"] == data["objective"]
        else:
            assert data["decision"] == "ambiguous" and "arguments" not in data
            q = data["question"]
            if q:
                assert all(-2**31 <= x < 2**31 for x in [*q["xs"], q["key"]])
                groups = Counter(predict(s, q["xs"], q["key"]) for s in options)
                assert len(groups) > 1 and q["maxRemaining"] == max(groups.values())
                assert sorted((g["expected"], g["remaining"]) for g in q["answers"]) == sorted(groups.items())
        return data

    for bad in ["[0,0]", "[2147483648]", "[0,1,2,3,4]", '["key"]']:
        cli("--infer-scan", bad, expect="invalid_input")
        cli("--infer-flag", bad, expect="invalid_input")
        cli("--infer-search", bad, expect="invalid_input")
        cli("--infer-index", bad, expect="invalid_input")
        cli("--infer-run", bad, expect="invalid_input")
    for flag, value in [("--infer-count", "[]"), ("--infer-scan", "[]"), ("--find-where", RANGE)]:
        cli("--infer-scan", "[0]", flag, value, expect="invalid_input")
    for flag in ["--infer-count", "--infer-flag", "--infer-scan", "--any-where", "--all-where"]:
        cli("--infer-flag", "[]", flag, RANGE if flag.endswith("where") else "[]", expect="invalid_input")

    # A single empty input divides the candidate set exactly in half, even
    # at the maximum size. A count and a flag diverge on repeated hits.
    flag_start = interview([-2**31, -1, 1, 2**31 - 1], family="flag")
    assert flag_start["considered"] == 930
    assert flag_start["question"]["xs"] == [] and flag_start["question"]["maxRemaining"] == 465
    for bad in (None, 2):
        interview([0], [([1, 1], 1, bad)], family="flag")
    thresholds = [([], 0), ([-1], 1), ([0], 1), ([1], 0), ([1], 1), ([0, 0], 1), ([0, -1], 1)]
    for name in FLAGS:
        scan = (name, [(">=", 0), ("<=", "key")])
        rows = [(xs, k, predict(scan, xs, k)) for xs, k in thresholds]
        pending = interview([0], rows[1:5], family="flag")
        assert pending["question"]["xs"] == []
        result = interview([0], rows, family="flag")
        assert result["scans"] == [dict(name=name, filter=RANGE)]
        assert result["arguments"] == ["--" + name, RANGE, "--examples", cases.name]
        samples = result["suggestedExamples"]
        assert any(not row["xs"] for row in samples)
        assert any(len(row["xs"]) == 2 and row["xs"][0] == row["xs"][1] for row in samples)
        assert all(predict(scan, row["xs"], row["key"]) == row["expected"] for row in samples)

    # Answer the CLI's own questions from the caller's requirement. Each
    # step is independently checked against the complete Python candidate set.
    dialogue, sizes = [], []
    for _ in range(7):
        result = interview([5], dialogue, family="flag")
        sizes.append(len(result["scans"]))
        if result["decision"] == "unique":
            break
        q = result["question"]
        xs, key = q["xs"], q["key"]
        dialogue.append((xs, key, int(all(key <= x <= 5 for x in xs))))
    assert sizes == [156, 78, 21, 10, 4, 2, 1]
    assert result["arguments"] == ["--all-where", '[["<=",5],[">=","key"]]', "--examples", cases.name]

    for flag in ("--infer-scan", "--infer-search", "--infer-flag", "--infer-sum", "--index-where"):
        cli("--infer-search", "[]", flag, RANGE if flag.endswith("where") else "[]", expect="invalid_input")
    widest = interview([-2**31, -1, 1, 2**31 - 1], family="search")
    assert widest["considered"] == 930
    for invalid in (None, -2, 2):
        interview([0], [([1], 1, invalid)], family="search")

    # Same first-hit condition, different result on exhaustion. For each
    # API follow the probes using only the intended behavior as the oracle.
    for mode in SEARCHES:
        dialogue = []
        scan = (mode, [(">=", 0), ("<=", "key")])
        for _ in range(9):
            result = interview([0], dialogue, family="search")
            if result["decision"] == "unique":
                break
            q = result["question"]
            xs, key = q["xs"], q["key"]
            dialogue.append((xs, key, predict(scan, xs, key)))
        assert result["arguments"] == ["--" + mode, RANGE, "--examples", cases.name]
        assert all(predict(scan, row["xs"], row["key"]) == row["expected"]
                   for row in result["suggestedExamples"])
        assert any(not row["xs"] for row in result["suggestedExamples"])

    # Empty input alone distinguishes the two encodings of a tautology.
    hits = [([x], 0, 0) for x in (-2**31, 0, 1)]
    pending = interview([-2**31], hits, family="search")
    assert pending["question"]["xs"] == []
    chosen = interview([-2**31], hits + [([], 0, -1)], family="search")
    assert {r["name"] for r in chosen["scans"]} == {"index-where"}

    # An index may refer to the first or last valid reading. Repeated hits
    # can separate the two even when the filter permits only x == key.
    for flag in ("--infer-search", "--infer-index", "--last-index-where", "--index-where"):
        cli("--infer-index", "[]", flag, RANGE if flag.endswith("where") else "[]", expect="invalid_input")
    for invalid in (None, -2, 1):
        interview([], [([0], 0, invalid)], family="index")
    equal_rows = [([x], 0, 0 if x == 0 else -1) for x in (-1, 0, 1)]
    tie = interview([], equal_rows, family="index")
    q = tie["question"]
    assert q["xs"] == [q["key"]] * 2
    assert {a["expected"] for a in q["answers"]} == {0, 1}
    for i, mode in enumerate(INDICES):
        alias = interview([], equal_rows + [(q["xs"], q["key"], i)], family="index")
        assert alias["question"] is None and alias["int32Aliases"]["name"] == mode
        dialogue = []
        scan = (mode, [(">=", 0), ("<=", "key")])
        for _ in range(9):
            choice = interview([0], dialogue, family="index")
            if choice["decision"] == "unique":
                break
            question = choice["question"]
            xs, key = question["xs"], question["key"]
            dialogue.append((xs, key, predict(scan, xs, key)))
        assert choice["arguments"] == ["--" + mode, RANGE, "--examples", cases.name]
        assert all(predict(scan, row["xs"], row["key"]) == row["expected"]
                   for row in choice["suggestedExamples"])

    # Even a complete description of singletons cannot say which run
    # is wanted. The five-element probe splits all four remaining modes.
    for flag in ("--infer-scan", "--infer-run", "--prefix-where", "--suffix-where"):
        cli("--infer-run", "[0]", flag, RANGE if flag.endswith("where") else "[]", expect="invalid_input")
    singles = [([x], k, int(0 <= x <= k)) for x, k in [(-1, 1), (0, 0), (1, 0), (1, 1), (0, 1)]]
    tie = interview([0], singles, family="run")
    assert len(tie["scans"]) == 4
    q = tie["question"]
    assert q["maxRemaining"] == 1 and len(q["xs"]) == 5
    assert {g["expected"] for g in q["answers"]} == {0, 1, 2, 3}
    for mode in RUNS:
        scan = (mode, [(">=", 0), ("<=", "key")])
        answer = predict(scan, q["xs"], q["key"])
        choice = interview([0], singles + [(q["xs"], q["key"], answer)], family="run")
        assert choice["arguments"] == ["--" + mode, RANGE, "--examples", cases.name]
        assert all(predict(scan, r["xs"], r["key"]) == r["expected"] for r in choice["suggestedExamples"])
    for impossible in (2, None):
        interview([0], [([0], 0, impossible)], family="run")

    initial = interview([-2**31, -1, 1, 2**31 - 1])
    assert initial["considered"] == 2325 and initial["question"]
    interview([-2**31, 2**31 - 1], [([-2**31, 2**31 - 1], 2**31 - 1, 1)])
    for impossible in (None, 3):
        interview([0], [([], 0, 0), ([-2**31, 2**31 - 1], 0, impossible)])

    # These four calls suffice for any of the five scans over 0 <= x <= key.
    calls = [([-1, 0], 1, (1, 1, 0, 2, 1)), ([1, -1], 1, (1, 0, 1, 1, 1)),
             ([1, -1], 0, (0, 2, 2, 0, 0)), ([1, -1, 1], 1, (2, 0, 0, 3, 1))]
    for i, name in enumerate(NAMES):
        result = interview([0, 42], [(xs, k, answers[i]) for xs, k, answers in calls])
        assert result["scans"] == [dict(name=name, filter=RANGE)]

    # Singletons pin the filter but cannot distinguish first from since-last,
    # or count from last-end and longest. Try every answer to a separating question.
    for invert in (False, True):
        rows = [([x], k, int((0 <= x <= k) != invert))
                for x, k in [(-1, 1), (0, 0), (0, -1), (1, 1), (0, 1)]]
        q = interview([0], rows)["question"]
        assert len(q["xs"]) == (2 if invert else 3) and q["maxRemaining"] == 1
        for answer in q["answers"]:
            refined = interview([0], [*rows, (q["xs"], q["key"], answer["expected"])])
            assert refined["decision"] == "unique"

    # Equivalent spellings of equality remain distinct even after fixing the scan.
    tied = interview([], [([-1], 0, 0), ([0], 0, 1), ([1], 0, 0), ([0, 1], 0, 1), ([1, 0], 0, 1),
                          ([0, 1, 0], 0, 2)])
    assert tied["decision"] == "ambiguous" and tied["question"] is None
    assert {s["name"] for s in tied["scans"]} == {"count-where"}
    equal = '[["==","key"]]'
    for name in NAMES:
        scan = (name, [("==", "key")])
        rows = [(xs, 0, predict(scan, xs, 0)) for xs in product([-1, 0, 1], repeat=3)]
        result = interview([], rows)
        aliases = result["int32Aliases"]
        assert aliases["name"] == name and aliases["filter"] == equal
        assert aliases["alternatives"] == len(result["scans"]) - 1 > 0
        assert aliases["arguments"] == ["--" + name, equal, "--examples", cases.name]
        assert cli(*aliases["arguments"])["decision"] == "explicit"

    # Several operations return zero when the predicate is impossible.
    # Same-operation coverage cannot justify an alias across operations.
    mixed = interview([], [([x], 0, 0) for x in (-1, 0, 1)])
    assert mixed["question"] is None and "int32Aliases" not in mixed
    assert len({s["name"] for s in mixed["scans"]}) > 1
    assert set(root.iterdir()) == {cases}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        exercise(Path(root).resolve(), Path(sys.argv[1]).resolve(strict=True))
