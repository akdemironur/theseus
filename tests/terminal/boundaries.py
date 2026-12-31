"""Check count-where probes and missing coverage against a small independent oracle."""
import itertools
import json
import operator
from pathlib import Path
import subprocess
import sys
import tempfile


OPS = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
       "<=": operator.le, ">": operator.gt, ">=": operator.ge}
MIN, MAX = -(2**31), 2**31 - 1
# The tests use only literals in [-2, 2] or the signed endpoints. Include
# two extra values on either side for strict comparisons between x and key.
DOMAIN = [MIN, MIN + 1, MIN + 2, *range(-4, 5), MAX - 2, MAX - 1, MAX]


def covers(clauses, x, key):
    operands = [key if rhs == "key" else rhs for _, rhs in clauses]
    failed = {i for i, (op, _) in enumerate(clauses) if not OPS[op](x, operands[i])}
    if not failed:
        yield "accepted"
    for i, rhs in enumerate(operands):
        if failed == {i}:
            yield "isolatedFailure", i
        if x == rhs and not (failed - {i}):
            yield "boundary", i


def check(clauses, result):
    rows, coverage = result["suggestedExamples"], result["coverage"]
    assert 0 < coverage["probed"] <= 68, coverage
    assert len(coverage["clauses"]) == len(clauses)
    indices = {"accepted": coverage["accepted"]}
    for i, clause in enumerate(coverage["clauses"]):
        assert clause["index"] == i
        for name in ("isolatedFailure", "boundary"):
            indices[name, i] = clause[name]

    seen, actual = set(), []
    for row in rows:
        assert set(row) == {"xs", "key", "expected"}
        x, = row["xs"]
        key = row["key"]
        assert all(type(n) is int and MIN <= n <= MAX for n in [x, key])
        assert (x, key) not in seen, rows
        seen.add((x, key))
        actual.append(set(covers(clauses, x, key)))
        assert type(row["expected"]) is int and row["expected"] == int("accepted" in actual[-1])

    possible = {label for x, key in itertools.product(DOMAIN, repeat=2)
                for label in covers(clauses, x, key)}
    for label, index in indices.items():
        assert (index is not None) == (label in possible), (clauses, label, coverage)
        if index is not None:
            assert type(index) is int and 0 <= index < len(rows)
            assert label in actual[index], (clauses, label, rows[index])


def exercise(root, exe):
    def suggest(clauses, *args):
        run = subprocess.run([exe, "spec", "--count-where", json.dumps(clauses), *args, "--json"],
                             cwd=root, capture_output=True, text=True, timeout=30)
        assert run.returncode == 0, (clauses, run.stdout, run.stderr)
        data = json.loads(run.stdout)
        assert data["status"] == "suggestions" and data["decision"] == "explicit"
        return data

    cases = [[(op, "key")] for op in OPS] + [
        [(">=", 0), ("<=", "key")],
        [(">=", -2), (">", -1), ("<=", 2)],  # redundant lower bound
        [("==", 1), ("!=", 1)],             # no accepted value
        [("<", "key"), (">=", "key")],
        [(">", -2), ("<", 2), ("!=", 0), ("<=", "key")],
        [("==", "key"), (">=", 0), ("<=", 0)],
        [("<", MIN)], [(">", MAX)],
        [(">=", MIN), ("<=", MAX)],
        [("==", MAX), ("<", "key")],
        [("==", MIN), (">", "key")],
    ]
    for clauses in cases:
        result = suggest(clauses)
        check(clauses, result)
        if len(clauses) == 4:
            rows = result["suggestedExamples"]
            (root / "cases.json").write_text(json.dumps(rows))
            again = suggest(clauses, "--examples", "cases.json")
            assert again["examples"] == len(rows) and again["suggestedExamples"] == rows
            assert again["coverage"] == result["coverage"]
    print(f"Checked singleton coverage for {len(cases)} predicates.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
