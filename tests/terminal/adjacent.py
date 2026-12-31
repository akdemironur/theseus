"""Infer left or right pair positions, prove both layouts and refute a stricter check."""
from collections import defaultdict
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


OPS = {
    "adjacent-equal": (operator.eq, 0), "first-repeat": (operator.eq, 1),
    "adjacent-different": (operator.ne, 0), "first-change": (operator.ne, 1),
    "adjacent-rise": (operator.lt, 0), "descending-until": (operator.lt, 1),
    "adjacent-fall": (operator.gt, 0), "sorted-until": (operator.gt, 1),
    "adjacent-nondecrease": (operator.le, 0), "strictly-descending-until": (operator.le, 1),
    "adjacent-nonincrease": (operator.ge, 0), "strictly-sorted-until": (operator.ge, 1),
}


def predict(name, xs):
    op, offset = OPS[name]
    return next((i + offset for i, (x, y) in enumerate(zip(xs, xs[1:])) if op(x, y)), len(xs))


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    cases = root / "cases.json"
    interview = ["spec", "--infer-adjacent"]
    examples = ["--examples", cases.name]
    choices = {}

    # Walk each branch once. The first question leaves at most three possible
    # contracts per answer, and the second must separate every remaining tie.
    def visit(options, rows):
        if rows:
            cases.write_text(json.dumps(rows))
        data = cli(*interview, *(examples if rows else []), expect="suggestions")
        assert data["considered"] == 12 and sorted(data["candidates"]) == sorted(options)
        if len(options) == 1:
            name, = options
            assert data["decision"] == "unique"
            assert data["arguments"] == ["--contract", name, *examples]
            choices[name] = data, rows
            return
        assert len(rows) < 2 and data["decision"] == "ambiguous" and "arguments" not in data
        q = data["question"]
        assert "key" not in q and q["maxRemaining"] == (1 if rows else 3)
        groups = defaultdict(list)
        for name in options:
            groups[predict(name, q["xs"])].append(name)
        assert q["maxRemaining"] == max(map(len, groups.values()))
        assert sorted((a["expected"], sorted(a["contracts"])) for a in q["answers"]) == sorted(
            (n, sorted(names)) for n, names in groups.items())
        for n, names in groups.items():
            visit(names, [*rows, dict(xs=q["xs"], expected=n)])

    visit(OPS, [])
    assert choices.keys() == OPS.keys()
    cli(*interview, "--infer-transition", expect="invalid_input", code=1)
    for xs, wrong in [([], None), ([1], 0)]:
        cases.write_text(json.dumps([dict(xs=xs, expected=wrong)]))
        assert cli(*interview, *examples, expect="inconsistent", code=1)["index"] == 0

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "adjacent.cpp"
    original = (base / "examples/terminal/adjacent" / source.name).read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    lo, hi = -2**31, 2**31 - 1
    for name, roles in [("sorted-until", ["data", "length"]), ("adjacent-equal", ["length", "data"])]:
        choice, rows = choices[name]
        fn = name.replace("-", "_")
        rows += [dict(xs=xs, expected=predict(name, xs))
                 for xs in [[], [hi], [lo, lo], [lo, hi], [lo, hi, hi, lo]]]
        cases.write_text(json.dumps(rows))
        start = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
        contract = start["contract"]
        assert contract["name"] == name and contract["roles"] == roles and contract["slots"] == 3
        assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)
    proof = (root / "verification/sorted_until/Proof.lean").read_text()
    assert "theorem Audit.sortedPrefix" in proof and "theorem Audit.whole" in proof
    assert "theorem Audit.violation0" in proof
    assert "Audit.sortedPrefix" not in (root / "verification/adjacent_equal/Proof.lean").read_text()
    cases.unlink()
    cli("check", "--target", "adjacent_equal", expect="checked")

    # Equality is transitive, even though inequality is not.
    cases.write_text(json.dumps([dict(xs=[7, 7, -1], expected=2)]))
    constant = cli("start", "--target", "first_change", "--function", "first_change",
                   "--contract", "first-change", *examples, expect="generated")
    assert constant["contract"]["firstViolations"] == [
        dict(sample=0, index=2, previous=7, current=-1, lemma="Audit.violation0")]
    cli("check", "--target", "first_change", expect="checked")

    # A nondecreasing prefix can include equal neighbors. A strictly increasing one cannot.
    cli("start", "--target", "strict", "--function", "sorted_until",
        "--contract", "strictly-sorted-until", expect="generated")
    diff = cli("diff-query", "--before", "verification/sorted_until/Spec.lean",
               "--after", "verification/strict/Spec.lean", expect="query_changed", code=1)
    assert diff["domain"] == "same" and diff["returnComparison"] == "different"
    pair = diff["returnWitness"]
    assert pair["before"] == predict("sorted-until", pair["xs"]) > pair["after"]
    assert pair["after"] == predict("strictly-sorted-until", pair["xs"])
    failed = cli("check", "--target", "strict", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "sorted_until"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"
    condition = "p[i - 1] > p[i]"
    assert original.count(condition) == 1
    edited = original.replace(condition, "p[i - 1] >= p[i]")
    source.write_text(edited)
    changed = cli("check-change", *approved, "--from-boundaries", expect="refuted", code=1)
    assert changed["search"] == "boundaries" and changed["reviewedLock"] == digest != changed["lock"]
    assert changed["trust"]["replay"] == "empty-kernel"
    witness = changed["witness"]
    assert witness["expected"] == predict("sorted-until", witness["xs"]) > witness["observed"]
    assert witness["observed"] == predict("strictly-sorted-until", witness["xs"])
    alias = "\nconstexpr auto lower_bound = sorted_until;\n"
    check_regression(compiler, changed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
