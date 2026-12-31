"""Infer order flags and refute a loop that skips the final pair."""
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


OPS = {"is-sorted": operator.le, "is-strictly-sorted": operator.lt,
       "is-descending": operator.ge, "is-strictly-descending": operator.gt,
       "is-constant": operator.eq, "no-adjacent-equal": operator.ne,
       "has-rise": operator.lt, "has-fall": operator.gt, "has-repeat": operator.eq,
       "has-change": operator.ne, "has-nondecrease": operator.le, "has-nonincrease": operator.ge}


def predict(name, xs):
    quantify = any if name.startswith("has-") else all
    return int(quantify(OPS[name](x, y) for x, y in zip(xs, xs[1:])))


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
    examples = ["--examples", cases.name]
    choices = {}

    def visit(options, rows):
        if rows:
            cases.write_text(json.dumps(rows))
        data = cli("spec", "--infer-order", *(examples if rows else []), expect="suggestions")
        assert data["considered"] == 12 and sorted(data["candidates"]) == sorted(options)
        if len(options) == 1:
            name, = options
            assert data["decision"] == "unique" and data["arguments"] == ["--contract", name, *examples]
            explicit = cli("spec", *data["arguments"], expect="suggestions")
            assert explicit["candidates"] == [name] and explicit["objective"] == data["objective"]
            choices[name] = data, rows
            return
        assert len(rows) < 4 and data["decision"] == "ambiguous" and "arguments" not in data
        q = data["question"]
        groups = {n: sorted(s for s in options if predict(s, q["xs"]) == n) for n in (0, 1)}
        assert "key" not in q and len(q["answers"]) == 2
        assert q["maxRemaining"] == max(map(len, groups.values())) == (len(options) + 1) // 2
        assert {a["expected"]: sorted(a["contracts"]) for a in q["answers"]} == groups
        for n, names in groups.items():
            visit(names, [*rows, dict(xs=q["xs"], expected=n)])

    visit(OPS, [])
    assert choices.keys() == OPS.keys()
    # Inconsistent examples can identify the exact pair before any import.
    bad = dict(xs=[2, 2, 1, -1], expected=1)
    cases.write_text(json.dumps([bad]))
    mistake = cli("spec", "--contract", "is-sorted", *examples, expect="inconsistent", code=1)
    pair = dict(index=2, previous=2, current=1)
    assert mistake["predictions"] == [dict(name="is-sorted", result=0, firstViolation=pair)]
    cases.write_text(json.dumps([dict(xs=[], expected=1), dict(xs=[0, 0], expected=1),
                                 dict(xs=[0, 1], expected=1), bad]))
    mistake = cli("spec", "--infer-order", *examples, expect="inconsistent", code=1)
    assert mistake["index"] == 3
    assert mistake["predictions"] == [dict(name="is-sorted", expected=0, firstViolation=pair)]

    # Sortedness and the first-inversion endpoint should explain the same pair.
    # Two inversions in one slice exercise the first-hit guarantee.
    inputs = [[], [4], [1, 1], [2, 2, 1, -1], [-1, -2], [1, 2]]
    violations = [
        dict(sample=3, index=2, previous=2, current=1, lemma="Audit.violation3"),
        dict(sample=4, index=1, previous=-1, current=-2, lemma="Audit.violation4"),
    ]
    cases.write_text(json.dumps([dict(xs=xs, expected=predict("is-sorted", xs)) for xs in inputs]))
    choice = cli("spec", "--infer-order", *examples, expect="suggestions")
    assert choice["candidates"] == ["is-sorted"] and choice["firstViolations"] == violations
    cases.write_text(json.dumps([dict(xs=xs, expected=next(
        (i for i in range(1, len(xs)) if xs[i-1] > xs[i]), len(xs))) for xs in inputs]))
    prefix = cli("spec", "--contract", "sorted-until", *examples, expect="suggestions")
    assert prefix["firstViolations"] == violations
    assert "firstViolations" not in cli("spec", "--contract", "no-adjacent-equal", expect="suggestions")

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "order.cpp"
    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    original = (base / "examples/terminal/adjacent/adjacent.cpp").read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    for name in ("is-sorted", "has-repeat"):
        choice, rows = choices[name]
        if name == "is-sorted":
            rows = [dict(xs=xs, expected=predict(name, xs)) for xs in inputs]
        fn = name.replace("-", "_")
        if name == "has-repeat":
            rows += [dict(xs=xs, expected=predict(name, xs)) for xs in [[], [-1], [1, 1, 0], [-1, 0, -1]]]
        cases.write_text(json.dumps(rows))
        start = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
        if name == "is-sorted":
            assert start["contract"]["firstViolations"] == violations
        assert start["contract"]["objective"] == choice["objective"] and start["contract"]["slots"] == 3
    cases.unlink()
    sorted_proof = (root / "verification/is_sorted/Proof.lean").read_text()
    assert all("theorem " + v["lemma"] in sorted_proof for v in violations)
    assert "theorem Audit.accepted" in sorted_proof
    assert "theorem Audit.checkOrder" in sorted_proof and "xs.Pairwise (· ≤ ·)" in sorted_proof
    assert "Audit.checkOrder" not in (root / "verification/has_repeat/Proof.lean").read_text()
    cli("check", "--target", "has_repeat", expect="checked")
    target = ["--target", "is_sorted"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"

    archive, bundle = root / "order.json", root / "refuted"
    cli("pack-query", *approved, "--out", archive, expect="packed")

    # A stride of two skips the only inversion in [1, 1, 0].
    guard = "int is_sorted(const int *p, int n) {\n    for (int i = 1; i < n; ++i)"
    assert original.count(guard) == 1
    source.write_text(original.replace(guard, guard.replace("++i", "i += 2")))
    cli("start", "--target", "skip", "--function", "is_sorted", "--contract", "is-sorted", expect="generated")
    failed = cli("check", "--target", "skip", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    edited = original.replace(guard, guard.replace("i < n", "i < n - 1"))
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-boundaries", "--out", bundle, expect="refuted", code=1)
    assert result["search"] == "boundaries" and result["reviewedLock"] == digest != result["lock"]
    assert result["trust"]["replay"] == "empty-kernel"
    witness = result["witness"]
    x, y = witness["xs"]
    assert x > y and witness["expected"] == 0 and witness["observed"] == 1
    assert result["firstViolation"] == dict(index=1, previous=x, current=y)
    assert "with key" not in result["message"]
    source.rename(root / "moved.cpp")
    replay = cli("replay-query", "--from-query", archive, "--expect-lock", digest, "--bundle", bundle,
                 "--expect-bundle-lock", result["lock"], expect="refuted", code=1)
    assert replay["scope"] == "archived-model" and replay["trust"]["replay"] == "empty-kernel"
    for field in ["firstViolation", "witness", "regression_cpp", "reviewedLock", "lock"]:
        assert result[field] == replay[field]
    assert "with key" not in replay["message"]
    alias = "\nconstexpr auto lower_bound = is_sorted;\n"
    check_regression(compiler, result["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
