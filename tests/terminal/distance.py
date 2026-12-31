"""Compare total deviation around a setpoint with travel between successive readings."""
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression
from overflow import HI, LO


def predictions(xs, key):
    """Use unbounded integer arithmetic and check only the final mathematical sum."""
    valid = len(xs) <= HI and LO <= key <= HI and all(LO <= x <= HI for x in xs)
    totals = {
        "sum-abs-deviation": sum(abs(x - key) for x in xs),
        "total-variation": sum(abs(x - prev) for x, prev in zip(xs, [key, *xs])),
    }
    return {name: total if valid and total <= HI else None for name, total in totals.items()}


def overflow(name, xs, key):
    """Locate the first failing C++ operation independently of the domain oracle."""
    total = 0
    for i, x in enumerate(xs):
        ref = xs[i - 1] if i and name == "total-variation" else key
        high, low = max(x, ref), min(x, ref)
        gap = high - low
        if gap > HI:
            return dict(index=i, accumulator=high, operator="-", operand=low,
                        exactResult=str(gap), prefix=xs[:i + 1])
        if total + gap > HI:
            return dict(index=i, accumulator=total, operator="+", operand=gap,
                        exactResult=str(total + gap), prefix=xs[:i + 1])
        total += gap
    return None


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
    infer = "--infer-distance"
    initial = cli("spec", infer)
    assert initial["decision"] == "ambiguous" and initial["considered"] == 2
    q = initial["question"]
    assert (q["xs"], q["key"], q["maxRemaining"]) == ([-2, 0], 1, 1)
    answers = predictions(q["xs"], q["key"])
    assert set(initial["candidates"]) == answers.keys() and "arguments" not in initial
    assert {a["expected"]: a["contracts"] for a in q["answers"]} == {
        answer: [name] for name, answer in answers.items()}
    for extra in [[infer], ["--infer-keyed"], ["--infer-window"], ["--contract", "total-variation"]]:
        cli("spec", infer, *extra, expect="invalid_input", code=1)
    draft = ["start", "--target", "motion", "--function", "total_variation", infer]
    assert cli(*draft, expect="ambiguous_contract", code=1)["question"] == q
    assert not list(root.iterdir())

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/distance"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "distance.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # From zero, repeating HI is safe only for travel. The pair [-1, HI-1] is
    # safe only for deviation. With [LO, 0] from -1 both fail at step two,
    # but travel fails on subtraction and deviation on addition.
    inputs = [(q["xs"], q["key"]), ([8, 2, 6, 11], 10), ([-1, -1, 0], -1), ([], -7),
              ([LO, -1], LO), ([HI], LO), ([LO], HI), ([HI, HI - 1], 0),
              ([HI, HI], 0), ([-1, HI - 1], 0), ([LO, 0], -1),
              ([1, -1, LO, HI], 0), ([HI, HI, HI], HI), ([0, -1, HI], 0)]
    for name in answers:
        rows = [dict(xs=xs, key=k, expected=predictions(xs, k)[name]) for xs, k in inputs]
        variation = name == "total-variation"
        role = "previous" if variation else "comparison"
        if variation:
            assert json.loads((project / cases.name).read_text()) == rows[:8]
        cases.write_text(json.dumps(rows[:1]))
        choice = cli("spec", infer, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples] and choice["keyRole"] == role
        triples = [dict(xs=xs, key=-1, expected=predictions(xs, -1)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        assert cli("spec", *choice["arguments"])["objective"] == choice["objective"]

        faults = {i: f for i, (xs, k) in enumerate(inputs) if (f := overflow(name, xs, k))}
        assert faults.keys() == {i for i, row in enumerate(rows) if row["expected"] is None}
        for i in [0, 4, 5, 6, 7, 8, 9, 10]:
            wrong = 0 if i in faults or i == 0 else None
            cases.write_text(json.dumps([dict(rows[i], expected=wrong)]))
            error = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            entry, = error["predictions"]
            assert error["index"] == 0 and entry["name"] == name
            assert entry["result"] == rows[i]["expected"] and entry.get("overflow") == faults.get(i)
        cases.write_text(json.dumps(rows))
        requests = [[infer, *examples], ["--infer-keyed", *examples], choice["arguments"]]
        for flags in requests:
            result = cli("spec", *flags)
            assert result["candidates"] == [name] and result["keyRole"] == role
            assert result["domain"] == choice["domain"] and result["objective"] == choice["objective"]
            assert result["exclusions"] == [dict(sample=i, overflow=f) for i, f in faults.items()]

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, infer, *examples, expect="generated")
        contract = start["contract"]
        roles = ["data", "length", "key"] if variation else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["keyRole"] == role and contract["examples"] == len(rows)
        for flags in requests:
            assert cli("generate", *target, *flags, expect="generated")["created"] == []
        folder = root / "verification" / fn
        spec = (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        proof_names = ["batches", "steady", "shift", "span", "safe", "boundedCall"]
        assert all(f"theorem Audit.{lemma}" in proof for lemma in proof_names)
        for i, row in enumerate(rows):
            assert (f"theorem Audit.sample{i} : ¬ allowed" in spec) == (row["expected"] is None)
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
        cli("check", *target, expect="checked")

    delta = cli("diff-query", "--before", "verification/sum_abs_deviation/Spec.lean",
                "--after", "verification/total_variation/Spec.lean", expect="query_changed", code=1)
    assert delta["domain"] == "incomparable" and delta["returnComparison"] == "different"
    for field in ["domainWitness", "reverseDomainWitness", "returnWitness"]:
        witness = delta[field]
        predicted = predictions(witness["xs"], witness["key"])
        assert predicted["sum-abs-deviation"] == witness["before"] != witness["after"] == predicted["total-variation"]
    assert delta["domainWitness"]["after"] is None and delta["reverseDomainWitness"]["before"] is None

    cli("start", "--target", "wrong", "--function", "total_variation",
        "--contract", "sum-abs-deviation", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "total_variation"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "motion.json", expect="packed")
    # Omitting the update measures each point against the same initial reading.
    original = source.read_text()
    assignment = "previous = p[i];"
    assert original.count(assignment) == 1
    edited = original.replace(assignment, "")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    assert result["origin"]["sample"] == 0 and result["origin"]["xs"] == q["xs"]
    assert result["witness"] == dict(xs=[-2, 0], key=1, expected=5, observed=4)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "motion.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    alias = "\nconstexpr auto lower_bound = total_variation;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
