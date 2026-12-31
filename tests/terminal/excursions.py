"""Distinguish ordered rises and drops from extrema of running balances."""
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
    """Compare every pair in chronological order, including each reading with itself."""
    readings = [key, *xs]
    changes = [later - earlier for i, earlier in enumerate(readings) for later in readings[i:]]
    rise, drop = max(changes), -min(changes)
    return {"max-rise": rise if rise <= HI else None, "max-drop": drop if drop <= HI else None}


def check_pair(row, pair, name):
    readings = [row["key"], *row["xs"]]
    start, end = pair["start"], pair["endInclusive"]
    assert 0 <= start <= end < len(readings)
    earlier, later = readings[start], readings[end]
    assert (pair["earlier"], pair["later"]) == (earlier, later)
    gap = later - earlier if name == "max-rise" else earlier - later
    assert pair["difference"] == gap
    if row["expected"] is None:
        assert gap > HI and pair["role"] == "overflow"
        assert predictions(row["xs"][:end - 1], row["key"])[name] is not None
    else:
        assert gap == row["expected"] and pair["role"] == "optimum"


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
    infer = "--infer-excursion"
    initial = cli("spec", infer)
    assert initial["decision"] == "ambiguous" and initial["considered"] == 4
    q = initial["question"]
    assert (q["xs"], q["key"], q["maxRemaining"]) == ([2], -1, 1)
    answers = {**predictions(q["xs"], q["key"]), "balance-min": -1, "balance-max": 1}
    assert set(initial["candidates"]) == answers.keys() and "arguments" not in initial
    assert {a["expected"]: a["contracts"] for a in q["answers"]} == {
        answer: [name] for name, answer in answers.items()}
    for extra in [[infer], ["--infer-balance"], ["--infer-keyed"], ["--contract", "max-rise"]]:
        cli("spec", infer, *extra, expect="invalid_input", code=1)
    draft = ["start", "--target", "gain", "--function", "max_rise", infer]
    assert cli(*draft, expect="ambiguous_contract", code=1)["question"] == q
    assert not list(root.iterdir())

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/excursions"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "excursions.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # The first two extremes are safe in opposite directions. A jump to a
    # new record skips subtraction, even when the difference is below INT_MIN.
    # A later pair can still exceed INT_MAX when every adjacent step fits.
    inputs = [([8, 2, 6, 11], 10), ([], -7), ([LO], HI), ([HI], LO),
              ([LO, -1], HI), ([HI, 0], LO), ([LO, -1, 0], LO), ([0, -1, LO], 0),
              ([0, 0], 0), ([11, 8, 7, 2, 3], 5), ([LO, HI, LO], 0)]
    for name, answer in answers.items():
        rows = [dict(xs=q["xs"], key=q["key"], expected=answer)]
        cases.write_text(json.dumps(rows))
        choice = cli("spec", infer, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples]
        if name.startswith("balance-"):
            assert choice["keyRole"] == "seed"
            continue
        assert choice["keyRole"] == "previous"
        triples = [dict(xs=xs, key=0, expected=predictions(xs, 0)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        assert cli("spec", *choice["arguments"])["objective"] == choice["objective"]
        rows += [dict(xs=xs, key=k, expected=predictions(xs, k)[name]) for xs, k in inputs]
        if name == "max-rise":
            assert json.loads((project / cases.name).read_text()) == rows[:6]
        for i in range(3, 9):
            wrong = HI if rows[i]["expected"] is None else None
            cases.write_text(json.dumps([{**rows[i], "expected": wrong}]))
            error = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            assert error["index"] == 0 and error["predictions"][0]["name"] == name
            check_pair(rows[i], error["predictions"][0]["orderedPair"], name)
        cases.write_text(json.dumps(rows))
        for result in [cli("spec", infer, *examples), cli("spec", *choice["arguments"])]:
            assert result["domain"] == choice["domain"] and result["objective"] == choice["objective"]
            faults = {v["sample"]: v["overflow"] for v in result["exclusions"]}
            assert faults.keys() == {i for i, row in enumerate(rows) if row["expected"] is None}
            assert len(result["orderedPairs"]) == len(rows)
            for i, pair in enumerate(result["orderedPairs"]):
                assert pair["sample"] == i and pair["lemma"] == f"Audit.orderedPair{i}"
                check_pair(rows[i], pair, name)
                if i in faults:
                    fault = faults[i]
                    assert fault["index"] + 1 == pair["endInclusive"]
                    assert fault["operator"] == "-" and int(fault["exactResult"]) == pair["difference"]
                    assert fault["accumulator"] - fault["operand"] == pair["difference"]

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, infer, *examples, expect="generated")
        contract = start["contract"]
        roles = ["data", "length", "key"] if name == "max-rise" else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["orderedPairs"] == result["orderedPairs"]
        assert contract["keyRole"] == "previous" and contract["examples"] == len(rows)
        for flags in [[infer, *examples], ["--infer-keyed", *examples], choice["arguments"]]:
            assert cli("generate", *target, *flags, expect="generated")["created"] == []
        folder = root / "verification" / fn
        spec = (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        assert all(f"theorem Audit.{lemma}" in proof for lemma in ["attained", "optimal", "safe"])
        for i, row in enumerate(rows):
            assert (f"theorem Audit.sample{i} : ¬ allowed" in spec) == (row["expected"] is None)
            assert f"theorem Audit.orderedPair{i} " in proof
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
        # Exercise the API a downstream agent uses, including distinct reasons
        # to reject a call. The deltas are mathematical integers. Only the
        # reconstructed readings and the answer must fit the C++ ABI.
        best = 9 if name == "max-rise" else 8
        invalid = 2147483648 if name == "max-rise" else -2147483648
        initial = -1 if name == "max-rise" else 0
        with (folder / "Proof.lean").open("a") as stream:
            stream.write(f"""
open App

example : ReturnsOn [8,2,6,11] 10 {best} := by
  have call := Audit.changeCall [-2,-6,4,5] 10 (by decide) (by decide) (by decide)
  rw [show Audit.bestChange [-2,-6,4,5] = {best} by decide] at call
  simpa only [List.scanl_cons, List.scanl_nil, List.tail_cons, Int.reduceAdd] using call

example : objective [5,-1,3,8] 7 = objective [8,2,6,11] 10 := by
  simpa only [List.map_cons, List.map_nil, Int.reduceAdd] using
    Audit.shifted [8,2,6,11] 10 (-3)

example : ¬ allowed [2147483648] 2147483647 := by
  apply mt (Audit.changeDomain [1] 2147483647).mp
  decide

example : ¬ allowed [{invalid + initial}] ({initial}) := by
  apply mt (Audit.changeDomain [{invalid}] ({initial})).mp
  decide
""")
        cli("check", *target, expect="checked")
        (folder / "Proof.lean").write_text(proof)

    delta = cli("diff-query", "--before", root / "verification/max_rise/Spec.lean",
                "--after", root / "verification/max_drop/Spec.lean", expect="query_changed", code=1)
    assert delta["domain"] == "incomparable" and delta["returnComparison"] == "different"
    for field in ["domainWitness", "reverseDomainWitness", "returnWitness"]:
        witness = delta[field]
        expected = predictions(witness["xs"], witness["key"])
        assert expected["max-rise"] == witness["before"] != witness["after"] == expected["max-drop"]

    cli("start", "--target", "wrong", "--function", "max_rise", "--contract", "max-drop",
        expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "max_rise"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "rise.json", expect="packed")
    # Forgetting the low after a gain loses a better pair later in the series.
    original = source.read_text()
    assignment = "best = p[i] - low;"
    assert original.count(assignment) == 1
    edited = original.replace(assignment, "{ best = p[i] - low; low = p[i]; }")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    assert result["origin"]["sample"] == 1 and result["origin"]["xs"] == [8, 2, 6, 11]
    assert result["witness"] == dict(xs=[2, 6, 11], key=10, expected=9, observed=5)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "rise.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    assert result["orderedPair"] == replayed["orderedPair"] == dict(
        start=1, endInclusive=3, earlier=2, later=11, difference=9, role="optimum")
    alias = "\nconstexpr auto lower_bound = max_rise;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
