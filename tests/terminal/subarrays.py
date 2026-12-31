"""Prove four contiguous sum policies and replay an incorrect restart."""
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


def predictions(xs):
    """Enumerate all nonempty intervals independently of the linear scan.

    An overflowing maximum suffix is itself a contiguous sum. Conversely,
    if any interval exceeds INT_MAX, the best suffix at its end also does.
    The minimum case is symmetric. Opposite-sign overflow cannot occur
    because each suffix competes with its last element on its own.
    """
    sums = [sum(xs[i:j]) for j in range(1, len(xs) + 1) for i in range(j)]
    answers = {}
    for name, op in [("subarray-min", min), ("subarray-max", max)]:
        value = op(sums, default=0)
        safe = LO <= value <= HI
        answers[name] = op(0, value) if safe else None
        answers[name + "-nonempty"] = value if xs and safe else None
    return answers


def check_interval(name, xs, interval):
    start, end = interval["start"], interval["endExclusive"]
    assert 0 <= start <= end <= len(xs)
    if name.endswith("-nonempty"):
        assert start < end
    assert list(xs[start:end]) == interval["values"] and sum(xs[start:end]) == interval["sum"]
    result = predictions(xs)[name]
    if result is None:
        assert interval["role"] == "overflow"
        assert (interval["sum"] > HI if "-max" in name else interval["sum"] < LO)
        assert predictions(xs[:end - 1])[name] is not None
    else:
        assert interval["role"] == "optimum" and interval["sum"] == result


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
    interview = ["spec", "--infer-subarray"]
    initial = cli(*interview)
    assert initial["decision"] == "ambiguous" and initial["considered"] == 4
    assert set(initial["candidates"]) == predictions([]).keys() and "arguments" not in initial
    q = initial["question"]
    assert q["xs"] == [-3, -1] and "key" not in q and q["maxRemaining"] == 2
    assert {a["expected"]: set(a["contracts"]) for a in q["answers"]} == {
        0: {"subarray-max"}, -1: {"subarray-max-nonempty"},
        -4: {"subarray-min", "subarray-min-nonempty"}}
    for extra in [["--infer-slice"], ["--infer-subarray"], ["--contract", "subarray-min"]]:
        cli(*interview, *extra, expect="invalid_input", code=1)
    draft = ["start", "--target", "gain", "--function", "subarray_max", "--infer-subarray"]
    ambiguous = cli(*draft, expect="ambiguous_contract", code=1)
    assert ambiguous["question"] == q and not list(root.iterdir())

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/subarrays"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "subarrays.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # Cancellation restores the total in rows 5 and 6. In the last two
    # rows even the running prefix totals fit, but a suffix overflows.
    inputs = [q["xs"], [1], [-2, 3, 4, -8], [4, -1, 3], [], [HI, 1, -1], [LO, -1, 1],
              [HI], [LO], [LO, HI], [HI, LO], [0, 0], [-4, 1, -3], [LO, HI, 1], [HI, LO, -1]]
    for name in predictions([]):
        rows = [dict(xs=xs, expected=predictions(xs)[name]) for xs in inputs]
        cases.write_text(json.dumps(rows[:1]))
        choice = cli(*interview, *examples)
        if name.startswith("subarray-min"):
            assert choice["decision"] == "ambiguous" and "arguments" not in choice
            assert choice["question"]["xs"] == [1] and choice["question"]["maxRemaining"] == 1
            cases.write_text(json.dumps(rows[:2]))
            choice = cli(*interview, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples]
        if name == "subarray-max":
            assert json.loads((project / cases.name).read_text()) == rows[:7]
        triples = [dict(xs=xs, expected=predictions(xs)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        compared = cli("spec", *choice["arguments"])
        assert compared["objective"] == choice["objective"]
        assert len(compared["sumIntervals"]) == len(triples)
        for example, interval in zip(triples, compared["sumIntervals"]):
            check_interval(name, example["xs"], interval)
        for i in [4, 5, 6, 13, 14]:
            wrong = 0 if rows[i]["expected"] is None else None
            cases.write_text(json.dumps([{**rows[i], "expected": wrong}]))
            failed = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            prediction = failed["predictions"][0]
            assert failed["index"] == 0 and prediction["result"] == rows[i]["expected"]
            if i == 4 and name.endswith("-nonempty"):
                assert "sumInterval" not in prediction
            else:
                check_interval(name, inputs[i], prediction["sumInterval"])

        cases.write_text(json.dumps(rows))
        if name.startswith("subarray-max"):
            edge, step, indices = HI, 1, [5, 13]
        else:
            edge, step, indices = LO, -1, [6, 14]
        for result in [cli(*interview, *examples), cli("spec", *choice["arguments"])]:
            assert result["domain"] == choice["domain"] and result["objective"] == choice["objective"]
            assert result["exclusions"] == [
                dict(sample=i, overflow=dict(index=j, accumulator=edge, operand=step, operator="+",
                                             exactResult=str(edge + step), prefix=inputs[i][:j + 1]))
                for j, i in enumerate(indices, start=1)]

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, "--infer-subarray", *examples, expect="generated")
        contract = start["contract"]
        pointer_first = name in ["subarray-max", "subarray-min-nonempty"]
        roles = ["data", "length"] if pointer_first else ["length", "data"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
        assert contract["sumIntervals"] == result["sumIntervals"]
        assert [v["sample"] for v in contract["sumIntervals"]] == [
            i for i, xs in enumerate(inputs) if xs or not name.endswith("-nonempty")]
        for flag in ["--infer-subarray", "--infer-slice"]:
            assert cli("generate", *target, flag, *examples, expect="generated")["created"] == []
        folder = root / "verification" / fn
        proof = (folder / "Proof.lean").read_text()
        assert all(f"theorem Audit.{lemma}" in proof for lemma in ["attained", "optimal", "safe"])
        for interval in contract["sumIntervals"]:
            i = interval["sample"]
            assert interval["lemma"] == f"Audit.sumInterval{i}" and f"theorem Audit.sumInterval{i} " in proof
            check_interval(name, inputs[i], interval)
        assert ("theorem Audit.emptyExcluded" in proof) == name.endswith("-nonempty")
        for i, row in enumerate(rows):
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
        cli("check", *target, expect="checked")

    # Empty policy and arithmetic direction affect the domain separately.
    for before, after, relation in [
            ("subarray-max", "subarray-max-nonempty", "narrower"),
            ("subarray-min-nonempty", "subarray-min", "wider"),
            ("subarray-min", "subarray-max", "incomparable")]:
        specs = [root / "verification" / name.replace("-", "_") / "Spec.lean" for name in [before, after]]
        diff = cli("diff-query", "--before", specs[0], "--after", specs[1],
                   expect="query_changed", code=1)
        assert diff["domain"] == relation and diff["returnComparison"] == "different"
        for witness in ["returnWitness", "domainWitness", "reverseDomainWitness"]:
            row = diff[witness]
            if not row:
                assert witness == "reverseDomainWitness" and relation != "incomparable"
                continue
            expected = predictions(row["xs"])
            assert expected[before] == row["before"] != row["after"] == expected[after]

    # The all-negative case distinguishes a mandatory interval from an optional one.
    cli("start", "--target", "wrong", "--function", "subarray_max",
        "--contract", "subarray-max-nonempty", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "subarray_max"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "gain.json", expect="packed")
    # An early restart discards a profitable prefix. The reduced optimum
    # still exceeds every individual element, including the implicit zero.
    original = source.read_text()
    edited = original.replace("if (current < 0)", "if (current < 4)", 1)
    assert edited != original
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel"
    assert result["origin"]["sample"] == 2 and result["origin"]["xs"] == [-2, 3, 4, -8]
    assert result["witness"] == dict(xs=[3, 4], key=0, expected=7, observed=4)
    assert result["sumInterval"] == dict(start=0, endExclusive=2, values=[3, 4], sum=7, role="optimum")
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "gain.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    assert replayed["sumInterval"] == result["sumInterval"]
    alias = "\nconstexpr auto lower_bound = subarray_max;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
