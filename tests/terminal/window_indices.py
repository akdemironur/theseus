"""Check the first and last starts of optimal full windows, including tied sums."""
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
import windows


def predictions(xs, key):
    """Find all winning starts from the independently enumerated slices."""
    sums, _ = windows.windows(xs, key)
    answers = {}
    for name, op in [("window-argmin", min), ("window-argmax", max)]:
        if sums:
            optimum = op(sums)
            winners = [i for i, value in enumerate(sums) if value == optimum]
            first, last = winners[0], winners[-1]
        else:
            first = last = -1 if sums is not None else None
        answers[name + "-first"] = first
        answers[name + "-last"] = last
    return answers


def explain(row):
    start = row["expected"]
    if start is None:
        return windows.explain(row)
    if start == -1:
        return None
    end = start + row["key"]
    values = row["xs"][start:end]
    return dict(start=start, endExclusive=end, values=values, sum=sum(values), role="optimum")


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    cases = root / "indices.json"
    examples = ["--examples", cases.name]
    infer = "--infer-window"
    initial = cli("spec", infer)
    assert initial["decision"] == "ambiguous" and initial["considered"] == 6
    q = initial["question"]
    assert (q["xs"], q["key"], q["maxRemaining"]) == ([0, -1, 0, 4, 0], 2, 1)
    modes = predictions(q["xs"], q["key"])
    answers = {**modes, "window-min": -1, "window-max": 4}
    assert set(initial["candidates"]) == answers.keys()
    assert {a["expected"]: a["contracts"] for a in q["answers"]} == {
        value: [name] for name, value in answers.items()}

    # Equal sums identify the tie policy even before the direction is known.
    cases.write_text('[{"xs":[2,2,2],"key":2,"expected":1}]')
    partial = cli("spec", infer, *examples)
    assert partial["decision"] == "ambiguous" and "arguments" not in partial
    assert set(partial["candidates"]) == {"window-argmin-last", "window-argmax-last"}
    cases.write_text('[{"xs":[],"key":1,"expected":-1}]')
    assert set(cli("spec", infer, *examples)["candidates"]) == modes.keys()

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/windows"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "indices.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    inputs = [(q["xs"], q["key"]), ([1, -1, 2, 0, 0, 2], 2), ([-8, -1, -2], 2),
              ([], 1), ([5, 4], 3), ([HI, LO, HI], 1), ([4], 0), ([HI, 1], 3),
              ([-1, HI, 1, -1], 3), ([1, LO, -1, 1], 3), ([0, HI, 1], 2),
              ([], -1), ([HI, LO], HI), ([4, 1, 2], 2), ([0, 0, 0, 0], 2), ([1, -7, 1], 3)]
    faults = {i: fault for i, (xs, key) in enumerate(inputs) if (fault := windows.windows(xs, key)[1])}
    for name in modes:
        rows = [dict(xs=xs, key=key, expected=predictions(xs, key)[name]) for xs, key in inputs]
        if name == "window-argmax-first":
            assert json.loads((project / cases.name).read_text()) == rows[:9]
        cases.write_text(json.dumps(rows[:1]))
        choice = cli("spec", infer, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples] and choice["keyRole"] == "width"
        triples = [dict(xs=xs, key=2, expected=predictions(xs, 2)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        assert cli("spec", *choice["arguments"])["objective"] == choice["objective"]

        # A tied start chosen under the other policy must be rejected.
        other = "last" if name.endswith("-first") else "first"
        tied = modes[name.rsplit("-", 1)[0] + "-" + other]
        for i, wrong in [(0, tied), (3, None), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (12, None)]:
            cases.write_text(json.dumps([dict(rows[i], expected=wrong)]))
            error = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            entry, = error["predictions"]
            assert entry["result"] == rows[i]["expected"] and entry.get("overflow") == faults.get(i)
            assert entry.get("window") == explain(rows[i])

        cases.write_text(json.dumps(rows))
        expected = [dict(w, sample=i, lemma=f"Audit.window{i}")
                    for i, row in enumerate(rows) if (w := explain(row))]
        for result in [cli("spec", infer, *examples), cli("spec", *choice["arguments"])]:
            assert result["windows"] == expected
            assert result["exclusions"] == [dict(sample=i, overflow=fault) for i, fault in faults.items()]

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, infer, *examples, expect="generated")
        contract = start["contract"]
        pointer_first = name in ["window-argmax-first", "window-argmin-last"]
        roles = ["data", "length", "key"] if pointer_first else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["keyRole"] == "width" and contract["windows"] == expected
        for flags in [[infer, *examples], ["--infer-keyed", *examples], choice["arguments"]]:
            assert cli("generate", *target, *flags, expect="generated")["created"] == []
        folder = root / "verification" / fn
        proof = (folder / "Proof.lean").read_text()
        assert all(f"theorem Audit.{lemma}" in proof for lemma in ["missing", "short", "optimal", "attained", "boundedCall"])
        for i, row in enumerate(rows):
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
            assert (f"theorem Audit.window{i} " in proof) == (explain(row) is not None)
        cli("check", *target, expect="checked")

    # A wrong tie policy must also fail when no examples expose the discrepancy.
    cli("start", "--target", "wrong", "--function", "window_argmax_first",
        "--contract", "window-argmax-last", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]
    diff = cli("diff-query", "--before", "verification/window_argmax_first/Spec.lean",
               "--after", "verification/window_argmax_last/Spec.lean", expect="query_changed", code=1)
    assert diff["domain"] == "same" and diff["returnComparison"] == "different"
    pair = diff["returnWitness"]
    starts = predictions(pair["xs"], pair["key"])
    assert starts["window-argmax-first"] == pair["before"] < pair["after"] == starts["window-argmax-last"]

    target = ["--target", "window_argmax_first"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "first.json", expect="packed")
    original = source.read_text()
    assert original.count("total > best") == 1
    edited = original.replace("total > best", "total >= best")
    source.write_text(edited)
    exhausted = cli("check-change", *approved, "--from-examples", "--fuel", "512",
                    expect="inconclusive", code=2)
    assert exhausted["fuel"] == 512 and exhausted["reason"] == "fuel_exhausted"
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    assert result["fuel"] == 1024
    assert result["origin"]["sample"] == 0 and result["origin"]["xs"] == q["xs"]
    assert result["witness"] == dict(xs=[0, 4, 0], key=2, expected=0, observed=1)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "first.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    assert replayed["window"] == result["window"] == explain(result["witness"])
    alias = "\nconstexpr auto lower_bound = window_argmax_first;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
