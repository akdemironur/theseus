"""Find the first full window whose signed sum compares to zero."""
from collections import defaultdict
from itertools import product
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression
from overflow import HI, LO
import windows


OPS = {"window-first-ge": operator.ge, "window-first-gt": operator.gt,
       "window-first-le": operator.le, "window-first-lt": operator.lt,
       "window-first-eq": operator.eq, "window-first-ne": operator.ne}


def outcome(name, xs, key):
    """Enumerate mathematical slices, then test the arithmetic of the visited prefix."""
    if not 1 <= key <= HI or len(xs) > HI or not all(LO <= x <= HI for x in xs):
        return None, None
    hit = next((i for i in range(len(xs) + 1 - key)
                if OPS[name](sum(xs[i:i + key]), 0)), -1)
    visited = xs if hit < 0 else xs[:hit + key]
    _, fault = windows.windows(visited, key)
    return (None if fault else hit), fault


def predictions(xs, key):
    return {name: outcome(name, xs, key)[0] for name in OPS}


def explain(row):
    start = row["expected"]
    if start is None:
        return windows.explain(row)
    if start == -1:
        return None
    end = start + row["key"]
    values = row["xs"][start:end]
    return dict(start=start, endExclusive=end, values=values, sum=sum(values), role="hit")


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
    infer = "--infer-window-first"
    choices = {}

    def visit(options, rows):
        if rows:
            cases.write_text(json.dumps(rows))
        data = cli("spec", infer, *(examples if rows else []))
        assert data["considered"] == len(OPS) and set(data["candidates"]) == options
        if len(options) == 1:
            name, = options
            assert data["decision"] == "unique" and data["keyRole"] == "width"
            assert data["arguments"] == ["--contract", name, *examples]
            choices[name] = data
            return
        assert len(rows) < 2 and data["decision"] == "ambiguous" and "arguments" not in data
        question = data["question"]
        if not rows:
            batch = data["batchInputs"]
            assert len(batch) == 2
            assert len({tuple(predictions(**p)[name] for p in batch) for name in OPS}) == len(OPS)
            draft = ["start", "--target", "first", "--function", "window_first_ge", infer]
            assert cli(*draft, expect="ambiguous_contract", code=1)["question"] == question
            assert not list(root.iterdir())
        probe = dict(xs=question["xs"], key=question["key"])
        answers = predictions(**probe)
        groups = defaultdict(set)
        for name in options:
            groups[answers[name]].add(name)
        assert question["maxRemaining"] == max(map(len, groups.values()))
        assert {a["expected"]: set(a["contracts"]) for a in question["answers"]} == groups
        for value, group in groups.items():
            visit(group, [*rows, dict(probe, expected=value)])

    visit(set(OPS), [])
    assert choices.keys() == OPS.keys()
    for flag in (infer, "--infer-window", "--infer-keyed", "--infer-crossing"):
        cli("spec", infer, flag, expect="invalid_input", code=1)
    # The unread suffix still has to consist of signed integers.
    cases.write_text(json.dumps([dict(xs=[0, HI + 1], key=1, expected=0)]))
    cli("spec", infer, *examples, expect="invalid_input", code=1)

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "first.cpp"
    shutil.copyfile(base / "examples/terminal/windows" / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # Both full sums are representable, but evicting INT_MIN after a
    # zero-sum window would produce INT_MAX + 1. An early hit avoids it.
    edge = [LO, HI, 1, -1]
    assert predictions(edge, 3) == {
        name: (0 if op(0, 0) else None) for name, op in OPS.items()}
    inputs = [([0], 1), ([], 1), ([1, -1], 3), ([3], 0), ([2, 1], -2), ([HI, LO], HI),
              ([HI, 1], 3), ([LO, -1], 2), (edge, 3), ([-1, HI, 1, -1], 3),
              ([1, LO, -1, 1], 3), ([0, HI, 1], 2), ([0, LO, -1], 2),
              ([-2, 0, 0, 3, -2], 2), ([2, 0, 0, -3, 0], 2),
              ([3, -3, 3, -3, 2], 2), ([HI, LO, HI], 1)]
    for name, choice in choices.items():
        rows = []
        faults = {}
        for i, (xs, key) in enumerate(inputs):
            value, fault = outcome(name, xs, key)
            rows.append(dict(xs=xs, key=key, expected=value))
            if fault:
                faults[i] = fault
        triples = [dict(xs=xs, key=2, expected=predictions(xs, 2)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        assert cli("spec", *choice["arguments"])["objective"] == choice["objective"]
        for i in [0, 1, 3, 6, 8, 9, 10, 11, 12, 13]:
            wrong = -1 if rows[i]["expected"] is None else None
            cases.write_text(json.dumps([dict(rows[i], expected=wrong)]))
            error = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            entry, = error["predictions"]
            assert entry["result"] == rows[i]["expected"] and entry.get("overflow") == faults.get(i)
            assert entry.get("window") == explain(rows[i])

        cases.write_text(json.dumps(rows))
        expected = [dict(w, sample=i, lemma=f"Audit.window{i}")
                    for i, row in enumerate(rows) if (w := explain(row))]
        selectors = [[infer, *examples], ["--infer-keyed", *examples], choice["arguments"]]
        for flags in selectors:
            result = cli("spec", *flags)
            assert result["candidates"] == [name] and result["keyRole"] == "width"
            assert result["domain"] == choice["domain"] and result["objective"] == choice["objective"]
            assert result["exclusions"] == [dict(sample=i, overflow=f) for i, f in faults.items()]
            assert result["windows"] == expected

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, infer, *examples, expect="generated")
        contract = start["contract"]
        pointer_first = name in ["window-first-ge", "window-first-le", "window-first-eq"]
        roles = ["data", "length", "key"] if pointer_first else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["keyRole"] == "width" and contract["windows"] == expected
        for flags in selectors:
            assert cli("generate", *target, *flags, expect="generated")["created"] == []
        folder = root / "verification" / fn
        spec = (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        assert "theorem Audit.first " in proof and "theorem Audit.appendCall " in proof
        for i, row in enumerate(rows):
            assert (f"theorem Audit.sample{i} : ¬ allowed" in spec) == (row["expected"] is None)
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
            assert (f"theorem Audit.window{i} " in proof) == (explain(row) is not None)
        cli("check", *target, expect="checked")

    # Prove the tie condition matters even without a sample revealing the error.
    cli("start", "--target", "wrong", "--function", "window_first_ge",
        "--contract", "window-first-gt", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "window_first_ge"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "first.json", expect="packed")
    original = source.read_text()
    assert original.count("total >= 0") == 1
    edited = original.replace("total >= 0", "total > 0")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    assert result["origin"]["sample"] == 0
    assert result["witness"] == dict(xs=[0], key=1, expected=0, observed=-1)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "first.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    assert replayed["window"] == result["window"] == explain(result["witness"])
    alias = "\nconstexpr auto lower_bound = window_first_ge;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
