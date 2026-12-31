"""Distinguish a threshold, seed, previous reading, record and window width."""
from collections import defaultdict
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import balances
import excursions
import infer_fold
import records
import spec
import transitions
import windows


def predict(xs, key):
    return {**spec.predict(xs, key), **balances.predictions(xs, key), **excursions.predictions(xs, key),
            **windows.predictions(xs, key),
            **{name: transitions.predict(name, xs, key) for name in transitions.OPS},
            **{name: records.predict(name, xs, key) for name in records.OPS}}


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert (run.returncode, data["status"]) == (code, expect), (args, str(data)[:2500])
        return data

    infer = "--infer-keyed"
    cases = root / "keyed cases.json"
    examples = ["--examples", cases.name]
    batch = [dict(xs=[-2, -2, -1, -1, -1], key=-1), dict(xs=[4, 2, 3, 6], key=2)]
    names = set(predict([], 0))
    assert len(names) == 28

    def interview(rows, **kwargs):
        if rows:
            cases.write_text(json.dumps(rows))
        return cli("spec", infer, *(examples if rows else []), **kwargs)

    def unique(reply, name):
        assert reply["decision"] == "unique" and reply["candidates"] == [name]
        assert reply["arguments"] == ["--contract", name, *examples]
        roles = {**dict.fromkeys(spec.predict([], 0), "comparison"),
                 **dict.fromkeys(balances.predictions([], 0), "seed"),
                 **dict.fromkeys(transitions.OPS, "previous"),
                 **dict.fromkeys(excursions.predictions([], 0), "previous"),
                 **dict.fromkeys(windows.predictions([], 0), "width"),
                 **dict.fromkeys(records.OPS, "record")}
        assert reply["keyRole"] == roles[name]
        assert "batchInputs" not in reply and "question" not in reply

    def visit(rows, options):
        reply = interview(rows)
        assert reply["considered"] == len(names) and set(reply["candidates"]) == options
        if len(options) == 1:
            name, = options
            unique(reply, name)
            return
        assert len(rows) < 2 and reply["decision"] == "ambiguous" and "arguments" not in reply
        q = reply["question"]
        xs, key = q["xs"], q["key"]
        assert len(xs) <= 5
        if not rows:
            assert reply["batchInputs"] == batch and dict(xs=xs, key=key) == batch[0]
            assert q["maxRemaining"] == 5
        groups = defaultdict(set)
        answers = predict(xs, key)
        for name in options:
            groups[answers[name]].add(name)
        assert q["maxRemaining"] == max(map(len, groups.values()))
        assert {a["expected"]: set(a["contracts"]) for a in q["answers"]} == groups
        for expected, group in groups.items():
            visit([*rows, dict(xs=xs, key=key, expected=expected)], group)

    visit([], names)
    for name in sorted(names):
        rows = [dict(row, expected=predict(**row)[name]) for row in batch]
        unique(interview(rows), name)

    # A saved two-row file still selects its original contract. With
    # both keys negative, only window queries reject both inputs.
    old_batch = [batch[0], dict(xs=[1, -1, 0, 3], key=-1)]
    for name in sorted(names - windows.predictions([], 0).keys()):
        rows = [dict(row, expected=predict(**row)[name]) for row in old_batch]
        unique(interview(rows), name)
    pending = interview([dict(row, expected=None) for row in old_batch])
    assert set(pending["candidates"]) == {"window-min", "window-max"}
    assert {k: pending["question"][k] for k in ["xs", "key"]} == batch[1]
    assert pending["question"]["maxRemaining"] == 1

    for extra in [[infer], ["--infer-slice"], ["--infer-excursion"], ["--infer-window"],
                  ["--infer-fold"], ["--contract", "count-rises"]]:
        cli("spec", infer, *extra, expect="invalid_input", code=1)
    interview([dict(xs=[], expected=0)], expect="invalid_input", code=1)
    excluded = dict(batch[1], expected=None)
    bounds = interview([excluded])
    assert set(bounds["candidates"]) == {"lower-bound", "upper-bound"}
    conflict = interview([excluded, dict(batch[0], expected=0)], expect="inconsistent", code=1)
    assert conflict["index"] == 1 and {p["expected"] for p in conflict["predictions"]} == {2, 5}

    # A prefix overflow excludes every balance query as well as the final sum.
    for name, key, x, op in [("seeded-sum", infer_fold.HI, 1, "+"),
                             ("seeded-product", 2**30, 2, "*")]:
        rows = [dict(xs=[x], key=key, expected=None)]
        if name == "seeded-sum":
            assert set(interview(rows)["candidates"]) == {"seeded-sum", "balance-min", "balance-max"}
            rows.append(dict(xs=[5, -4], key=-2, expected=-1))
        result = interview(rows)
        unique(result, name)
        fault = result["exclusions"][0]["overflow"]
        assert fault["operator"] == op and fault["index"] == 0 and fault["exactResult"] == str(2**31)

    start = ["start", "--target", "bounds", "--function", "lower_bound", infer, *examples]
    cases.write_text(json.dumps([excluded]))
    blocked = cli(*start, expect="ambiguous_contract", code=1)
    assert blocked["question"] == bounds["question"] and list(root.iterdir()) == [cases]
    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "search.cpp"
    shutil.copyfile(base / "examples/terminal/search" / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    cases.write_text(json.dumps([excluded, dict(batch[0], expected=2)]))
    preview = cli(*start, "--preview", expect="preview")
    assert preview["contract"]["name"] == "lower-bound" and not (root / "verification").exists()
    assert preview["contract"]["keyRole"] == "comparison"
    assert "theorem Audit.sample0 : ¬ allowed" in preview["spec"]
    assert cli(*start, expect="generated")["contract"] == preview["contract"]
    generate = ["generate", "--target", "bounds", infer]
    cli(*generate, expect="ambiguous_contract", code=1)
    assert cli(*generate, *examples, expect="generated")["created"] == []
    cli("check", "--target", "bounds", expect="checked")
    print("All 28 keyed contracts identified within two questions. Saved examples and binary search checked.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
