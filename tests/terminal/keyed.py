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
import crossing
import distance
import excursions
import infer_fold
import records
import spec
import transitions
import window_indices
import windows


def predict(xs, key):
    return {**spec.predict(xs, key), **balances.predictions(xs, key), **excursions.predictions(xs, key),
            **crossing.predictions(xs, key),
            **distance.predictions(xs, key), **windows.predictions(xs, key), **window_indices.predictions(xs, key),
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
    batch = [dict(xs=[-10, 9, -2, 1, 6], key=2), dict(xs=[-2, 0, 0, 1], key=-2)]
    names = set(predict([], 0))
    crossings = set(crossing.predictions([], 0))
    indices = set(window_indices.predictions([], 0))
    widths = indices | windows.predictions([], 0).keys()
    assert len(names) == 40 and len(crossings) == 6 and len(widths) == 6 and len(indices) == 4

    def interview(rows, **kwargs):
        if rows:
            cases.write_text(json.dumps(rows))
        return cli("spec", infer, *(examples if rows else []), **kwargs)

    def unique(reply, name):
        assert reply["decision"] == "unique" and reply["candidates"] == [name]
        assert reply["arguments"] == ["--contract", name, *examples]
        roles = {**dict.fromkeys(spec.predict([], 0), "comparison"),
                 **dict.fromkeys(crossings, "comparison"),
                 **dict.fromkeys(balances.predictions([], 0), "seed"),
                 **dict.fromkeys(transitions.OPS, "previous"),
                 **dict.fromkeys(excursions.predictions([], 0), "previous"),
                 "sum-abs-deviation": "comparison", "total-variation": "previous",
                 **dict.fromkeys(widths, "width"),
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
            assert q["maxRemaining"] == 6
        groups = defaultdict(set)
        answers = predict(xs, key)
        for name in options:
            groups[answers[name]].add(name)
        assert q["maxRemaining"] == max(map(len, groups.values()))
        assert {a["expected"]: set(a["contracts"]) for a in q["answers"]} == groups
        for expected, group in groups.items():
            visit([*rows, dict(xs=xs, key=key, expected=expected)], group)

    visit([], names)
    # Older two-row files still select all the original non-crossing
    # contracts. Two of the 38-contract answers now require a follow-up.
    first = dict(xs=[-2, -2, -1, -1, -1], key=-1)
    batch26 = [first, dict(xs=[1, -1, 0, 3], key=-1)]
    batch28 = [first, dict(xs=[4, 2, 3, 6], key=2)]
    batch38 = [dict(xs=[-6, 5, -1, 0, 4], key=2), dict(xs=[-2, -2, -1, -1], key=-2)]
    collisions = {"prefix-ge", "prefix-eq", "prefix-lt", "prefix-ne"}
    for probes, choices in [(batch, names), (batch26, names - widths - crossings),
                            (batch28, names - indices - crossings), (batch38, names - collisions)]:
        for name in sorted(choices):
            rows = [dict(row, expected=predict(**row)[name]) for row in probes]
            unique(interview(rows), name)

    # One more answer resolves each ambiguity in the older probes.
    def resolve(probes, answers, choices, next_input):
        rows = [dict(row, expected=v) for row, v in zip(probes, answers)]
        pending = interview(rows)
        assert set(pending["candidates"]) == choices
        assert {k: pending["question"][k] for k in ["xs", "key"]} == next_input
        assert pending["question"]["maxRemaining"] == 1
        for name in choices:
            unique(interview([*rows, dict(next_input, expected=predict(**next_input)[name])]), name)

    resolve(batch26, (None, None), widths, batch[0])
    resolve(batch28, (None, 1), {"window-argmin-first", "window-argmin-last"}, batch[0])
    resolve(batch28, (None, 2), {"window-argmax-first", "window-argmax-last"}, batch[0])
    for old in (batch26, batch28):
        resolve(old, (-1, 0), {"prefix-ge", "prefix-gt"}, batch[1])
        resolve(old, (0, -1), {"prefix-le", "prefix-lt"}, batch[1])
    resolve(batch38, (4, 0), {"prefix-ge", "prefix-eq"}, batch[0])
    resolve(batch38, (0, 1), {"prefix-lt", "prefix-ne"}, batch[1])

    # At equality, only predicates that reject a tie read the overflowing suffix.
    for name in crossings:
        rows = [dict(row, expected=predict(**row)[name]) for row in batch]
        expected = None if name in {"prefix-gt", "prefix-lt", "prefix-ne"} else 0
        rows += [dict(xs=[key, step], key=key, expected=expected)
                 for key, step in [(infer_fold.HI, 1), (infer_fold.LO, -1)]]
        unique(interview(rows), name)

    # The dedicated distance prompt suffices in the wider interview as
    # well. Independently, the two policies overflow on opposite rows.
    hi = infer_fold.HI
    for name, answer, first_total, second_total in [
        ("sum-abs-deviation", 4, hi, None), ("total-variation", 5, None, hi),
    ]:
        unique(interview([dict(xs=[-2, 0], key=1, expected=answer)]), name)
        unique(interview([dict(xs=[-hi, 0], key=0, expected=first_total),
                          dict(xs=[-hi, -hi], key=0, expected=second_total)]), name)

    for extra in [[infer], ["--infer-slice"], ["--infer-excursion"], ["--infer-window"], ["--infer-distance"],
                  ["--infer-crossing"], ["--infer-fold"], ["--contract", "count-rises"]]:
        cli("spec", infer, *extra, expect="invalid_input", code=1)
    interview([dict(xs=[], expected=0)], expect="invalid_input", code=1)
    excluded = dict(batch[0], expected=None)
    bounds = interview([excluded])
    assert set(bounds["candidates"]) == {"lower-bound", "upper-bound"}
    conflict = interview([excluded, dict(batch[1], expected=2)], expect="inconsistent", code=1)
    assert conflict["index"] == 1 and {p["expected"] for p in conflict["predictions"]} == {0, 1}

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
    cases.write_text(json.dumps([excluded, dict(batch[1], expected=0)]))
    preview = cli(*start, "--preview", expect="preview")
    assert preview["contract"]["name"] == "lower-bound" and not (root / "verification").exists()
    assert preview["contract"]["keyRole"] == "comparison"
    assert "theorem Audit.sample0 : ¬ allowed" in preview["spec"]
    assert cli(*start, expect="generated")["contract"] == preview["contract"]
    generate = ["generate", "--target", "bounds", infer]
    cli(*generate, expect="ambiguous_contract", code=1)
    assert cli(*generate, *examples, expect="generated")["created"] == []
    cli("check", "--target", "bounds", expect="checked")
    print("All 40 keyed contracts identified within two questions. Saved examples and binary search checked.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
