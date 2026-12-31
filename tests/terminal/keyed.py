"""Distinguish a threshold, seed, previous reading, record and window width."""
from collections import Counter, defaultdict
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
import window_first
import window_indices
import windows


def predict(xs, key):
    return {**spec.predict(xs, key), **balances.predictions(xs, key), **excursions.predictions(xs, key),
            **crossing.predictions(xs, key),
            **distance.predictions(xs, key), **windows.predictions(xs, key), **window_indices.predictions(xs, key),
            **window_first.predictions(xs, key),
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
    batch = [dict(xs=[-10, 9, -2, 1, 6], key=2), dict(xs=[-2, 0, 0, 1], key=-2),
             dict(xs=[0, 1, -1, -2, 2], key=1)]
    predictions = [predict(**probe) for probe in batch]
    names = set(predict([], 0))
    crossings = set(crossing.predictions([], 0))
    indices = set(window_indices.predictions([], 0))
    firsts = set(window_first.predictions([], 0))
    widths = indices | firsts | windows.predictions([], 0).keys()
    assert len(names) == 46 and len(crossings) == len(firsts) == 6 and len(widths) == 12 and len(indices) == 4

    def cost(answers, options):
        return max(Counter(answers[name] for name in options).values())

    assert [cost(answers, names) for answers in predictions] == [9, 12, 8]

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

    def visit(rows, options, budget=3):
        reply = interview(rows)
        assert reply["considered"] == len(names) and set(reply["candidates"]) == options
        if len(options) == 1:
            name, = options
            unique(reply, name)
            return
        assert budget > 0 and reply["decision"] == "ambiguous" and "arguments" not in reply
        q = reply["question"]
        xs, key = q["xs"], q["key"]
        # Recompute the minimax choice independently, including probe-order ties.
        scores = [cost(answers, options) for answers in predictions]
        assert dict(xs=xs, key=key) == batch[scores.index(min(scores))]
        if not rows:
            assert reply["batchInputs"] == batch and dict(xs=xs, key=key) == batch[2]
            assert q["maxRemaining"] == 8
        groups = defaultdict(set)
        answers = predict(xs, key)
        for name in options:
            groups[answers[name]].add(name)
        assert q["maxRemaining"] == max(map(len, groups.values()))
        assert {a["expected"]: set(a["contracts"]) for a in q["answers"]} == groups
        for expected, group in groups.items():
            visit([*rows, dict(xs=xs, key=key, expected=expected)], group, budget - 1)

    visit([], names)
    # Replay old answer files. Some formerly unique window answers now
    # need another observation to distinguish a first hit from an optimum.
    first = dict(xs=[-2, -2, -1, -1, -1], key=-1)
    batch26 = [first, dict(xs=[1, -1, 0, 3], key=-1)]
    batch28 = [first, dict(xs=[4, 2, 3, 6], key=2)]
    batch38 = [dict(xs=[-6, 5, -1, 0, 4], key=2), dict(xs=[-2, -2, -1, -1], key=-2)]
    batch40 = batch[:2]
    collisions = {
        (-1, None): {"window-min", "window-first-eq"},
        (0, None): {"window-argmin-first", "window-first-le", "window-first-lt", "window-first-ne"},
        (1, None): {"window-argmax-first", "window-first-ge", "window-first-gt"},
    }
    for probes, distinct, followups in [(batch, 46, 0), (batch26, 33, 2), (batch28, 38, 2),
                                        (batch38, 38, 1), (batch40, 40, 1)]:
        answers = [predict(**probe) for probe in probes]
        groups = defaultdict(set)
        for name in sorted(names):
            groups[tuple(row[name] for row in answers)].add(name)
        assert len(groups) == distinct
        if probes == batch40:
            assert {v: g for v, g in groups.items() if len(g) > 1} == collisions
        for values, group in groups.items():
            rows = [dict(row, expected=v) for row, v in zip(probes, values)]
            visit(rows, group, followups)

    # At equality, only predicates that reject a tie read the overflowing suffix.
    for name in crossings:
        rows = [dict(row, expected=predict(**row)[name]) for row in batch]
        expected = None if name in {"prefix-gt", "prefix-lt", "prefix-ne"} else 0
        rows += [dict(xs=[key, step], key=key, expected=expected)
                 for key, step in [(infer_fold.HI, 1), (infer_fold.LO, -1)]]
        unique(interview(rows), name)

    # The first full window sums to zero. Only a miss reaches the
    # overflowing second window. Nonpositive widths exclude all six.
    for name in firsts:
        rows = [dict(row, expected=answers[name]) for row, answers in zip(batch, predictions)]
        assert rows[1]["expected"] is None
        expected = 0 if name in {"window-first-ge", "window-first-le", "window-first-eq"} else None
        rows.append(dict(xs=[-1, 1, infer_fold.HI], key=2, expected=expected))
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
                  ["--infer-crossing"], ["--infer-window-first"], ["--infer-fold"], ["--contract", "count-rises"]]:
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
    print("All 46 keyed contracts identified within three questions. Saved examples and binary search checked.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
