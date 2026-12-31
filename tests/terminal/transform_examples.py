"""Exercise the full mutable interview without a compiler, then verify its Lean examples."""
from itertools import permutations
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


FUNCTIONS = {
    "reverse": "mirror_samples",
    "sort-012": "sort_codes",
    "remove-key": "drop_code",
    "keep-key": "keep_code",
    "partition-lt": "split_below",
    "partition-le": "split_at_most",
    "partition-gt": "split_above",
    "partition-ge": "split_at_least",
    "keep-lt": "keep_below",
    "keep-le": "keep_at_most",
    "keep-gt": "keep_above",
    "keep-ge": "keep_at_least",
    "partition-eq": "split_equal",
    "partition-ne": "split_unequal",
    "delay": "delay",
    "rotate-left": "rotate_left",
    "rectify": "rectify",
    "number-rows": "number_rows",
    "reflect": "reflect",
    "pair-min": "pair_min",
    "pair-max": "pair_max",
    "mark-rise": "mark_rise",
    "mark-fall": "mark_fall",
    "mark-change": "mark_change",
    "mark-equal": "mark_equal",
    "zero-prefix": "zero_prefix",
    "zero-suffix": "zero_suffix",
    "index-prefix": "index_prefix",
    "index-suffix": "index_suffix",
    "fill": "fill_all",
    "zero-key": "redact",
    "classify": "classify",
    "clamp-min": "clamp_min",
    "clamp-max": "clamp_max",
}


def row(xs, after, n=None, key=None):
    result = {"xs": xs, "after": after, "expected": n}
    if n is not None or key is not None:
        result["key"] = 1 if key is None else key
    return result


def updates(xs, k):
    # A scalar argument and a void return describe a separate family.
    outputs = {
        "zero-prefix": [0 if j < k else x for j, x in enumerate(xs)],
        "zero-suffix": [0 if j >= k else x for j, x in enumerate(xs)],
        "index-prefix": [j if j < k else x for j, x in enumerate(xs)],
        "index-suffix": [j if j >= k else x for j, x in enumerate(xs)],
        "fill": [k] * len(xs),
        "zero-key": [0 if x == k else x for x in xs],
        "classify": [int(x >= k) for x in xs],
        "clamp-min": [max(x, k) for x in xs],
        "clamp-max": [min(x, k) for x in xs],
    }
    return {name: row(xs, after, key=k) for name, after in outputs.items()}


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1"
        assert (data["status"], run.returncode) == (expect, code), (args, str(data)[:1900])
        return data

    cases = root / "cases.json"

    def save(rows):
        cases.write_text(json.dumps(rows))

    infer = ["--infer-transform"]
    examples = ["--examples", cases.name]
    question = cli("spec", *infer)["question"]
    xs = [1, 0, 2, 1]
    update_xs = [1, 3, 4]
    short = [0, 2, 1]
    plain = {"xs": short, "returnsBoundary": False}
    boundary = {"xs": xs, "key": 1, "returnsBoundary": True}
    update = {"xs": update_xs, "key": 2, "returnsBoundary": False}
    assert question["inputs"] == [plain, boundary, update]
    assert (question["xs"], question["maxRemaining"]) == (xs, 1) and "key" not in question
    extra = {
        "rectify": [row([-1, 0, 1], [0, 0, 1])],
        "zero-key": [row([2, 1, 2], [0, 1, 0], key=2)],
    }
    for name in ("mark-rise", "mark-fall", "mark-change", "mark-equal"):
        extra[name] = [row([7, 7], [int(name == "mark-equal"), 0])]
    probes = {}
    for answer in question["answers"]:
        name, = answer["contracts"]
        probes[name] = answer["example"]
        save([answer["example"]])
        match = cli("spec", *infer, *examples)
        assert match["decision"] == "unique" and match["candidates"] == [name]
        assert match["arguments"] == ["--transform", name, *examples]
        assert match["unchangedAllowed"] == (name in ("rectify", "zero-key")), name
        explicit = cli("spec", *match["arguments"])
        assert explicit["decision"] == "explicit" and explicit["name"] == name
        if name in ("clamp-min", "clamp-max"):
            assert explicit["keyRole"] == match["keyRole"] == "limit"
        expected = [answer["example"], *extra.get(name, [])]
        assert explicit["suggestedExamples"] == match["suggestedExamples"] == expected
    assert len(question["answers"]) == len(probes) == 34 and probes.keys() == FUNCTIONS.keys()
    for name, sample in updates(update_xs, 2).items():
        assert probes[name] == sample, name
    assert probes["sort-012"] == row(short, sorted(short))
    assert probes["reverse"] == row(short, short[::-1])
    assert probes["delay"] == row(short, [0, 0, 2])
    assert probes["rotate-left"] == row(short, [2, 1, 0])
    assert probes["rectify"] == row(short, short)
    assert probes["number-rows"] == row(short, [1, 2, 3])
    assert probes["reflect"] == row(short, [0, 2, 0])
    assert probes["pair-min"] == row(short, [0, 1, 1])
    assert probes["pair-max"] == row(short, [2, 2, 1])
    assert probes["mark-rise"] == row(short, [1, 0, 0])
    assert probes["mark-fall"] == row(short, [0, 1, 0])
    assert probes["mark-change"] == row(short, [1, 1, 0])
    assert probes["mark-equal"] == row(short, [0, 0, 0])
    for op in (operator.lt, operator.le, operator.gt, operator.ge, operator.eq, operator.ne):
        selected = [x for x in xs if op(x, 1)]
        rest = [x for x in xs if not op(x, 1)]
        n = len(selected)
        keep = {"ne": "remove-key", "eq": "keep-key"}.get(op.__name__, "keep-" + op.__name__)
        split = "partition-" + op.__name__
        assert probes[keep] == row(xs, selected + xs[n:], n)
        assert probes[split] == row(xs, selected + rest, n)
        # Every legal ordering must identify the split on its own.
        for left in sorted(set(permutations(selected))):
            for right in sorted(set(permutations(rest))):
                sample = row(xs, list(left + right), n)
                if sample != probes[split]:
                    save([sample])
                    match = cli("spec", *infer, *examples)
                    assert match["decision"] == "unique" and match["candidates"] == [split], sample

    for sample, left, probe in [(row([], []), 13, plain), (row([], [], 0), 12, boundary),
                                (row([], [], key=0), 9, update), (row([1], [1]), 9, plain),
                                (row([-1], [-1]), 6, plain), (row([0, 1], [0, 1], 1), 4, boundary)]:
        save([sample])
        result = cli("spec", *infer, *examples)
        assert result["decision"] == "ambiguous" and len(result["candidates"]) == left, result
        request = ["start", "--target", "undecided", "--function", "unknown", *infer, *examples]
        no = cli(*request, expect="ambiguous_contract", code=1)
        assert no["question"] == result["question"]
        followup = no["question"]
        assert followup["inputs"] == [probe]
        assert followup["xs"] == probe["xs"] and followup.get("key") == probe.get("key")
        assert len(followup["answers"]) == left and followup["maxRemaining"] == 1
        if probe == update:
            answers = {a["contracts"][0]: a["example"] for a in followup["answers"]}
            assert answers == updates(update_xs, 2)
            for name, answer in answers.items():
                save([sample, answer])
                match = cli("spec", *infer, *examples)
                assert match["decision"] == "unique" and match["candidates"] == [name]
                assert match["suggestedExamples"] == [answer, *extra.get(name, [])]

    for rows in [[], [None], [row([0], [])], [row([], [], 1)], [row([1], [1], -1)],
                 [dict(row([], []), key=None)], [row([], [], key="2")],
                 [row([], [], key=2**31)], [row([], [], key=-2**31-1)],
                 [{"xs": [], "after": [], "expected": 0}],
                 [{"xs": [], "after": []}], [dict(row([], []), extra=7)],
                 [row([2**31], [0])], [row([0], [-2**31-1])], [row([], [], 0, 2**31)],
                 [row([0]*17, [0]*17)], [row([], [])]*33]:
        save(rows)
        cli("spec", *infer, *examples, expect="invalid_input", code=1)
    for other in [infer, ["--infer-slice"], ["--transform", "reverse"], ["--contract", "count-lt"]]:
        cli("spec", *infer, *other, expect="invalid_input", code=1)

    # The proposed partition did swap two cells. Both inputs were already
    # on the correct side, so the swap is optional for this requirement.
    save([row([0, -1, 2], [-1, 0, 2], 2)])
    legal = cli("spec", "--transform", "partition-lt", *examples)
    assert legal["unchangedAllowed"] is True
    save([row([0, -1, 2], [-1, 0, 2], 2), legal["effectExample"]])
    assert cli("spec", "--transform", "partition-lt", *examples)["unchangedAllowed"] is False
    assert "unchangedAllowed" not in cli("spec", "--transform", "partition-lt")

    # An inverted suffix or a changed multiplicity can fool checks that
    # only compare the returned length or inspect the left-hand prefix.
    for name, bad, reason in [
            ("sort-012", row([0, 3], [0, 3]), "outside_domain"),
            ("reverse", row([0, 1], [0, 1]), "contents"),
            ("delay", row([1, 2, 3], [1, 1, 1]), "contents"),
            ("rotate-left", row([1, 2, 3], [2, 3, 3]), "contents"),
            ("pair-min", row([3, 2, 1], [1, 1, 1]), "contents"),
            ("pair-max", row([1, 2, 3], [3, 3, 3]), "contents"),
            ("mark-rise", row([7, 7], [1, 0]), "contents"),
            ("mark-fall", row([7, 7], [1, 0]), "contents"),
            ("mark-change", row([7], [1]), "contents"),
            ("mark-equal", row([7], [1]), "contents"),
            ("rectify", row([-2, 1], [2, 1]), "contents"),
            ("number-rows", row([5, 5], [0, 1]), "contents"),
            ("reflect", row([1, 2, 3], [1, 1, 1]), "contents"),
            ("zero-prefix", row([3, 5], [0, 0], key=1), "outside_frame"),
            ("zero-suffix", row([3, 5], [0, 0], key=1), "outside_frame"),
            ("index-prefix", row([3, 5], [0, 1], key=1), "outside_frame"),
            ("index-suffix", row([3, 5], [0, 1], key=1), "outside_frame"),
            ("zero-key", row([3, 5, 3], [0, 0, 0], key=3), "outside_frame"),
            ("zero-key", row([3, 5, 3], [0, 5, 3], key=3), "contents"),
            ("zero-prefix", row([3, 5], [3, 5], key=1), "contents"),
            ("index-suffix", row([3, 5], [3, 0], key=1), "contents"),
            ("fill", row([3, 5], [1, 5], key=1), "contents"),
            ("classify", row([3, 5], [0, 0], key=5), "contents"),
            ("clamp-min", row([1, 2, 4], [2, 3, 4], key=2), "outside_frame"),
            ("clamp-max", row([1, 2, 4], [1, 1, 2], key=2), "outside_frame"),
            ("clamp-min", row([1, 2, 4], [1, 2, 4], key=2), "contents"),
            ("clamp-max", row([1, 2, 4], [1, 2, 4], key=2), "contents"),
            ("fill", row([3], [1], 1), "signature"),
            ("index-prefix", row([3], [0]), "signature"),
            ("reverse", row([3], [3], key=0), "signature"),
            ("keep-key", row([3], [3], key=3), "signature"),
            ("remove-key", row([2, 1, 0], [0, 2, 0], 2), "stable_prefix"),
            ("remove-key", row([2, 1, 0], [2, 0, 1], 2), "unchanged_suffix"),
            ("keep-key", row([2, 1, 0], [1, 1, 0], 0), "boundary"),
            ("keep-lt", row([1, 0, -1], [-1, 0, -1], 2), "stable_prefix"),
            ("keep-le", row([1, 0, 2], [1, 0, 0], 2), "unchanged_suffix"),
            ("keep-gt", row([2, 1, 0], [2, 1, 0], 2), "boundary"),
            ("keep-ge", row([2, 1, 0], [1, 2, 0], 2), "stable_prefix"),
            ("partition-eq", row([2, 1, 0], [1, 2, 2], 1), "multiplicity"),
            ("partition-ne", row([2, 1, 0], [2, 1, 0], 2), "partition_side"),
            ("partition-gt", row([0, 1, 2], [2, 0, 0], 1), "multiplicity"),
            ("partition-le", row([0, 1, 2], [0, 2, 1], 2), "partition_side")]:
        save([probes[name], bad])
        result = cli("spec", *infer, *examples, expect="inconsistent", code=1)
        assert result["index"] == 1 and result["sample"] == bad
        prediction, = result["predictions"]
        assert (prediction["name"], prediction["reason"]) == (name, reason), result
        if name in updates([], 0) and reason in ("outside_frame", "contents"):
            index = prediction["index"]
            expected = updates(bad["xs"], bad["key"])[name]["after"]
            assert prediction["observed"] == bad["after"][index] != expected[index]
            assert prediction["expected"] == expected[index]
            if reason == "outside_frame":
                assert prediction["expected"] == bad["xs"][index]
        cli("start", "--target", "bad", "--function", "unknown", "--transform", name,
            *examples, expect="inconsistent", code=1)
    assert list(root.iterdir()) == [cases], "interview created project files"

    # Return a different legal ordering from the displayed partition.
    # Both signed limits, duplicates and the maximum example length occur.
    lo, hi = -2**31, 2**31 - 1
    more = {
        "reverse": row([hi, lo] * 8, [lo, hi] * 8),
        "sort-012": row([2, 0, 1, 2] * 4, [0]*4 + [1]*4 + [2]*8),
        "remove-key": row([2, 1, 0], [2, 0, 0], 2),
        "keep-key": row([hi, lo, lo], [lo, lo, lo], 2, lo),
        "partition-lt": row([0, 1, 2], [0, 2, 1], 1),
        "partition-le": row([0, 1, 2], [1, 0, 2], 2),
        "partition-gt": row([0, 1, 2], [2, 1, 0], 1),
        "partition-ge": row([0, 1, 2], [2, 1, 0], 2),
        "keep-lt": row([hi, 0, lo], [0, lo, lo], 2, hi),
        "keep-le": row([hi, 0, lo], [0, lo, lo], 2, 0),
        "keep-gt": row([lo, 0, hi], [0, hi, hi], 2, lo),
        "keep-ge": row([lo, 0, hi], [0, hi, hi], 2, 0),
        "partition-eq": row([0, 1, 2], [1, 2, 0], 1),
        "partition-ne": row([0, 1, 2], [2, 0, 1], 2),
        "delay": row([lo, hi, hi, 0], [lo, lo, hi, hi]),
        "rotate-left": row([lo, hi, hi, 0], [hi, hi, 0, lo]),
        "rectify": row([lo, -1, 0, hi, hi], [0, 0, 0, hi, hi]),
        "number-rows": row([lo, hi, hi, 0], [1, 2, 3, 4]),
        "reflect": row([lo, hi, 7, 0, 0], [lo, hi, 7, hi, lo]),
        "pair-min": row([hi, 0, lo, lo], [0, lo, lo, lo]),
        "pair-max": row([lo, 0, hi, hi], [0, hi, hi, hi]),
        "mark-rise": row([lo, hi, hi, 0], [1, 0, 0, 0]),
        "mark-fall": row([lo, hi, hi, 0], [0, 0, 1, 0]),
        "mark-change": row([lo, hi, hi, 0], [1, 0, 1, 0]),
        "mark-equal": row([lo, hi, hi, 0], [0, 1, 0, 0]),
        "zero-prefix": row([lo, 1, hi], [lo, 1, hi], key=-1),
        "zero-suffix": row([lo, 1, hi], [0, 0, 0], key=lo),
        "index-prefix": row([lo, 1, hi], [0, 1, 2], key=hi),
        "index-suffix": row([lo, 1, hi], [0, 1, 2], key=-1),
        "fill": row([lo, hi, hi, 0], [lo] * 4, key=lo),
        "zero-key": row([lo, hi, lo, 0], [0, hi, 0, 0], key=lo),
        "classify": row([lo, -1, 0, hi], [0, 1, 1, 1], key=-1),
        "clamp-min": row([lo, -1, 0, hi, lo], [-1, -1, 0, hi, -1], key=-1),
        "clamp-max": row([hi, -1, 0, lo, hi], [-1, -1, -1, lo, -1], key=-1),
    }
    sdk = exe.parents[1]
    if sdk.name == "build" and sdk.parent.name == ".lake":
        sdk = exe.parents[3]
    src = sdk / "examples/terminal/transform"
    shutil.copyfile(src / "transform.cpp", root / "transform.cpp")
    shutil.copyfile(src / "CMakeLists.txt", root / "CMakeLists.txt")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=root, check=True)
    for name, fn in FUNCTIONS.items():
        sample = probes[name]
        empty = row([], [], 0 if sample["expected"] is not None else None, sample.get("key"))
        rows = [sample, more[name], empty]
        if "key" not in sample:
            # A singleton has no neighbor to copy or swap.
            if name == "sort-012":
                rows.append(row([2], [2]))
            else:
                single = 0 if name.startswith("mark-") else {"number-rows": 1, "rectify": 0}.get(name, lo)
                rows.append(row([lo], [single]))
        save(rows)
        target = ["--target", name]
        request = ["start", *target, "--function", fn, *infer, *examples]
        preview = cli(*request, "--preview", expect="preview")
        assert not (root / "verification" / name).exists()
        result = cli(*request, expect="generated")
        assert result["contract"]["name"] == name and result["contract"]["examples"] == len(rows)
        if name in updates([], 0):
            contract = result["contract"]
            assert contract["returnsBoundary"] is False
            assert contract["keyRole"] == ({"fill": "value", "zero-key": "comparison",
                                            "classify": "comparison"}.get(name, "limit"))
            if name in ("clamp-min", "clamp-max"):
                assert contract["roles"] == ["data", "length", "key"]
            frame = contract["modifies"]
            assert (frame == "allCells") == (name in {"fill", "classify"})
            assert f"outside {frame} xs k a" in preview["spec"]
        spec = root / "verification" / name / "Spec.lean"
        assert spec.read_text() == preview["spec"]
        assert preview["spec"].count("theorem Audit.sample") == len(rows)
        if name.startswith("mark-"):
            assert result["contract"]["missingComparisons"] == []
            assert "theorem Audit.countOnes" in preview["spec"]
            assert "theorem Audit.comparisons" in preview["spec"]
        else:
            assert "missingComparisons" not in result["contract"]
        assert cli("generate", *target, "--transform", name, *examples,
                   expect="generated")["created"] == []
        save([sample])
        cli("generate", *target, *infer, *examples, expect="conflict", code=1)
        assert spec.read_text() == preview["spec"]
        # Check from the recorded examples even after the JSON file changes.
        cli("check", *target, expect="checked")
        print(name, "checked with", len(rows), "Lean witnesses", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
