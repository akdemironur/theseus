"""Check cell witnesses for void transforms, including the three-color domain."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert data["schema"] == "theseus.project/v1"
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    sdk = exe.parents[1]
    if sdk.name == "build" and sdk.parent.name == ".lake":
        sdk = exe.parents[3]
    source = root / "transform.cpp"
    baseline = (sdk / "examples/terminal/transform/transform.cpp").read_text()
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    def exercise_edit(target, function, transform, examples, values, tested, excluded, old, new,
                      *, search="bounded"):
        source.write_text(baseline)
        cases = [dict(xs=xs, after=ys, expected=None) for xs, ys in examples]
        (root / "cases.json").write_text(json.dumps(cases))
        cli("start", "--target", target, "--function", function, "--transform", transform,
            "--examples", "cases.json", expect="generated")
        digest = cli("lock", "--target", target, expect="locked")["lock"]
        request = ["refute-transform", "--target", target, "--expect-lock", digest]
        if search == "examples":
            # The source of the inputs is the reviewed spec.
            (root / "cases.json").write_text("not the reviewed samples")
            request.append("--from-examples")
        elif search == "boundaries":
            request.append("--from-boundaries")
        else:
            request.extend(["--max-length", "2"])
            if values is not None:
                request.extend(["--values", json.dumps(values)])
        correct = cli(*request, expect="inconclusive", code=2)
        assert correct["reason"] == "no_mismatch"
        assert (correct["tested"], correct["excluded"]) == (tested, excluded)
        assert not ({"refutationLock", "witness", "trust", "regression_cpp"} & correct.keys())

        assert baseline.count(old) == 1
        edited = baseline.replace(old, new)
        source.write_text(edited)
        if transform == "rectify":
            # Nonnegative inputs never reach the changed branch.
            missed = cli(*request, "--values", "[0,1,2]", expect="inconclusive", code=2)
            assert missed["reason"] == "no_mismatch" and missed["values"] == [0, 1, 2]
        if search == "boundaries":
            missed = cli(*request[:-1], "--from-examples", expect="inconclusive", code=2)
            assert missed["reason"] == "no_mismatch" and missed["tested"] == len(examples)
        result = cli(*request, expect="counterexample")
        assert result["search"] == search and "Proof" in result["replayed"]
        if transform == "rectify":
            assert result["values"] == [-1, 0, 1] and result["tested"] == 2
        assert result["roles"] == ["data", "length"] and result["transform"] == transform
        assert result["boundary"]["profile"] == "library" and "trust" not in result
        assert len(result["refutationLock"]) == 64 and result["refutationLock"] != digest
        alias = f"\nconstexpr auto lower_bound = {function};\n"
        check_regression(compiler, result["regression_cpp"], baseline + alias, edited + alias)
        row = result["witness"]
        if search == "examples":
            assert result["origin"] == {"sample": 1}
            assert result["tested"] == result["pairs"] == 2
        elif search == "boundaries":
            assert result["origin"] == {"boundary": 3}
            assert result["tested"] == 4 and result["pairs"] == tested
        assert row["kind"] == "cell" and "key" not in row
        return row

    # The common interview input contains only colors. Testing the
    # rectifier on that alphabet alone would also admit a no-op.
    clipped = exercise_edit("clip", "rectify", "rectify",
                            [([-1, 0, 1], [0, 0, 1])], None, 13, 0,
                            "samples[unread] = 0;", "samples[unread] = samples[unread];")
    assert clipped == {"xs": [-1], "kind": "cell", "index": 0, "expected": [0], "observed": -1}

    # Saving the wrong endpoint copies the last value into both slots.
    mirror = exercise_edit("mirror", "mirror_samples", "reverse",
                           [([], []), ([-2, 0, 1], [1, 0, -2])], [-2, 1], 7, 0,
                           "saved = values[first];", "saved = values[end];")
    first, last = mirror["xs"]
    assert {first, last} == {-2, 1}
    assert (mirror["index"], mirror["expected"], mirror["observed"]) == (1, [first], last)

    # Of 31 arrays through length two, only 13 contain exclusively 0, 1, 2.
    # Treating 2 as a middle value then leaves the pair [2, 1] unsorted.
    colors = exercise_edit("colors", "sort_codes", "sort-012",
                           [([2, 0, 1, 0], [0, 0, 1, 2]), ([], [])], [-1, 0, 1, 2, 3], 13, 18,
                           "values[scan] < 2", "values[scan] <= 2")
    assert colors["xs"] == [2, 1]
    assert (colors["index"], colors["expected"], colors["observed"]) == (0, [1], 2)

    # A rotation must wrap to the old first value. Keeping the old last
    # value instead only fails when the two ends differ.
    turn = exercise_edit("turn", "rotate_left", "rotate-left",
                         [([], []), ([4, -2, 1], [-2, 1, 4])], None, 2, 0,
                         "line[dst] = first;", "line[dst] = line[dst];", search="examples")
    assert turn["xs"] == [4, -2, 1]
    assert (turn["index"], turn["expected"], turn["observed"]) == (2, [4], 1)

    # Right-to-left traversal consumes the updated neighbor, propagating
    # the last 1 all the way to cell 0 instead of comparing 3 with 2.
    pair = exercise_edit("pair", "pair_min", "pair-min",
                         [([], []), ([3, 2, 1], [2, 1, 1])], None, 2, 0,
                         "for (int i = 0; i < n - 1; ++i)",
                         "for (int i = n - 2; i >= 0; --i)", search="examples")
    assert pair == dict(xs=[3, 2, 1], kind="cell", index=0, expected=[2], observed=1)

    # The reviewed example has no ties. A boundary input distinguishes
    # a strict rise from a nondecreasing pair.
    rise = exercise_edit("rise", "mark_rise", "mark-rise",
                         [([1, 0, 2, 1], [0, 1, 0, 0])], None, 10, 0,
                         "if (data[i] < data[i + 1]) data[i] = 1;",
                         "if (data[i] <= data[i + 1]) data[i] = 1;", search="boundaries")
    assert rise == dict(xs=[7, 7], kind="cell", index=0, expected=[0], observed=1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
