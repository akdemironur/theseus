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
                      *, from_examples=False):
        source.write_text(baseline)
        cases = [dict(xs=xs, after=ys, expected=None) for xs, ys in examples]
        (root / "cases.json").write_text(json.dumps(cases))
        cli("start", "--target", target, "--function", function, "--transform", transform,
            "--examples", "cases.json", expect="generated")
        digest = cli("lock", "--target", target, expect="locked")["lock"]
        request = ["refute-transform", "--target", target, "--expect-lock", digest]
        if from_examples:
            # The source of the inputs is the reviewed spec.
            (root / "cases.json").write_text("not the reviewed samples")
            request.append("--from-examples")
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
        result = cli(*request, expect="counterexample")
        if transform == "rectify":
            assert result["values"] == [-1, 0, 1] and result["tested"] == 2
        assert result["roles"] == ["data", "length"] and result["transform"] == transform
        assert result["boundary"]["profile"] == "library" and "trust" not in result
        assert len(result["refutationLock"]) == 64 and result["refutationLock"] != digest
        alias = f"\nconstexpr auto lower_bound = {function};\n"
        check_regression(compiler, result["regression_cpp"], baseline + alias, edited + alias)
        row = result["witness"]
        if from_examples:
            assert result["search"] == "examples" and result["origin"] == {"sample": 1}
            assert result["tested"] == result["pairs"] == 2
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
                         "line[dst] = first;", "line[dst] = line[dst];", from_examples=True)
    assert turn["xs"] == [4, -2, 1]
    assert (turn["index"], turn["expected"], turn["observed"]) == (2, [4], 1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
