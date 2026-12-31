"""Find and replay wrong returns and wrong writes against locked in-place contracts."""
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
    fixture = sdk / "examples/terminal/transform"
    source = root / "transform.cpp"
    baseline = (fixture / source.name).read_text()
    source.write_text(baseline)
    shutil.copyfile(fixture / "cases.json", root / "cases.json")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    def change(old, new):
        assert old in baseline
        source.write_text(baseline.replace(old, new, 1))

    def snapshot(folder):
        return {p: p.read_bytes() for p in folder.rglob("*") if p.is_file()}

    def lock(target, function, *args):
        cli("start", "--target", target, "--function", function, *args, expect="generated")
        digest = cli("lock", "--target", target, expect="locked")["lock"]
        return ["refute-transform", "--target", target, "--expect-lock", digest]

    def refute(request, *args):
        report = cli(*request, *args, expect="counterexample")
        assert report["boundary"]["profile"] == "library" and "trust" not in report
        assert len(report["refutationLock"]) == 64 and report["refutationLock"] != request[-1]
        function = {"compact": "drop_code", "split": "split_below",
                    "limit": "keep_below", "distinct": "split_unequal"}[report["target"]]
        alias = f"\nconstexpr auto lower_bound = {function};\n"
        check_regression(compiler, report["regression_cpp"], baseline + alias, source.read_text() + alias)
        return report

    def inconclusive(request, *args):
        report = cli(*request, *args, "--out", "unconfirmed", expect="inconclusive", code=2)
        assert not (root / "unconfirmed").exists()
        assert not ({"refutationLock", "witness", "trust", "regression_cpp"} & report.keys())

    compact = lock("compact", "drop_code", "--infer-transform", "--examples", "cases.json")
    folder = root / "verification/compact"
    # A refutation uses the locked requirement, even with a broken working proof
    # and a changed interview file.
    (folder / "Proof.lean").write_text("import Spec\ntheorem unfinished : (\n")
    (root / "cases.json").write_text("[]")
    before = snapshot(folder)
    spec = folder / "Spec.lean"
    cli(*compact[:-2], expect="invalid_input", code=1)
    for option in (["--fuel", "1025"], ["--values", "[0,0]"],
                   ["--max-length", "8"], ["--from-examples", "--values", "[0]"],
                   ["--from-examples", "--max-length", "1"], ["--from-boundaries", "--values", "[0]"],
                   ["--from-boundaries", "--from-examples"], ["--from-boundaries", "--max-length", "3"],
                   ["--from-boundaries", "--from-boundaries"], ["--proofs", '["a"]']):
        cli(*compact, *option, expect="invalid_input", code=1)
    cli(*compact[:-1], "0" * 64, expect="stale", code=1)
    spec.write_bytes(before[spec] + b"-- changed\n")
    cli(*compact, expect="stale", code=1)
    spec.write_bytes(before[spec])
    change("int read = 0;", "int unused = 0; int read = 0;")
    cli(*compact, expect="unsupported", code=1)
    source.write_text(baseline)
    inconclusive(compact, "--max-length", "1")
    good = cli(*compact, "--from-boundaries", expect="inconclusive", code=2)
    assert good["reason"] == "no_mismatch" and good["tested"] == good["pairs"] == 9
    assert good["search"] == "boundaries" and "origin" not in good

    change("values[read] != code", "values[read] == code")
    inconclusive(compact, "--fuel", "1")
    singleton = ["--max-length", "1", "--values", "[-2]"]
    boundary = refute(compact, *singleton)
    assert boundary["roles"] == ["data", "length", "key"]
    edit, = boundary["operatorChanges"]
    assert edit["before"] == "values[read] != code" and edit["after"] == "values[read] == code"
    row = boundary["witness"]
    assert (row["xs"], row["key"], row["kind"]) == ([-2], -2, "boundary")
    assert (row["expected"], row["observed"]) == (0, 1)

    # The size and entire kept prefix remain correct. Only the discarded
    # cell changes, violating the required untouched suffix.
    change("++kept;\n        }", "++kept;\n        } else { values[read] = 7; }")
    out = root / "evidence"
    cell = refute(compact, *singleton, "--out", out.name)
    row = cell["witness"]
    assert (row["xs"], row["key"], row["kind"]) == ([-2], -2, "cell")
    assert (row["index"], row["expected"], row["observed"]) == (0, [-2], 7)
    assert cell["refutationLock"] != boundary["refutationLock"]
    evidence = snapshot(out)
    assert out / "Proof.lean" in evidence and out / "contract.lock.json" in evidence
    cli(*compact, *singleton, "--out", out.name, expect="invalid_input", code=1)
    replay = cli("verify", "--target", "compact", "--bundle", out.name,
                 "--expect-lock", cell["refutationLock"], expect="verified")
    assert "Proof" in replay["replayed"] and "trust" not in replay
    assert snapshot(out) == evidence and snapshot(folder) == before

    # The pivot comes first. The unmodified partition may reorder the
    # right side (e.g. [0, 1, -1] at pivot 0 becomes [-1, 1, 0]).
    source.write_text(baseline)
    split = lock("split", "split_below", "--transform", "partition-lt")
    cli(*split, "--from-examples", expect="invalid_input", code=1)
    inconclusive(split, "--max-length", "3", "--values", "[-1,0,1]")
    change("values[scan] < pivot", "values[scan] <= pivot")
    inclusive = refute(split, *singleton)
    assert inclusive["roles"] == ["key", "data", "length"]
    row = inclusive["witness"]
    assert (row["xs"], row["key"], row["kind"]) == ([-2], -2, "boundary")
    assert (row["expected"], row["observed"]) == (0, 1)

    # With the split unchanged, duplicate the smaller value instead of
    # moving the saved larger value back. No order on a side is assumed.
    change("values[scan] = saved;", "values[scan] = values[split];")
    row = refute(split, "--values", "[0,1]", "--max-length", "2")["witness"]
    assert (row["xs"], row["key"], row["kind"]) == ([1, 0], 1, "cell")
    assert (row["index"], row["expected"], row["observed"]) == (1, [1], 0)

    # The same predicate can now compact. Include the pivot in error and
    # keep the search alphabet separate from the repeated interview cells.
    source.write_text(baseline)
    limit = lock("limit", "keep_below", "--transform", "keep-lt")
    change("values[read] < pivot", "values[read] <= pivot")
    found = refute(limit, "--max-length", "1")
    assert found["values"] == [0, 1, 2] and found["pairs"] == 12
    assert found["witness"] == {"xs": [0], "key": 0, "kind": "boundary",
                                "expected": 0, "observed": 1}

    # A non-equality test can also partition. Check a sample-bearing lock
    # and the generated complementary equality proof for a bad split.
    source.write_text(baseline)
    (root / "cases.json").write_text(json.dumps([
        {"xs": [1, 0, 2, 1], "key": 1, "after": [2, 0, 1, 1], "expected": 2}]))
    distinct = lock("distinct", "split_unequal", "--infer-transform", "--examples", "cases.json")
    change("values[scan] != pivot", "values[scan] == pivot")
    found = refute(distinct, *singleton)
    assert found["transform"] == "partition-ne"
    assert found["witness"] == {"xs": [-2], "key": -2, "kind": "boundary",
                                "expected": 0, "observed": 1}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
