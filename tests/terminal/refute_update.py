"""Refute a changed protected suffix and a wrong update inside the writable prefix."""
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
    source.write_text(baseline)
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    target = ["--target", "stamp"]
    cases = root / "cases.json"
    cases.write_text(json.dumps([dict(key=1, xs=[8, 7, 9], after=[0, 7, 9], expected=None)]))
    started = cli("start", *target, "--function", "index_prefix", "--transform", "index-prefix",
                  "--examples", cases.name, expect="generated")
    contract = started["contract"]
    assert contract["keyRole"] == "limit" and contract["roles"] == ["key", "data", "length"]
    assert contract["modifies"] == "(fun _ k j => (j : Int) < k)"
    digest = cli("lock", *target, expect="locked")["lock"]
    request = ["refute-transform", *target, "--expect-lock", digest]
    cases.write_text("[]")

    def edit(old, new):
        start = baseline.index("void index_prefix(")
        end = baseline.index("\n}", start)
        body = baseline[start:end]
        assert body.count(old) == 1
        source.write_text(baseline[:start] + body.replace(old, new) + baseline[end:])

    def refute(*args):
        report = cli(*request, *args, expect="counterexample")
        assert report["transform"] == "index-prefix" and report["roles"] == contract["roles"]
        assert report["boundary"]["profile"] == "library" and "trust" not in report
        assert report["refutationLock"] != digest and "Proof" in report["replayed"]
        alias = "\nconstexpr auto lower_bound = index_prefix;\n"
        check_regression(compiler, report["regression_cpp"], baseline + alias, source.read_text() + alias)
        return report

    # At limit 1 the prefix is correct, but the next cell must still hold 7.
    edit("cursor < limit", "cursor <= limit")
    outside = refute("--from-examples", "--out", "evidence")
    assert outside["region"] == "preserved" and outside["modifies"] == contract["modifies"]
    assert outside["search"] == "examples" and outside["origin"] == {"sample": 0}
    assert outside["witness"] == {"kind": "cell", "xs": [8, 7, 9], "key": 1,
                                  "index": 1, "expected": [7], "observed": 1}
    replay = cli("verify", *target, "--bundle", "evidence", "--expect-lock",
                 outside["refutationLock"], expect="verified")
    assert "Proof" in replay["replayed"] and "trust" not in replay

    # Writing zero at every selected cell agrees with the sole reviewed
    # example. A limit larger than the buffer exposes the incorrect index.
    edit("data[cursor] = cursor;", "data[cursor] = 0;")
    missed = cli(*request, "--from-examples", expect="inconclusive", code=2)
    assert missed["reason"] == "no_mismatch" and missed["tested"] == 1
    assert not {"witness", "refutationLock", "regression_cpp"} & missed.keys()
    inside = refute("--values", "[3]", "--max-length", "2")
    assert inside["region"] == "updated" and inside["keyRole"] == "limit"
    assert inside["search"] == "bounded" and inside["tested"] == inside["pairs"] == 3
    assert inside["refutationLock"] != outside["refutationLock"]
    assert inside["witness"] == {"kind": "cell", "xs": [3, 3], "key": 3,
                                 "index": 1, "expected": [1], "observed": 0}

    # The directed search finds a different failing input without
    # borrowing a key or value from the reviewed row or the edited body.
    directed = refute("--from-boundaries")
    examples = cli("spec", "--transform", "index-prefix", expect="suggestions")["boundaryExamples"]
    assert directed["search"] == "boundaries" and directed["pairs"] == len(examples) == 11
    assert directed["origin"] == {"boundary": directed["tested"] - 1}
    original = examples[directed["origin"]["boundary"]]
    assert directed["region"] == "updated" and "values" not in directed
    assert original == dict(xs=[7, 8, 9], key=2, after=[0, 1, 9], expected=None)
    assert directed["witness"] == {"kind": "cell", "xs": original["xs"], "key": original["key"],
                                   "index": 1, "expected": [1], "observed": 0}

    # This time the protected region depends on input values, and the
    # scalar comes last. A reversed comparison lowers a value above the floor.
    source.write_text(baseline)
    cases.write_text(json.dumps([dict(xs=[4, -5, -1], key=-1, after=[4, -1, -1], expected=None)]))
    target = ["--target", "floor"]
    started = cli("start", *target, "--function", "clamp_min", "--infer-transform",
                  "--examples", cases.name, expect="generated")
    assert started["contract"]["roles"] == ["data", "length", "key"]
    assert started["contract"]["name"] == "clamp-min"
    floor = cli("lock", *target, expect="locked")["lock"]
    assert baseline.count("if (data[i] < limit)") == 1
    source.write_text(baseline.replace("if (data[i] < limit)", "if (data[i] > limit)"))
    report = cli("refute-transform", *target, "--expect-lock", floor, "--from-examples",
                 expect="counterexample")
    assert report["region"] == "preserved" and report["origin"] == {"sample": 0}
    assert report["witness"] == {"kind": "cell", "xs": [4, -5, -1], "key": -1,
                                 "index": 0, "expected": [4], "observed": -1}
    alias = "\nconstexpr auto lower_bound = clamp_min;\n"
    check_regression(compiler, report["regression_cpp"], baseline + alias, source.read_text() + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
