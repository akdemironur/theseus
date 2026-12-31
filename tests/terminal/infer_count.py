"""Infer an inclusive range from observations and check its explicit contract."""
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from count_where import SOURCE


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        assert (run.returncode, data["status"]) == (code, expect), (args, str(data)[:1800])
        return data

    cases = root / "cases.json"
    infer = ["spec", "--infer-count", "[0]"]
    for invalid in ["[", "0", "[0,0]", "[0,1,2,3,4]", '["key"]', "[true]",
                    "[-2147483649]", "[2147483648]"]:
        cli("spec", "--infer-count", invalid, expect="invalid_input", code=1)
    cli(*infer, "--infer-count", "[1]", expect="invalid_input", code=1)
    cli(*infer, "--count-where", '[[">=",0]]', expect="invalid_input", code=1)
    largest = cli("spec", "--infer-count", "[-2147483648,-1,1,2147483647]")
    assert largest["considered"] == len(set(largest["filters"])) == 465
    assert all(-(2**31) <= x < 2**31 for x in [*largest["question"]["xs"], largest["question"]["key"]])

    initial = cli(*infer)
    assert initial["decision"] == "ambiguous" and len(set(initial["filters"])) == 78
    question = initial["question"]
    x, = question["xs"]
    key = question["key"]
    ops = {"==": operator.eq, "!=": operator.ne, "<": operator.lt,
           "<=": operator.le, ">": operator.gt, ">=": operator.ge}
    groups = {0: set(), 1: set()}
    for text in initial["filters"]:
        prediction = all(ops[op](x, key if rhs == "key" else rhs) for op, rhs in json.loads(text))
        groups[int(prediction)].add(text)
    assert all(groups.values())
    assert question["answers"] == [dict(expected=n, remaining=len(groups[n])) for n in (0, 1)]
    assert question["maxRemaining"] == max(map(len, groups.values()))
    answer = int(0 <= x <= key)
    cases.write_text(json.dumps([dict(xs=[x], key=key, expected=answer)]))
    refine = [*infer, "--examples", cases.name]
    assert set(cli(*refine)["filters"]) == groups[answer]

    # Key equality has multiple indistinguishable spellings in this grammar.
    cases.write_text(json.dumps([dict(xs=[x], key=0, expected=int(x == 0)) for x in [-1, 0, 1]]))
    tied = cli("spec", "--infer-count", "[]", "--examples", cases.name)
    assert tied["decision"] == "ambiguous" and tied["question"] is None
    assert tied["int32Aliases"]["arguments"] == [
        "--count-where", '[["==","key"]]', "--examples", cases.name]
    assert "arguments" not in tied and "int32Aliases" not in initial
    for impossible in [0, None]:
        cases.write_text(json.dumps([dict(xs=[0], key=0, expected=n) for n in [1, impossible]]))
        assert cli(*refine, expect="inconsistent", code=1)["index"] == 1

    rows = [dict(xs=[x], key=k, expected=int(0 <= x <= k))
            for x, k in [(-1, 1), (0, 0), (0, -1), (1, 1), (0, 1)]]
    cases.write_text(json.dumps(rows))
    result = cli(*refine)
    predicate = '[[">=",0],["<=","key"]]'
    assert result["decision"] == "unique" and result["filters"] == [predicate]
    assert result["countWhere"] == predicate
    assert result["arguments"] == ["--count-where", predicate, "--examples", cases.name]
    assert cli("spec", *result["arguments"])["objective"] == result["objective"]
    assert not (root / ".theseus").exists() and not (root / "verification").exists()

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "readings.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    target = ["--target", "readings"]
    cli("start", *target, "--function", "accepted", *result["arguments"], expect="generated")
    digest = cli("lock", *target, expect="locked")["lock"]
    verified = cli("trust", *target, "--expect-lock", digest, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
