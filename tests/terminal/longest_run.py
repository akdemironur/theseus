"""Prove a longest streak and refute dropping its reset between runs."""
from itertools import groupby
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """int longest(const int *p, int n, int key) {
    int i = 0;
    int streak = 0;
    int best = 0;
    while (i < n) {
        if (p[i] == key) {
            ++streak;
            if (streak > best) best = streak;
        } else streak = 0;
        ++i;
    }
    return best;
}
"""


def check_difference(witness, before, after):
    xs, key = witness["xs"], witness["key"]
    longest = max((len(list(group)) for x, group in groupby(xs) if x == key), default=0)
    assert len(xs) >= 3 and witness[before] == longest < xs.count(key) == witness[after], witness


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:3000]
        return result

    lo, hi = -2**31, 2**31 - 1
    rows = [dict(xs=[], key=0, expected=0), dict(xs=[3, 3, 1], key=9, expected=0),
            dict(xs=[5, 5, 5], key=5, expected=3),
            dict(xs=[7, 7, 2, 7, 7, 7, 2, 7], key=7, expected=3),
            dict(xs=[lo, hi, lo, lo], key=lo, expected=2),
            dict(xs=[hi, hi, lo, hi, hi], key=hi, expected=2)]
    cases = root / "cases.json"
    equal = '[["==","key"]]'
    flag = "--longest-run-where"
    intent = [flag, equal, "--examples", cases.name]
    cli("spec", flag, "[]", expect="invalid_input", code=1)
    cli("spec", flag, equal, "--count-where", equal, expect="invalid_input", code=1)
    cases.write_text(json.dumps([dict(xs=[0, 2, -1, 1], key=2, expected=2)]))
    cli("spec", flag, '[[">=",0],["<=","key"]]', "--examples", cases.name, expect="suggestions")
    cases.write_text(json.dumps([rows[0], {**rows[3], "expected": 6}]))
    assert cli("spec", *intent, expect="inconsistent", code=1)["index"] == 1
    cases.write_text(json.dumps(rows))
    choice = cli("spec", *intent, expect="suggestions")
    assert choice["decision"] == "explicit" and choice["candidates"] == ["longest-run-where"]

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "streak.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    target = ["--target", "streak"]
    contract = cli("start", *target, "--function", "longest", *intent, expect="generated")["contract"]
    assert contract["name"] == "longest-run-where" and contract["slots"] == 6
    assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)

    # Counting and longest run coincide for every list of at most two elements.
    preview = cli("start", "--target", "count", "--function", "longest", "--count-where", equal,
                  "--preview", expect="preview")
    count = root / "count.lean"
    count.write_text(preview["spec"])
    diff = cli("diff-query", "--before", "verification/streak/Spec.lean", "--after", count,
               expect="query_changed", code=1)
    assert diff["domain"] == "same" and diff["domainWitness"] is None
    assert [row["index"] for row in diff["exampleConflicts"]] == [3, 4, 5]
    check_difference(diff["returnWitness"], "before", "after")

    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    verified = cli("trust", *approved, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"
    cases.unlink()
    source.write_text(SOURCE.replace(" else streak = 0;", ""))
    result = cli("check-change", *approved, "--from-boundaries", expect="refuted", code=1)
    assert result["search"] == "boundaries" and result["reviewedLock"] == digest != result["lock"]
    assert result["trust"]["replay"] == "empty-kernel"
    assert result["trust"]["translation"] == result["translation"] != verified["trust"]["translation"]
    check_difference(result["witness"], "expected", "observed")

    # Follow the SDK example with the CLI's actual suggested arguments.
    sample = exe.parents[1] / "examples/terminal/streaks"
    if exe.parent.parent.name == "build" and exe.parents[2].name == ".lake":
        sample = exe.parents[3] / "examples/terminal/streaks"
    source.write_text((sample / "streaks.cpp").read_text())
    cases.write_text((sample / "cases.json").read_text())
    inferred = cli("spec", "--infer-scan", "[0]", "--examples", cases.name, expect="suggestions")
    assert inferred["decision"] == "unique" and inferred["considered"] == 390
    assert inferred["arguments"] == [flag, '[[">=",0],["<=","key"]]', "--examples", cases.name]
    cli("start", "--target", "sensor", "--function", "longest_valid",
        *inferred["arguments"], expect="generated")
    cli("check", "--target", "sensor", expect="checked")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
