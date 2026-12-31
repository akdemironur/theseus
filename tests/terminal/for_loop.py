"""Prove scoped and external for-loop cursors, then refute a skipped element."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """int count_equal(const int *p, int n, int key) {
    int count = 0;
    for (int i = 0; i < n; ++i) {
        if (p[i] == key) ++count;
    }
    return count;
}

int trailing(const int *p, int n, int key) {
    int age = 0;
    for (int i = 0; i < n; i++) {
        if (p[i] == key) age = 0;
        else age += 1;
    }
    return age;
}

int longest(const int *p, int n, int key) {
    int streak = 0;
    int best = 0;
    for (int i = 0; i < n; i += 1) {
        if (p[i] == key) {
            streak++;
            if (streak > best) best = streak;
        } else streak = 0;
    }
    return best;
}

int maximum(const int *p, int n, int seed) {
    int best = seed;
    for (int i = 0; i < n; ++i) {
        if (p[i] > best) best = p[i];
    }
    return best;
}

int consumed(const int *p, int n, int key) {
    int count = 0;
    int i = 0;
    while (i < n) if (p[i++] == key) count++;
    return count;
}

int first_match(const int *p, int n, int key) {
    int i = 0;
    for (; i < n && p[i] != key; ++i) {}
    return i;
}
"""


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (run.returncode, result["status"]) == (code, expect), str(result)[:3000]
        return result

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "loops.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # The statement rule cannot discard an increment used as an index.
    cli("start", "--target", "consumed", "--function", "consumed",
        "--contract", "count-equal", expect="unsupported", code=1)

    cases = root / "cases.json"
    inputs = [([1, 1], 1), ([], -7), ([7, 1, 1, -2, 1, 9], 1)]
    equal = '[["==","key"]]'
    queries = [
        ("count_equal", "count-equal", 5, [2, 0, 3]),
        ("trailing", "since-last-where", 5, [0, 0, 1]),
        ("longest", "longest-run-where", 6, [2, 0, 2]),
        ("maximum", "seeded-max", 5, [1, -7, 9]),
        ("first_match", "find-where", 4, [0, 0, 1]),
    ]
    for function, name, slots, answers in queries:
        cases.write_text(json.dumps([dict(xs=xs, key=k, expected=a) for (xs, k), a in zip(inputs, answers)]))
        intent = ["--" + name, equal] if name.endswith("-where") else ["--contract", name]
        target = ["--target", function]
        start = cli("start", *target, "--function", function, *intent,
                    "--examples", cases.name, expect="generated")
        contract = start["contract"]
        assert contract["name"] == name and contract["slots"] == slots
        assert contract["roles"] == ["data", "length", "key"] and contract["examples"] == len(inputs)
        cli("check", *target, expect="checked")

    cases.unlink()
    target = ["--target", "count_equal"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    trusted = cli("trust", *approved, expect="verified")
    assert trusted["lock"] == digest and trusted["trust"]["replay"] == "empty-kernel"

    # Change only the first loop's increment. Both singleton deletions agree.
    source.write_text(SOURCE.replace("i < n; ++i)", "i < n; i = i + 2)", 1))
    changed = cli("check-change", *approved, "--from-examples", expect="refuted", code=1)
    assert changed["reviewedLock"] == digest != changed["lock"]
    assert changed["search"] == "examples" and changed["origin"]["sample"] == 0
    assert changed["witness"] == dict(xs=[1, 1], key=1, expected=2, observed=1)
    assert changed["trust"]["replay"] == "empty-kernel"
    assert changed["trust"]["translation"] == changed["translation"] != trusted["trust"]["translation"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
