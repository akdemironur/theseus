"""Prove three unsorted searches and refute an off-by-one edit to the last hit."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


SOURCE = """int first_match(const int *p, int n, int key) {
    int i = 0;
    while (i < n && p[i] != key) ++i;
    return i;
}

int since_last(const int *p, int n, int key) {
    int i = 0;
    int age = 0;
    while (i < n) {
        if (p[i] == key) age = 0;
        else ++age;
        ++i;
    }
    return age;
}

int last_end(const int *p, int n, int key) {
    int i = 0;
    int end = 0;
    while (i < n) {
        if (p[i] == key) end = i + 1;
        ++i;
    }
    return end;
}
"""


def exercise(app, exe):
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    env = dict(os.environ, PATH=f"{Path(compiler).parent}{os.pathsep}{os.environ['PATH']}")
    source = app / "search.cpp"
    source.write_text(SOURCE)
    shutil.copy(Path(__file__).resolve().parents[2] / "examples/terminal/search/CMakeLists.txt", app)
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=app, env=env, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, env=env, check=True)

    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=app, env=env,
                             text=True, capture_output=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert (result["status"], run.returncode) == (expect, code), (args, str(result)[:2500])
        return result

    # First index, trailing misses and one past the last hit, respectively.
    inputs = [([9, -2, 8, -2, 5, 4], -2, (1, 2, 4)), ([3, 1], 7, (2, 2, 0)),
              ([], 0, (0, 0, 0)), ([3, 1, 3], 3, (0, 0, 3))]
    queries = [("first_match", "find-where", 4), ("since_last", "since-last-where", 5),
               ("last_end", "last-end-where", 5)]
    equal = '[["==","key"]]'
    cases = app / "cases.json"
    specs = {}
    for i, (name, kind, slots) in enumerate(queries):
        flag = "--" + kind
        cli("spec", flag, "[]", expect="invalid_input", code=1)
        cli("spec", flag, equal, "--count-where", equal, expect="invalid_input", code=1)
        cases.write_text(json.dumps([dict(xs=[10, -1, 2, 9, 0, 7], key=5, expected=(2, 1, 5)[i])]))
        cli("spec", flag, '[[">=",0],["<=","key"]]', "--examples", cases.name, expect="suggestions")
        rows = [dict(xs=xs, key=key, expected=answers[i]) for xs, key, answers in inputs]
        intent = [flag, equal, "--examples", cases.name]
        for wrong in [None, 0]:
            cases.write_text(json.dumps([{**rows[0], "expected": wrong}]))
            assert cli("spec", *intent, expect="inconsistent", code=1)["index"] == 0
        cases.write_text(json.dumps(rows))
        choice = cli("spec", *intent, expect="suggestions")
        assert choice["decision"] == "explicit" and choice["candidates"] == [kind]
        target = ["--target", name]
        contract = cli("start", *target, "--function", name, *intent, expect="generated")["contract"]
        assert contract["name"] == kind and contract["slots"] == slots
        assert contract["roles"] == ["data", "length", "key"]
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
        specs[name] = app / "verification" / name / "Spec.lean"
        if name != "last_end":
            cli("check", *target, expect="checked")

    # Both comparisons agree on all singleton inputs. Require a real separating list.
    count = cli("start", "--target", "counts", "--function", "first_match",
                "--contract", "count-ne", "--preview", expect="preview")
    specs["count"] = app / "count.lean"
    specs["count"].write_text(count["spec"])
    for other in ["count", "since_last"]:
        diff = cli("diff-query", "--before", specs["first_match"], "--after", specs[other],
                   expect="query_changed", code=1)
        assert diff["domain"] == "same" and diff["domainWitness"] is None
        witness = diff["returnWitness"]
        xs, key = witness["xs"], witness["key"]
        assert len(xs) >= 2 and key in xs
        after = len(xs) - xs.count(key) if other == "count" else xs[::-1].index(key)
        assert witness["before"] == xs.index(key) != after == witness["after"]

    cases.unlink()
    target = ["--target", "last_end"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = ["--expect-lock", digest]
    assert cli("trust", *target, *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    archive = app / "reviewed query.json"
    packed = cli("pack-query", *target, *approved, "--out", archive, expect="packed")
    assert packed["reviewedLock"] == digest and packed["review"] == "statement-only"
    edited = SOURCE.replace("end = i + 1;", "end = i;")
    source.write_text(edited)
    result = cli("check-query", "--function", "last_end", "--from-query", archive,
                 *approved, "--from-examples", expect="refuted", code=1)
    assert result["reviewedLock"] == digest and result["trust"]["replay"] == "empty-kernel"
    assert result["witness"] == dict(xs=[-2], key=-2, expected=1, observed=0)
    # The shared two-version driver calls a function pointer named lower_bound.
    alias = "\nconstexpr auto lower_bound = last_end;\n"
    check_regression(compiler, result["regression_cpp"], SOURCE + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        exercise(Path(root).resolve(), Path(sys.argv[1]).resolve(strict=True))
