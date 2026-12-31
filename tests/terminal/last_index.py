"""Infer and prove a last-match lookup, then refute keeping only the first hit."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


SOURCE = """int last_valid(const int *p, int n, int key) {
    int last = -1;
    for (int i = 0; i < n; ++i)
        if (p[i] >= 0 && p[i] <= key) last = i;
    return last;
}
"""


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    cases = root / "cases.json"
    interview = ["spec", "--infer-index", "[0]", "--examples", cases.name]
    # Singletons fix the predicate but cannot decide which occurrence to return.
    rows = [dict(xs=xs, key=k, expected=i) for xs, k, i in [
        ([], 0, -1), ([-1], 1, -1), ([0], 0, 0), ([1], 0, -1), ([1], 1, 0), ([0], 1, 0)]]
    cases.write_text(json.dumps(rows))
    pending = cli(*interview, expect="suggestions")
    assert pending["decision"] == "ambiguous" and pending["question"]["maxRemaining"] == 1
    assert {s["name"] for s in pending["scans"]} == {"index-where", "last-index-where"}
    rows.append(dict(xs=[1, 1], key=1, expected=1))
    cases.write_text(json.dumps(rows))
    choice = cli(*interview, expect="suggestions")
    assert choice["decision"] == "unique"
    assert choice["arguments"] == ["--last-index-where", '[[">=",0],["<=","key"]]', "--examples", cases.name]

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "lookup.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    target = ["--target", "lookup"]
    start = cli("start", *target, "--function", "last_valid", *choice["arguments"], expect="generated")
    contract = start["contract"]
    assert contract["name"] == "last-index-where" and contract["slots"] == 5
    assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)
    cases.unlink()
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    verified = cli("trust", *approved, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"

    edited = SOURCE.replace("if (p[i]", "if (last == -1 && p[i]")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-boundaries", expect="refuted", code=1)
    assert result["search"] == "boundaries" and result["reviewedLock"] == digest != result["lock"]
    assert result["trust"]["replay"] == "empty-kernel"
    witness = result["witness"]
    x, y = witness["xs"]
    assert 0 <= x == y <= witness["key"]
    assert witness["expected"] == 1 and witness["observed"] == 0
    alias = "\nconstexpr auto lower_bound = last_valid;\n"
    check_regression(compiler, result["regression_cpp"], SOURCE + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
