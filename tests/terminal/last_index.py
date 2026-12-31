"""Infer and prove a last-match lookup, then refute keeping only the first hit."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


def exercise(root, exe):
    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    shutil.copytree(base / "examples/terminal/lookup", root)
    source = root / "lookup.cpp"
    original = source.read_text()
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    env = dict(os.environ, PATH=f"{Path(compiler).parent}{os.pathsep}{os.environ['PATH']}")

    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, env=env, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    def follow(mode, cases, counts):
        # Follow each question in the guide before importing any C++.
        answers = root / "answers.json"
        rows = json.loads(cases.read_text())
        assert len(rows) == len(counts)
        for i, count in enumerate(counts):
            args = ["--examples", answers.name] if i else []
            step = cli("spec", mode, "[0]", *args, expect="suggestions")
            assert step["decision"] == "ambiguous" and len(step["scans"]) == count
            q = step["question"]
            assert (q["xs"], q["key"]) == (rows[i]["xs"], rows[i]["key"])
            answers.write_text(json.dumps(rows[:i+1]))
        choice = cli("spec", mode, "[0]", "--examples", cases.name, expect="suggestions")
        assert choice["decision"] == "unique" and choice["considered"] == counts[0]
        assert choice["arguments"] == ["--last-index-where", '[[">=",0],["<=","key"]]', "--examples", cases.name]
        return choice

    # The four signed-index answers still admit eight options in the wider family.
    choice = follow("--infer-index", root / "cases.json", [156, 39, 8, 3])
    pending = cli("spec", "--infer-where", "[0]", "--examples", "cases.json", expect="suggestions")
    assert len(pending["scans"]) == 8 and pending["question"] is not None
    assert "arguments" not in pending
    cases = root / "intent.json"
    inferred = follow("--infer-where", cases, [936, 70, 16, 2])
    assert inferred["objective"] == choice["objective"] and inferred["domain"] == choice["domain"]

    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=root, env=env, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=root, env=env, check=True)
    target = ["--target", "lookup"]
    start = cli("start", *target, "--function", "last_valid", *inferred["arguments"], expect="generated")
    contract = start["contract"]
    assert contract["name"] == "last-index-where" and contract["slots"] == 5
    assert contract["objective"] == choice["objective"] and contract["examples"] == 4
    # Both functions implement the same filter and miss convention.
    # Their result and private-slot requirements differ.
    cli("start", "--target", "first", "--function", "first_valid",
        "--index-where", choice["arguments"][1], expect="generated")
    cli("check", "--target", "first", expect="checked")
    diff = cli("diff-query", "--before", "verification/lookup/Spec.lean",
               "--after", "verification/first/Spec.lean", expect="query_changed", code=1)
    assert diff["domain"] == "same" and diff["slotDelta"] == -1
    assert [c["index"] for c in diff["exampleConflicts"]] == [0, 2]
    pair = diff["returnWitness"]
    assert pair["xs"] == [0, 0] and (pair["before"], pair["after"]) == (1, 0)
    assert source.read_text() == original
    cases.unlink()
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    verified = cli("trust", *approved, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"

    condition = "if (p[i] >= 0 && p[i] <= key) last = i;"
    assert original.count(condition) == 1
    edited = original.replace(condition, condition.replace("if (", "if (last == -1 && "))
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-boundaries", expect="refuted", code=1)
    assert result["search"] == "boundaries" and result["reviewedLock"] == digest != result["lock"]
    assert result["trust"]["replay"] == "empty-kernel"
    witness = result["witness"]
    x, y = witness["xs"]
    assert 0 <= x == y <= witness["key"]
    assert witness["expected"] == 1 and witness["observed"] == 0
    alias = "\nconstexpr auto lower_bound = last_valid;\n"
    check_regression(compiler, result["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve() / "lookup", Path(sys.argv[1]).resolve(strict=True))
