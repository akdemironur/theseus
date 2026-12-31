"""Distinguish three run lengths from a count, then refute a missing reset."""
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
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "runs.cpp"
    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    sample_dir = base / "examples/terminal/streaks"
    original = (sample_dir / "streaks.cpp").read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    cases = root / "cases.json"
    band = '[[">=",0],["<=","key"]]'
    rows = json.loads((sample_dir / "singletons.json").read_text())
    cases.write_text(json.dumps(rows))
    pending = cli("spec", "--infer-run", "[0]", "--examples", cases.name, expect="suggestions")
    assert len(pending["scans"]) == 4 and pending["question"]["maxRemaining"] == 1
    assert pending["question"]["xs"] == [-1, 0, 0, -1, 0] and pending["question"]["key"] == 0
    # The valid stretches have lengths 1, 3 and 2, for a total of 6.
    for name, function, answer, slots in [("prefix-where", "leading", 1, 4),
                                         ("suffix-where", "trailing", 2, 5),
                                         ("longest-run-where", "longest_valid", 3, 6),
                                         ("count-where", "total_valid", 6, 5)]:
        sample = dict(xs=[0, -1, 1, 0, 1, 2, 0, 0], key=1, expected=answer)
        cases.write_text(json.dumps([*rows, sample]))
        choice = cli("spec", "--infer-run", "[0]", "--examples", cases.name, expect="suggestions")
        assert choice["decision"] == "unique" and choice["considered"] == 312
        assert choice["arguments"] == ["--" + name, band, "--examples", cases.name]
        start = cli("start", "--target", function, "--function", function,
                    *choice["arguments"], expect="generated")
        assert start["contract"]["objective"] == choice["objective"]
        assert start["contract"]["slots"] == slots
    cases.unlink()
    for name in ("leading", "longest_valid", "total_valid"):
        cli("check", "--target", name, expect="checked")

    # With no examples, only the proof can detect a swapped contract.
    cli("start", "--target", "wrong", "--function", "trailing", "--prefix-where", band,
        expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "trailing"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    verified = cli("trust", *approved, expect="verified")
    assert verified["lock"] == digest and verified["trust"]["replay"] == "empty-kernel"
    assert original.count("else len = 0;") == 1
    edited = original.replace("        else len = 0;\n", "")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-boundaries", expect="refuted", code=1)
    assert result["search"] == "boundaries" and result["reviewedLock"] == digest != result["lock"]
    assert result["trust"]["replay"] == "empty-kernel"
    witness = result["witness"]
    valid = [0 <= x <= witness["key"] for x in witness["xs"]]
    assert witness["expected"] == valid[::-1].index(False) < sum(valid) == witness["observed"]
    alias = "\nconstexpr auto lower_bound = trailing;\n"
    check_regression(compiler, result["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
