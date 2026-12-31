"""Infer unseeded pair counts and prove both parameter layouts."""
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


OPS = {"pair-rises": operator.gt, "pair-falls": operator.lt,
       "pair-repeats": operator.eq, "pair-changes": operator.ne,
       "pair-nondecreasing": operator.ge, "pair-nonincreasing": operator.le}


def predict(name, xs):
    return sum(OPS[name](curr, prev) for prev, curr in zip(xs, xs[1:]))


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    interview = ["spec", "--infer-pair-count"]
    initial = cli(*interview, expect="suggestions")
    assert initial["decision"] == "ambiguous" and initial["considered"] == 6
    assert set(initial["candidates"]) == set(OPS) and "arguments" not in initial
    q = initial["question"]
    assert "key" not in q and q["maxRemaining"] == 1
    assert q["xs"] == [1, 1, 1, 1, 1, 0, -1, 0]
    assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
        (predict(name, q["xs"]), [name]) for name in OPS)

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "adjacent.cpp"
    shutil.copyfile(base / "examples/terminal/adjacent" / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    cases = root / "cases.json"
    inputs = [q["xs"], [], [-1], [-3, -1, -1, -2], [2**31 - 1, -2**31, -2**31]]
    layouts = {"pair-rises": ["data", "length"], "pair-repeats": ["length", "data"]}
    for name in OPS:
        rows = [dict(xs=xs, expected=predict(name, xs)) for xs in inputs]
        cases.write_text(json.dumps(rows))
        choice = cli(*interview, "--examples", cases.name, expect="suggestions")
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, "--examples", cases.name]
        if name in layouts:
            fn = name.replace("-", "_")
            start = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
            contract = start["contract"]
            assert contract["name"] == name and contract["roles"] == layouts[name]
            assert contract["objective"] == choice["objective"] and contract["examples"] == len(rows)
            cli("check", "--target", fn, expect="checked")

    # With no examples the proof itself must rule out counting ties as rises.
    cli("start", "--target", "wrong", "--function", "pair_rises",
        "--contract", "pair-nondecreasing", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
