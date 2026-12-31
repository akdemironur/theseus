"""Infer an extremum index and refute a change in tie policy."""
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


OPS = {"argmin-first": min, "argmin-last": min, "argmax-first": max, "argmax-last": max}


def predict(name, xs):
    if not xs:
        return 0
    value = OPS[name](xs)
    return xs.index(value) if name.endswith("-first") else len(xs) - 1 - xs[::-1].index(value)


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    interview = ["spec", "--infer-arg-extremum"]
    initial = cli(*interview, expect="suggestions")
    assert initial["decision"] == "ambiguous" and initial["considered"] == len(OPS)
    assert set(initial["candidates"]) == set(OPS) and "arguments" not in initial
    q = initial["question"]
    assert q["xs"] == [0, 1, 0, 1] and "key" not in q and q["maxRemaining"] == 1
    assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
        (predict(name, q["xs"]), [name]) for name in OPS)

    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    # A unique minimum says nothing about which minimum wins a tie.
    cases.write_text('[{"xs":[3,-2,1],"expected":1}]')
    partial = cli(*interview, *examples, expect="suggestions")
    assert partial["decision"] == "ambiguous" and "arguments" not in partial
    assert set(partial["candidates"]) == {"argmin-first", "argmin-last"}
    cases.write_text('[{"xs":[],"expected":1}]')
    assert cli(*interview, *examples, expect="inconsistent", code=1)["index"] == 0

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "extrema.cpp"
    original = (base / "examples/terminal/extrema" / source.name).read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    lo, hi = -2**31, 2**31 - 1
    for name in OPS:
        rows = [dict(xs=q["xs"], expected=predict(name, q["xs"]))]
        cases.write_text(json.dumps(rows))
        choice = cli(*interview, *examples, expect="suggestions")
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples]
        triples = [dict(xs=xs, expected=predict(name, xs)) for xs in itertools.product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        explicit = cli("spec", *choice["arguments"], expect="suggestions")
        assert explicit["objective"] == choice["objective"]
        fn = name.replace("-", "_")
        rows += [dict(xs=xs, expected=predict(name, xs)) for xs in
                 [[], [lo], [hi, hi], [1, -4, 2, -4, 3], [lo, hi, hi, lo], [3, 0, 1, -1]]]
        cases.write_text(json.dumps(rows))
        result = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
        contract = result["contract"]
        roles = ["data", "length"] if name.startswith("argmin") else ["length", "data"]
        assert contract["name"] == name and contract["roles"] == roles
        assert "theorem Audit.extremal" in (root / "verification" / fn / "Proof.lean").read_text()
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
        cli("check", "--target", fn, expect="checked")

    # Without samples the proof must still distinguish < and <=.
    cli("start", "--target", "wrong", "--function", "argmin_first",
        "--contract", "argmin-last", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    target = ["--target", "argmin_first"]
    digest = cli("lock", *target, expect="locked")["lock"]
    condition = "p[i] < p[best]"
    assert original.count(condition) == 1
    edited = original.replace(condition, "p[i] <= p[best]")
    source.write_text(edited)
    result = cli("check-change", *target, "--expect-lock", digest, "--from-boundaries",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    witness = result["witness"]
    xs = witness["xs"]
    assert witness["expected"] == predict("argmin-first", xs) < predict("argmin-last", xs) == witness["observed"]
    alias = "\nconstexpr auto lower_bound = argmin_first;\n"
    check_regression(compiler, result["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
