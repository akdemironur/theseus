"""Infer and check strict records and ties against a caller's starting record."""
import itertools
import json
import operator
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


OPS = {"record-high": operator.gt, "record-low": operator.lt,
       "record-high-or-tie": operator.ge, "record-low-or-tie": operator.le}


def predict(name, xs, key):
    # Test every earlier value, independently of the running-extremum loop.
    return sum(all(OPS[name](x, prior) for prior in [key, *xs[:i]]) for i, x in enumerate(xs))


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/records"
    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    interview = ["spec", "--infer-records"]
    initial = cli(*interview)
    assert initial["decision"] == "ambiguous" and initial["considered"] == len(OPS)
    assert set(initial["candidates"]) == set(OPS) and "arguments" not in initial
    q = initial["question"]
    assert (q["xs"], q["key"], q["maxRemaining"]) == ([0, 0, 1], 0, 1)
    assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
        (predict(name, q["xs"], q["key"]), [name]) for name in OPS)
    shutil.copyfile(project / cases.name, cases)
    first, second = json.loads(cases.read_text())
    assert first == dict(xs=q["xs"], key=0, expected=1)
    assert second == dict(xs=[4, 1, 2, 4], key=0, expected=1)
    wide = cli("spec", "--infer-keyed", *examples)
    assert wide["decision"] == "unique" and wide["candidates"] == ["record-high"]
    for extra in [["--infer-transition"], ["--infer-records"], ["--contract", "record-high"]]:
        cli(*interview, *extra, expect="invalid_input", code=1)

    # Only one new high, but two high-or-tie hits, three rises and four values above zero.
    cases.write_text(json.dumps([second]))
    for other in ["record-high-or-tie", "count-rises", "count-gt"]:
        error = cli("spec", "--contract", other, *examples, expect="inconsistent", code=1)
        assert error["index"] == 0
    cases.write_text('[{"xs":[2,2],"key":1,"expected":1}]')
    assert cli(*interview, *examples)["candidates"] == ["record-high"]
    cases.write_text('[{"xs":[],"key":0,"expected":null}]')
    assert cli(*interview, *examples, expect="inconsistent", code=1)["index"] == 0

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "records.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    lo, hi = -2**31, 2**31 - 1
    inputs = [([], -7), ([4, 1, 2, 4], 0), ([-4, -1, -2, -4], 0),
              ([hi, lo, lo, hi], lo), ([lo, hi, hi, lo], hi)]
    for name in OPS:
        rows = [dict(xs=q["xs"], key=q["key"], expected=predict(name, q["xs"], q["key"]))]
        cases.write_text(json.dumps(rows))
        choice = cli(*interview, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples]
        triples = [dict(xs=xs, key=0, expected=predict(name, xs, 0))
                   for xs in itertools.product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        explicit = cli("spec", *choice["arguments"])
        assert choice["objective"] == explicit["objective"]
        rows += [dict(xs=xs, key=k, expected=predict(name, xs, k)) for xs, k in inputs]
        cases.write_text(json.dumps(rows))
        fn = name.replace("-", "_")
        result = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
        contract = result["contract"]
        roles = ["data", "length", "key"] if "high" in name else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles and contract["keyRole"] == "record"
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
        proof = (root / "verification" / fn / "Proof.lean").read_text()
        assert "theorem Audit.recordAt" in proof and "theorem Audit.recordBatches" in proof
        cli("check", "--target", fn, expect="checked")

    # Without any examples, a different tie policy must still fail in the proof.
    cli("start", "--target", "wrong", "--function", "record_high",
        "--contract", "record-high-or-tie", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    # Updating the record on a miss changes the computation into a rise count.
    target = ["--target", "record_high"]
    reference = cli("start", "--target", "draft", "--function", "record_high",
                    "--contract", "count-rises", "--preview", expect="preview")
    draft = root / "rises.lean"
    draft.write_text(reference["spec"])
    diff = cli("diff-query", "--before", "verification/record_high/Spec.lean",
               "--after", draft, expect="query_changed", code=1)
    assert diff["domain"] == "same" and diff["returnComparison"] == "different"
    assert diff["returnWitness"] == dict(xs=[1, 0, 1], key=0, before=1, after=2)
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "record.json", expect="packed")
    original = source.read_text()
    branch = "if (p[i] > best) {\n            best = p[i];\n            ++count;\n        }"
    assert original.count(branch) == 1
    edited = original.replace(branch, "if (p[i] > best) ++count;\n        best = p[i];")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-boundaries", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    witness = result["witness"]
    xs, key = witness["xs"], witness["key"]
    assert witness["expected"] == predict("record-high", xs, key) != witness["observed"]
    assert witness["observed"] == sum(x > y for x, y in zip(xs, [key, *xs]))
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "record.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == witness and replayed["trust"]["replay"] == "empty-kernel"
    alias = "\nconstexpr auto lower_bound = record_high;\n"
    check_regression(compiler, result["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
