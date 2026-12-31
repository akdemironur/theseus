"""Choose a value or an index, including the domain on empty input."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import arg_extrema
import extrema


VALUES = {"min-value": min, "max-value": max}
NAMES = VALUES.keys() | arg_extrema.OPS.keys()


def predict(name, xs, key=0):
    if name in arg_extrema.OPS:
        return arg_extrema.predict(name, xs)
    if name == "seeded-min":
        return extrema.predict(name, xs, key)
    if xs and all(extrema.LO <= x <= extrema.HI for x in xs):
        return VALUES[name](xs)
    return None


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    interview = ["spec", "--infer-extremum"]
    initial = cli(*interview, expect="suggestions")
    assert initial["decision"] == "ambiguous" and initial["considered"] == len(NAMES)
    assert set(initial["candidates"]) == NAMES and "arguments" not in initial
    q = initial["question"]
    assert q["xs"] == [-2, 4, -2, 4] and "key" not in q and q["maxRemaining"] == 1
    assert sorted((a["expected"], a["contracts"]) for a in q["answers"]) == sorted(
        (predict(name, q["xs"]), [name]) for name in NAMES)
    for extra in [["--infer-extremum"], ["--infer-arg-extremum"], ["--infer-fold"], ["--contract", "min-value"]]:
        cli(*interview, *extra, expect="invalid_input", code=1)
    cli("start", "--target", "bad", "--function", "min_value", "--infer-extremum", expect="invalid_input", code=1)

    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    for expected, names in [(None, VALUES), (0, arg_extrema.OPS)]:
        cases.write_text(json.dumps([dict(xs=[], expected=expected)]))
        partial = cli(*interview, *examples, expect="suggestions")
        assert partial["decision"] == "ambiguous" and set(partial["candidates"]) == set(names)
    for xs, result, status in [([], 0, "inconsistent"), ([-1], None, "inconsistent"),
                               ([0], extrema.LO - 1, "invalid_input"), ([0], extrema.HI + 1, "invalid_input")]:
        cases.write_text(json.dumps([dict(xs=xs, expected=result)]))
        cli("spec", "--contract", "min-value", *examples, expect=status, code=1)

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "extrema.cpp"
    source.write_text((base / "examples/terminal/extrema" / source.name).read_text() + "\n" + extrema.MINIMUM)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    layouts = {"min-value": ["data", "length"], "max-value": ["length", "data"]}
    for name in sorted(NAMES):
        rows = [dict(xs=q["xs"], expected=predict(name, q["xs"]))]
        cases.write_text(json.dumps(rows))
        choice = cli(*interview, *examples, expect="suggestions")
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples]
        if name not in VALUES:
            continue
        inputs = [[], [extrema.LO], [extrema.HI], [-4, -7, -4], [3, 1, 2], [extrema.HI, extrema.LO]]
        rows += [dict(xs=xs, expected=predict(name, xs)) for xs in inputs]
        cases.write_text(json.dumps(rows))
        fn = name.replace("-", "_")
        result = cli("start", "--target", fn, "--function", fn, *choice["arguments"], expect="generated")
        contract = result["contract"]
        assert contract["name"] == name and contract["roles"] == layouts[name]
        assert contract["examples"] == len(rows) and contract["objective"] == choice["objective"]
        folder = root / "verification" / fn
        assert "theorem Audit.sample1 : ¬ allowed []" in (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        assert "theorem Audit.emptyExcluded" in proof and "theorem Audit.extremal" in proof
        assert "theorem Audit.call1 " not in proof and "theorem Audit.call2 " in proof
        cli("check", "--target", fn, expect="checked")

    cli("start", "--target", "wrong", "--function", "min_value", "--contract", "max-value", expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    # A seed covers empty input but also introduces its own signed range requirement.
    before = root / "verification/min_value/Spec.lean"
    for name, fn, domain in [("argmin-first", "argmin_first", "wider"), ("seeded-min", "minimum", "incomparable")]:
        draft = cli("start", "--target", "draft", "--function", fn,
                    "--contract", name, "--preview", expect="preview")
        after = root / "draft.lean"
        after.write_text(draft["spec"])
        diff = cli("diff-query", "--before", before, "--after", after, expect="query_changed", code=1)
        assert diff["domain"] == domain and diff["returnComparison"] == "different"
        assert (diff["reverseDomainWitness"] is not None) == (domain == "incomparable")
        for field in ["returnWitness", "domainWitness", "reverseDomainWitness"]:
            w = diff[field]
            if field == "reverseDomainWitness" and w is None:
                continue
            xs, key = w["xs"], w["key"]
            assert predict("min-value", xs, key) == w["before"] != w["after"] == predict(name, xs, key), w
            assert (None in (w["before"], w["after"])) == (field != "returnWitness")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
