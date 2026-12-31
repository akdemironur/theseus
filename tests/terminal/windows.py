"""Infer, prove and replay fixed-width extrema with checked subtraction and addition."""
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression
from overflow import HI, LO


# Compare a shared addition after the optional eviction with the same
# operations in reverse order. Only the former meets the contract on
# [INT_MAX, 1] at width one.
COMPACT = """
int compact_max(const int *p, int n, int width) {
    int total = 0;
    int best = 0;
    for (int i = 0; i < n; ++i) {
        if (i >= width) total -= p[i - width];
        total += p[i];
        if (i + 1 == width || (i + 1 > width && total > best)) best = total;
    }
    return best;
}
"""
REVERSED = COMPACT.replace("compact_max", "add_first").replace(
    "if (i >= width) total -= p[i - width];\n        total += p[i];",
    "total += p[i];\n        if (i >= width) total -= p[i - width];")


def windows(xs, key):
    """Enumerate slices directly, including the state between eviction and addition."""
    if not 1 <= key <= HI or len(xs) > HI or not all(LO <= x <= HI for x in xs):
        return None, None
    sums = []
    for i, x in enumerate(xs):
        start = max(0, i + 1 - key)
        retained = sum(xs[start:i])
        if not LO <= retained <= HI:
            return None, dict(index=i, accumulator=sum(xs[start-1:i]), operator="-",
                              operand=xs[start-1], exactResult=str(retained), prefix=xs[:i+1])
        total = sum(xs[start:i+1])
        if not LO <= total <= HI:
            return None, dict(index=i, accumulator=retained, operator="+",
                              operand=x, exactResult=str(total), prefix=xs[:i+1])
        if i + 1 >= key:
            sums.append(total)
    return sums, None


def predictions(xs, key):
    sums, _ = windows(xs, key)
    return {name: op(sums, default=0) if sums is not None else None
            for name, op in [("window-max", max), ("window-min", min)]}


def explain(row):
    xs, width = row["xs"], row["key"]
    sums, fault = windows(xs, width)
    if fault:
        i = fault["index"]
        start, end = max(0, i + 1 - width), i + (fault["operator"] == "+")
    elif sums:
        start = sums.index(row["expected"])
        end = start + width
    else:
        return None
    values = xs[start:end]
    return dict(start=start, endExclusive=end, values=values, sum=sum(values),
                role="overflow" if fault else "optimum")


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    infer = "--infer-window"
    initial = cli("spec", infer)
    assert initial["decision"] == "ambiguous" and initial["considered"] == 6
    q = initial["question"]
    assert (q["xs"], q["key"], q["maxRemaining"]) == ([0, -1, 0, 4, 0], 2, 1)
    totals = predictions(q["xs"], q["key"])
    answers = {**totals, "window-argmin-first": 0, "window-argmin-last": 1,
               "window-argmax-first": 2, "window-argmax-last": 3}
    assert set(initial["candidates"]) == answers.keys() and "arguments" not in initial
    assert {a["expected"]: a["contracts"] for a in q["answers"]} == {
        answer: [name] for name, answer in answers.items()}
    for extra in [[infer], ["--infer-keyed"], ["--infer-subarray"], ["--contract", "window-max"]]:
        cli("spec", infer, *extra, expect="invalid_input", code=1)
    draft = ["start", "--target", "peak", "--function", "window_max", infer]
    assert cli(*draft, expect="ambiguous_contract", code=1)["question"] == q
    assert not list(root.iterdir())

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    project = base / "examples/terminal/windows"
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "windows.cpp"
    shutil.copyfile(project / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    # A short input can overflow while building a partial window. Conversely
    # both adjacent full sums can fit and the subtraction between them fail.
    inputs = [([2, -3, 1], 2), ([-8, 4, 5, -9], 2), ([], 1), ([HI, LO], 1), ([HI, LO], HI),
              ([4], 0), ([HI, 1], 3), ([-1, HI, 1, -1], 3), ([1, LO, -1, 1], 3), ([0, HI, 1], 2),
              ([-2, -2, -1, -1, -1], -1), ([4, 2, 3, 6], 2), ([1, 2, 1], 2),
              ([1, 2, 4], 3), ([0, LO, -1], 2), ([LO], 1)]
    faults = {i: fault for i, (xs, key) in enumerate(inputs) if (fault := windows(xs, key)[1])}
    for name in totals:
        rows = [dict(xs=xs, key=key, expected=predictions(xs, key)[name]) for xs, key in inputs]
        if name == "window-max":
            assert json.loads((project / cases.name).read_text()) == rows[:12]
        cases.write_text(json.dumps(rows[:1]))
        choice = cli("spec", infer, *examples)
        assert choice["decision"] == "unique" and choice["candidates"] == [name]
        assert choice["arguments"] == ["--contract", name, *examples] and choice["keyRole"] == "width"
        triples = [dict(xs=xs, key=2, expected=predictions(xs, 2)[name])
                   for xs in product([-1, 0, 1], repeat=3)]
        cases.write_text(json.dumps(triples))
        assert cli("spec", *choice["arguments"])["objective"] == choice["objective"]
        for i in [3, 4, 5, 6, 7, 8, 9, 10, 14]:
            wrong = 0 if rows[i]["expected"] is None else None
            cases.write_text(json.dumps([dict(rows[i], expected=wrong)]))
            error = cli("spec", *choice["arguments"], expect="inconsistent", code=1)
            entry, = error["predictions"]
            assert error["index"] == 0 and entry["name"] == name
            assert entry["result"] == rows[i]["expected"] and entry.get("overflow") == faults.get(i)
            assert entry.get("window") == explain(rows[i])
        cases.write_text(json.dumps(rows))
        for result in [cli("spec", infer, *examples), cli("spec", *choice["arguments"])]:
            assert result["domain"] == choice["domain"] and result["objective"] == choice["objective"]
            assert result["windows"] == [
                dict(w, sample=i, lemma=f"Audit.window{i}")
                for i, row in enumerate(rows) if (w := explain(row))]
            assert result["exclusions"] == [dict(sample=i, overflow=fault) for i, fault in faults.items()]

        fn = name.replace("-", "_")
        target = ["--target", fn]
        start = cli("start", *target, "--function", fn, infer, *examples, expect="generated")
        contract = start["contract"]
        roles = ["data", "length", "key"] if name == "window-max" else ["key", "data", "length"]
        assert contract["name"] == name and contract["roles"] == roles
        assert contract["windows"] == result["windows"]
        assert contract["keyRole"] == "width" and contract["examples"] == len(rows)
        for flags in [[infer, *examples], ["--infer-keyed", *examples], choice["arguments"]]:
            assert cli("generate", *target, *flags, expect="generated")["created"] == []
        folder = root / "verification" / fn
        spec = (folder / "Spec.lean").read_text()
        proof = (folder / "Proof.lean").read_text()
        assert all(f"theorem Audit.{lemma}" in proof for lemma in ["attained", "optimal", "short"])
        assert "theorem Audit.empty : ReturnsOn [] 1 0" in proof
        for i, row in enumerate(rows):
            assert (f"theorem Audit.sample{i} : ¬ allowed" in spec) == (row["expected"] is None)
            assert (f"theorem Audit.call{i} " in proof) == (row["expected"] is not None)
            if i in faults or 1 <= row["key"] <= len(row["xs"]):
                assert f"theorem Audit.window{i} " in proof
        # Prove a call for any stream within a sensor range.
        with (folder / "Proof.lean").open("a") as stream:
            stream.write("""
example (xs : List Int) (length : xs.length ≤ 2147483647)
    (sensor : ∀ x ∈ xs, -32768 ≤ x ∧ x ≤ 32767) :
    App.ReturnsOn xs 600 (App.objective xs 600) :=
  App.Audit.boundedCall xs 600 (-32768) 32767 length (by decide)
    sensor (by decide) (by decide)
""")
        cli("check", *target, expect="checked")
        (folder / "Proof.lean").write_text(proof)

    delta = cli("diff-query", "--before", root / "verification/window_max/Spec.lean",
                "--after", root / "verification/window_min/Spec.lean", expect="query_changed", code=1)
    assert delta["domain"] == "same" and delta["returnComparison"] == "different"
    witness = delta["returnWitness"]
    expected = predictions(witness["xs"], witness["key"])
    assert expected["window-max"] == witness["before"] != witness["after"] == expected["window-min"]

    cli("start", "--target", "wrong", "--function", "window_max", "--contract", "window-min",
        expect="generated")
    failed = cli("check", "--target", "wrong", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    # Keep the example intact when producing the reviewed archive.
    original = source.read_text()
    source.write_text(original + COMPACT + REVERSED)
    for function in ["compact_max", "add_first"]:
        flags = ["--target", function]
        cli("start", *flags, "--function", function, "--contract", "window-max", expect="generated")
        if function == "compact_max":
            cli("check", *flags, expect="checked")
        else:
            failure = cli("check", *flags, expect="unsupported_automation", code=1)
            assert any("window addition precedes removal" in d["data"] for d in failure["diagnostics"])
    source.write_text(original)

    target = ["--target", "window_max"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    assert cli("trust", *approved, expect="verified")["trust"]["replay"] == "empty-kernel"
    cli("pack-query", *approved, "--out", "window.json", expect="packed")
    # Reversing the comparison preserves initialization and every window
    # sum, but chooses the smaller of the two all-negative candidates.
    assert original.count("if (total > best)") == 1
    edited = original.replace("if (total > best)", "if (total < best)")
    source.write_text(edited)
    result = cli("check-change", *approved, "--from-examples", "--out", "broken",
                 expect="refuted", code=1)
    assert result["trust"]["replay"] == "empty-kernel" and result["reviewedLock"] == digest
    assert result["origin"]["sample"] == 0 and result["origin"]["xs"] == [2, -3, 1]
    assert result["witness"] == dict(xs=[2, -3, 1], key=2, expected=-1, observed=-2)
    source.rename(root / "edited.cpp")
    replayed = cli("replay-query", "--from-query", "window.json", "--expect-lock", digest,
                   "--bundle", "broken", "--expect-bundle-lock", result["lock"],
                   expect="refuted", code=1)
    assert replayed["witness"] == result["witness"] and replayed["trust"]["replay"] == "empty-kernel"
    assert result["window"] == replayed["window"] == explain(result["witness"])
    alias = "\nconstexpr auto lower_bound = window_max;\n"
    check_regression(compiler, replayed["regression_cpp"], original + alias, edited + alias)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
