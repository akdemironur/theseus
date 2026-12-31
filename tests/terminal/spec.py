"""Answer the query interview, then prove a search with the selected domain."""
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def predict(xs, key):
    below = sum(x < key for x in xs)
    equal = xs.count(key)
    above = len(xs) - below - equal
    ordered = sorted(xs) == list(xs)
    return {"count-equal": equal, "count-ne": below + above, "count-lt": below,
            "count-le": below + equal, "count-gt": above, "count-ge": above + equal,
            "lower-bound": below if ordered else None,
            "upper-bound": below + equal if ordered else None}


def exercise(app, exe):
    cases = app / "cases.json"

    def cli(*args, expect="suggestions", code=0):
        result = subprocess.run([exe, *args, "--json"], cwd=app, text=True,
                                capture_output=True, timeout=360)
        assert result.stdout, result.stderr
        data = json.loads(result.stdout)
        assert (result.returncode, data["status"]) == (code, expect), (args, str(data)[:1600])
        return data

    def interview(rows):
        if rows:
            cases.write_text(json.dumps(rows))
            return cli("spec", "--examples", cases)
        return cli("spec")

    def explore(rows, names):
        response = interview(rows)
        assert set(response["candidates"]) == set(names)
        if len(names) == 1:
            assert response["decision"] == "unique"
            return
        assert response["decision"] == "ambiguous"
        question = response["question"]
        xs, key = question["xs"], question["key"]
        assert key == 0 and len(rows) < 2
        groups = {}
        for name in names:
            groups.setdefault(predict(xs, key)[name], []).append(name)
        assert {a["expected"]: a["contracts"] for a in question["answers"]} == groups

        # Check the minimax choice and the shortest-input tie break independently.
        def cost(probe):
            predictions = predict(probe, 0)
            answers = [predictions[n] for n in names]
            return max(answers.count(a) for a in answers), len(probe)
        assert (question["maxRemaining"], len(xs)) == cost(xs) == min(
            cost(probe) for n in range(1, 5)
            for probe in itertools.product((-1, 0, 1), repeat=n))
        for expected, group in groups.items():
            explore(rows + [dict(xs=xs, key=key, expected=expected)], group)

    explore([], list(predict([], 0)))
    row = dict(xs=[1, 2, 2, 3, 3, 3], key=2, expected=1)
    for invalid in [[], [dict(xs=[], key=0)], [{**row, "extra": True}],
                    [{**row, "key": 2**31}], [{**row, "xs": [-2**31 - 1]}],
                    [{**row, "expected": False}], [{**row, "xs": [0] * 17}], [row] * 33]:
        cases.write_text(json.dumps(invalid))
        cli("spec", "--examples", cases, expect="invalid_input", code=1)
    cases.write_text(json.dumps([row, {**row, "expected": 2}]))
    conflict = cli("spec", "--examples", cases, expect="inconsistent", code=1)
    assert conflict["index"] == 1 and len(conflict["predictions"]) == 2

    # Repeated values on a sorted slice cannot separate these two contracts.
    ambiguity = interview([row])
    assert ambiguity["candidates"] == ["count-lt", "lower-bound"]
    q = ambiguity["question"]
    assert len(q["xs"]) == 2 and q["xs"][0] > q["xs"][1]
    args = ["start", "--function", "lower_bound", "--target", "bounds", "--examples", cases]
    assert cli(*args, expect="ambiguous_contract", code=1)["question"] == q
    cli(*args, "--contract", "upper-bound", expect="inconsistent", code=1)
    assert not (app / ".theseus").exists() and not (app / "verification").exists()

    rows = [row, dict(xs=q["xs"], key=q["key"], expected=None),
            dict(xs=[-2**31, -3, -3, 2**31 - 1], key=-3, expected=1)]
    assert interview(rows)["candidates"] == ["lower-bound"]
    src = Path(__file__).resolve().parents[2] / "examples/terminal/search"
    for name in ["CMakeLists.txt", "search.cpp"]:
        shutil.copy(src / name, app)
    compiler = os.environ.get("CLANGXX", "clang++-22")
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=app, check=True)
    subprocess.run(["cmake", "--build", "build"], cwd=app, check=True)
    generated = cli(*args, expect="generated")
    assert generated["contract"]["name"] == "lower-bound"
    assert generated["contract"]["examples"] == len(rows)
    assert cli("generate", "--examples", cases, expect="generated")["created"] == []
    spec = app / "verification/bounds/Spec.lean"
    proof = spec.with_name("Proof.lean")
    original = spec.read_text()
    script = proof.read_text()
    assert "theorem Audit.sample1 : ¬ allowed" in original
    cli("check", expect="checked")
    # Changing the objective invalidates the example before proof elaboration.
    spec.write_text(original.replace("xs.findIdx (fun x => decide (key ≤ x))", "xs.count key"))
    assert cli("check", expect="lean_error", code=1)["module"] == "Spec"
    # Every list example still holds with zero space for a caller block.
    # Even without the optional observations, the main proof must fail.
    assert "∃ m a stack, callReady" in original
    spec.write_text(original.replace("m.blocks.size + privateSlots ≤ 2^31",
                                     "m.blocks.size + privateSlots ≤ 0"))
    proof.write_text(script.split("-- Realize every premise", 1)[0] + "end App\n")
    assert cli("check", expect="lean_error", code=1)["module"] == "Proof"
    spec.write_text(original)
    proof.write_text(script)
    lock = cli("lock", expect="locked")
    audit = cli("audit", expect="audited")
    assert audit["lock"] == lock["lock"]
    observations = {item["name"]: item["statement"] for item in audit["assessment"]["observations"]}
    assert "ReturnsOn" in observations["App.Audit.allCalls"]
    for name in ["empty", "duplicates", "call0", "call2"]:
        assert "ReturnsOn" in observations["App.Audit." + name]
    assert "App.Audit.call1" not in observations
    result = cli("trust", "--expect-lock", lock["lock"], expect="verified")
    assert result["trust"]["replay"] == "empty-kernel"
    assert "Theseus.Framework.ScalarWitness" in result["trust"]["proof"]["modules"]
    print("All eight contracts distinguished in at most two answers. Search replayed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as root:
        exercise(Path(root).resolve(), Path(sys.argv[1]).resolve(strict=True))
