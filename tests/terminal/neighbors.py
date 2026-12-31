"""Select a neighboring-pair, extremum or subarray query from short examples."""
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import adjacent
import order_flags
import pair_counts
import pair_runs
import select_extrema
import subarrays


def exercise(root, exe, flag):
    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    families = [adjacent, order_flags, pair_counts, pair_runs]
    modes = {name: family.predict for family in families for name in family.OPS}
    if flag == "--infer-slice":
        modes.update(dict.fromkeys(select_extrema.NAMES, select_extrema.predict))
        modes.update(dict.fromkeys(
            subarrays.predictions([]), lambda name, xs: subarrays.predictions(xs)[name]))
    assert len(modes) == (46 if flag == "--infer-slice" else 36)
    resolved = set()

    def spec(*args, error=None):
        result = subprocess.run([exe, "spec", flag, *args, "--json"],
                                cwd=root, capture_output=True, text=True, timeout=30)
        reply = json.loads(result.stdout)
        assert (result.returncode, reply["status"]) == (int(bool(error)), error or "suggestions"), reply
        return reply

    def visit(options, rows):
        if rows:
            cases.write_text(json.dumps(rows))
        reply = spec(*(examples if rows else []))
        assert reply["considered"] == len(modes) and sorted(reply["candidates"]) == sorted(options)
        if len(options) == 1:
            name, = options
            assert reply["decision"] == "unique"
            assert reply["arguments"] == ["--contract", name, *examples]
            if name.startswith("subarray-"):
                assert [row["xs"] for row in rows] == [[1, 2, 3], [-1, -2, -3]]
            resolved.add(name)
            return
        assert len(rows) < 4 and reply["decision"] == "ambiguous" and "arguments" not in reply
        q = reply["question"]
        xs = q["xs"]
        assert len(xs) <= 3 and "key" not in q
        groups = defaultdict(list)
        for name in options:
            groups[modes[name](name, xs)].append(name)
        assert q["maxRemaining"] == max(map(len, groups.values()))
        assert {a["expected"]: sorted(a["contracts"]) for a in q["answers"]} == {
            value: sorted(names) for value, names in groups.items()}
        for expected, names in groups.items():
            visit(names, [*rows, dict(xs=xs, expected=expected)])

    visit(modes, [])
    assert resolved == modes.keys()
    if flag == "--infer-slice":
        batch = spec()["batchInputs"]
        assert len(batch) == 6 and all(len(xs) <= 3 for xs in batch)
        for name, predict in modes.items():
            cases.write_text(json.dumps([dict(xs=xs, expected=predict(name, xs)) for xs in batch]))
            answer = spec(*examples)
            assert answer["decision"] == "unique" and "batchInputs" not in answer
            assert answer["arguments"] == ["--contract", name, *examples]
    for extra in ["--infer-slice", "--infer-neighbors", "--infer-subarray",
                  "--infer-extremum", "--infer-arg-extremum"]:
        spec(extra, error="invalid_input")
    spec("--infer-order", error="invalid_input")
    spec("--infer-adjacent", error="invalid_input")
    spec("--infer-pair-count", error="invalid_input")
    spec("--infer-pair-run", error="invalid_input")
    cases.write_text('[{"xs":[0,0],"expected":3}]')
    assert spec(*examples, error="inconsistent")["index"] == 0


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        for mode in ["--infer-neighbors", "--infer-slice"]:
            exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True), mode)
