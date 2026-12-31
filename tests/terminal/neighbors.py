"""Select a pair position, count, order flag or longest run from short examples."""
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


def exercise(root, exe):
    cases = root / "cases.json"
    examples = ["--examples", cases.name]
    families = [adjacent, order_flags, pair_counts, pair_runs]
    modes = {name: family.predict for family in families for name in family.OPS}
    assert len(modes) == 36
    resolved = set()

    def spec(*args, error=None):
        result = subprocess.run([exe, "spec", "--infer-neighbors", *args, "--json"],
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
    spec("--infer-order", error="invalid_input")
    spec("--infer-adjacent", error="invalid_input")
    spec("--infer-pair-count", error="invalid_input")
    spec("--infer-pair-run", error="invalid_input")
    cases.write_text('[{"xs":[0,0],"expected":3}]')
    assert spec(*examples, error="inconsistent")["index"] == 0


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
