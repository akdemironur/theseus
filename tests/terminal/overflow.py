"""Check the exact first overflowing prefix in explicit and inferred fold diagnostics."""
import json
import operator
import os
from pathlib import Path
import subprocess
import sys
import tempfile


LO, HI = -2**31, 2**31 - 1
OPS = {"seeded-sum": ("+", operator.add), "seeded-product": ("*", operator.mul)}


def overflow(name, row):
    if name not in OPS:
        return None
    symbol, op = OPS[name]
    acc = row["key"]
    for index, x in enumerate(row["xs"]):
        exact = op(acc, x)
        if not LO <= exact <= HI:
            return dict(index=index, accumulator=acc, operator=symbol, operand=x,
                        exactResult=str(exact), prefix=row["xs"][:index + 1])
        acc = exact
    return None


def exercise(root, exe):
    cases = root / "signed examples.json"

    def cli(name, rows, expect="suggestions"):
        args = ["--contract", name] if name else ["--infer-fold"]
        if rows:
            cases.write_text(json.dumps(rows))
            args += ["--examples", cases.name]
        run = subprocess.run([exe, "spec", *args, "--json"], cwd=root, env=dict(os.environ, PATH=""),
                             text=True, capture_output=True, timeout=20)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        assert (run.returncode, result["status"]) == (int(expect != "suggestions"), expect), result
        return result

    def inconsistent(name, row):
        result = cli(name, [dict(xs=[], key=0, expected=0), row], "inconsistent")
        assert result["index"] == 1 and result["expected"] == row["expected"]
        names = [name] if name else ["seeded-min", "seeded-max", *OPS]
        assert sorted(p["name"] for p in result["predictions"]) == sorted(names)
        for p in result["predictions"]:
            assert p.get("overflow") == overflow(p["name"], row), p

    def accepted(name, rows):
        exclusions = [dict(sample=i, overflow=overflow(name, r))
                      for i, r in enumerate(rows) if r["expected"] is None]
        assert all(e["overflow"] is not None for e in exclusions)
        for request, decision in [(name, "explicit"), (None, "unique")]:
            data = cli(request, rows)
            assert data["decision"] == decision and data["candidates"] == [name]
            assert data["exclusions"] == exclusions

    # The last operand would cancel the overflow or zero the product.
    # HI squared has a low bit that cannot survive a binary64 round trip.
    for name, anchor, failures, safe in [
        ("seeded-sum", 1, [([1, 1, -1], HI - 1, HI), ([-1, -1, 1], LO + 1, LO)],
         dict(xs=[-1, 1], key=HI, expected=HI)),
        ("seeded-product", -6, [([-1, HI, 0], -HI, 0), ([-1, -HI, 0], -HI, 0)],
         dict(xs=[0, -1], key=LO, expected=0)),
    ]:
        assert cli(name, [])["exclusions"] == []
        rows = [dict(xs=[-2], key=3, expected=anchor)]
        accepted(name, [*rows, safe])
        for xs, key, wrong in failures:
            inconsistent(name, dict(xs=xs, key=key, expected=wrong))
            rows.extend([dict(xs=xs, key=key, expected=None), safe])
        accepted(name, rows)
        # A wrong answer or an unwarranted exclusion is not an overflow.
        for wrong in [42, None]:
            inconsistent(name, {**safe, "expected": wrong})

    # A single row can overflow both operations, only one, or neither.
    for xs, key in [([-1, -HI, 0], -HI), ([-1, HI, 0], -HI), ([1, -1], HI), ([-2], 3)]:
        inconsistent(None, dict(xs=xs, key=key, expected=42))
    assert set(root.iterdir()) == {cases}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
