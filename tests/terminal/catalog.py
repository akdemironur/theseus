"""Use every catalog entry in an empty directory with no compilation database."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def exercise(root, exe):
    def cli(*args, expect="suggestions", code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=60)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1"
        assert (run.returncode, data["status"]) == (code, expect), (args, str(data)[:1600])
        return data

    catalog = cli("catalog")
    contracts = catalog["contracts"]
    names = {entry["name"] for entry in contracts}
    assert catalog["count"] == len(contracts) == len(names) == 120
    human = subprocess.check_output([exe, "catalog"], cwd=root, text=True, timeout=60)
    assert names <= set(re.findall(r"[a-z0-9-]+", human))
    for args in [["--target", "ignored"], ["--timeout", "5"], ["--examples", "missing.json"],
                 ["--contract", "count-equal"], ["--transform", "reverse"], ["--infer-slice"]]:
        cli("catalog", *args, expect="invalid_input", code=1)

    # Ask each interview directly to catch missing or misclassified selectors.
    for flag, count in [("--infer-keyed", 40), ("--infer-slice", 46), ("--infer-transform", 34)]:
        offered = {entry["name"] for entry in contracts if entry["interview"] == flag}
        assert len(offered) == count and offered == set(cli("spec", flag)["candidates"]), flag
    assert not list(root.iterdir())

    markers = {"mark-rise": "pair-rises", "mark-fall": "pair-falls",
               "mark-change": "pair-changes", "mark-equal": "pair-repeats"}
    cases = root / "catalog examples.json"
    for entry in contracts:
        name, keyed = entry["name"], entry["requiresKey"]
        assert isinstance(keyed, bool), name
        assert entry["family"] in ("query", "transform"), name
        mutable = entry["family"] == "transform"
        assert entry["arguments"] == ["--transform" if mutable else "--contract", name], name
        assert entry["profile"] == ("library" if mutable else "semantic"), name
        assert entry["interview"] == ("--infer-transform" if mutable else
                                      "--infer-keyed" if keyed else "--infer-slice"), name
        rows = entry["suggestedExamples"]
        assert rows and all(("key" in row) == keyed and ("after" in row) == mutable for row in rows), name
        # Null excludes a query input. For void transforms it records a normal return.
        if not mutable:
            assert any(row["expected"] is not None for row in rows), name
        cases.write_text(json.dumps(rows))
        for decision, args in [("explicit", entry["arguments"]), ("unique", [entry["interview"]])]:
            spec = cli("spec", *args, "--examples", cases.name)
            assert spec["decision"] == decision and spec["candidates"] == [name], (name, decision)
            assert spec["examples"] == len(rows), name
            for field in ("domain", "objective"):
                assert entry[field].strip() and entry[field] == spec[field], (name, field)
            if mutable:
                assert entry["returnsBoundary"] == spec["returnsBoundary"] == (rows[0]["expected"] is not None)
                assert entry["modifies"] == spec["modifies"]
            if keyed:
                assert entry["keyRole"] == spec["keyRole"], name
            if name in markers:
                assert entry["countContract"] == spec["countContract"] == markers[name] in names
                assert spec["missingComparisons"] == []
            else:
                assert "countContract" not in entry and "missingComparisons" not in spec
        if mutable:
            effect = entry["effectExample"]
            assert effect == spec["effectExample"] and effect["xs"] != effect["after"]
            cases.write_text(json.dumps([effect]))
            forced = cli("spec", "--infer-transform", "--examples", cases.name)
            assert forced["candidates"] == [name] and forced["unchangedAllowed"] is False
            if name in markers:
                assert forced["missingComparisons"] == []
                # Do not count transitions across example boundaries.
                singletons = [dict(xs=[x], after=[0], expected=None) for x in [0, 1, 1, 0]]
                cases.write_text(json.dumps(singletons))
                split = cli("spec", *entry["arguments"], "--examples", cases.name)
                assert split["missingComparisons"] == ["rise", "tie", "fall"]
            edges = entry["boundaryExamples"]
            assert edges == spec["boundaryExamples"] and 1 <= len(edges) <= 32, name
            assert len({(tuple(row["xs"]), row.get("key")) for row in edges}) == len(edges)
            assert any(not row["xs"] for row in edges) and any(len(row["xs"]) == 1 for row in edges)
            if name == "sort-012":
                assert all(set(row["xs"]) <= {0, 1, 2} for row in edges)
            else:
                values = {x for row in edges for x in row["xs"] + [row.get("key")]}
                assert {-2**31, 2**31 - 1} <= values
            cases.write_text(json.dumps(edges))
            match = cli("spec", "--infer-transform", "--examples", cases.name)
            assert match["examples"] == len(edges) and match["candidates"] == [name], name
    assert list(root.iterdir()) == [cases]
    print(len(contracts), "catalog contracts selected explicitly and by example")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
