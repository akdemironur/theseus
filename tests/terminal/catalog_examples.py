"""Narrow the project by independent examples, then check the proposed implementations."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    sdk = exe.parents[1]
    if sdk.name == "build" and sdk.parent.name == ".lake":
        sdk = exe.parents[3]

    def definition(folder, name):
        text = (sdk / "examples/terminal" / folder / f"{folder}.cpp").read_text()
        start = text.rfind("\n", 0, text.index(name + "(")) + 1
        return text[start:text.index("\n}", start) + 2]

    # The most plausible name deliberately belongs to the wrong implementation.
    count = definition("search", "count_equal")
    source = root / "candidate loops.cpp"
    source.write_text("\n\n".join([
        count.replace("==", "<"),
        count.replace("count_equal", "hits"),
        definition("adjacent", "adjacent_equal"),
        definition("transform", "drop_code"),
        definition("transform", "clamp_min"),
        "int identity(int x) { return x; }",
    ]) + "\n")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    database = root / "review build.json"
    database.write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    cases = root / "chosen examples.json"
    examples = ["--examples", cases.name]
    build = ["--compile-commands", database.name]
    catalog = ["catalog", "--project", *build]

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    def cli(*args, expect="candidates", code=0):
        before = snapshot()
        argv = list(args) if "--json" in args else [*args, "--json"]
        run = subprocess.run([exe, *argv], cwd=root, capture_output=True, text=True, timeout=420)
        assert snapshot() == before, args
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1"
        assert (data["status"], run.returncode) == (expect, code), (args, run.stderr, run.stdout[:1800])
        return data

    contracts = {c["name"]: c for c in cli("catalog", expect="suggestions")["contracts"]}
    baseline = cli(*catalog)
    assert baseline["count"] == 6 and baseline["compatible"] == 5
    assert "requirement" not in baseline and all("trialArgv" not in t for t in baseline["tasks"])
    original = {t["signature"]: t for t in baseline["tasks"]}

    def match(flag, rows, names, chosen=None):
        cases.write_text(json.dumps(rows))
        expected = cli("spec", flag, *examples, expect="suggestions")
        del expected["schema"]
        result = cli(*catalog, *examples)
        assert result["scope"] == "project" and result["requirement"] == expected
        for field in ("count", "compatible", "database", "complete", "failed"):
            assert result[field] == baseline[field]
        tasks = {t["signature"].split("(")[0]: t for t in result["tasks"]}
        assert result["matched"] == len(result["tasks"]) == len(tasks)
        assert set(tasks) == names, (flag, tasks.keys())
        assert all("trial" not in t for t in tasks.values())
        if chosen is None:
            assert expected["decision"] == "ambiguous" and expected["question"]["answers"]
            assert all("trialArgv" not in t for t in tasks.values())
            blocked = cli(*catalog, *examples, "--try", "2", expect="ambiguous_contract", code=1)
            assert blocked["question"] == expected["question"]
            assert blocked["candidates"] == expected["candidates"]
            return tasks
        assert expected["decision"] == "unique" and expected["candidates"] == [chosen]
        selector = "--transform" if flag == "--infer-transform" else "--contract"
        for task in tasks.values():
            assert task["build"] == original[task["signature"]]["build"]
            trial = task["trialArgv"]
            assert trial[:2] == ["theseus", "start"] and flag not in trial
            for switch in ("--preview", "--check", "--json"):
                assert trial.count(switch) == 1
            for option, value in [(selector, chosen), ("--target", task["target"]),
                                  ("--expect-build", task["build"]), ("--function", task["signature"]),
                                  ("--entry", str(task["entryIndex"])), ("--tu", str(source)),
                                  ("--compile-commands", str(database))]:
                assert trial.count(option) == 1 and trial[trial.index(option) + 1] == value
            assert trial.count("--examples") == 1 and root / trial[trial.index("--examples") + 1] == cases
        return tasks

    def unique(name, names):
        item = contracts[name]
        return match(item["interview"], item["suggestedExamples"], names, name)

    def trials(tasks, budget, statuses):
        result = cli(*catalog, *examples, "--try", str(budget))
        assert result["matched"] == len(result["tasks"]) == len(tasks)
        assert result["attempted"] == min(budget, len(tasks)) == len(statuses)
        assert result["checked"] == statuses.count("checked")
        # A failed proof is a trial outcome. The build entry itself succeeded.
        assert result["complete"] is True and result["failed"] == 0
        for i, (row, task) in enumerate(zip(result["tasks"], tasks.values())):
            assert row["rank"] == i + 1 and row["trialArgv"] == task["trialArgv"]
            if i >= budget:
                assert "trial" not in row
                continue
            trial = row["trial"]
            assert trial["status"] == statuses[i], trial
            if statuses[i] == "lean_error":
                assert trial["module"] == "Proof" and trial["diagnostics"]

    keyed = {"count_equal", "hits"}
    match("--infer-keyed", [dict(xs=[0], key=0, expected=1)], keyed)
    query = unique("count-equal", keyed)
    assert cli("catalog", *examples, *build, "--project") == cli(*catalog, *examples)
    assert list(query) == ["count_equal", "hits"]
    trials(query, 1, ["lean_error"])
    trials(query, 2, ["lean_error", "checked"])
    failed = cli(*query["count_equal"]["trialArgv"][1:], expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]
    shown = cli(*query["hits"]["trialArgv"][1:], expect="preview")
    assert shown["check"]["status"] == "checked" and shown["contract"]["name"] == "count-equal"
    assert shown["signature"] == query["hits"]["signature"]
    unique("adjacent-equal", {"adjacent_equal"})

    # Both keyed mutable layouts take int* and two integers. The return
    # distinguishes a buffer update from a returned compaction boundary.
    match("--infer-transform", [dict(xs=[], key=0, after=[], expected=None)], {"clamp_min"})
    unique("remove-key", {"drop_code"})
    writers = unique("clamp-min", {"clamp_min"})
    trials(writers, 2, ["checked"])
    shown = cli(*writers["clamp_min"]["trialArgv"][1:], expect="preview")
    assert shown["check"]["status"] == "checked" and shown["contract"]["name"] == "clamp-min"
    trials(unique("reverse", set()), 2, [])

    for bad in [["catalog", *examples], ["catalog", "--tu", source.name, *build, *examples],
                [*catalog, "--examples"], [*catalog, "--examples", ""], [*catalog, *examples, *examples],
                [*catalog, *examples, "--entry", "0"], [*catalog, *examples, "--check"]]:
        cli(*bad, expect="invalid_input", code=1)
    cli(*catalog, "--try", "1", expect="invalid_input", code=1)
    for bad in ([], ["0"], ["-1"], ["many"], ["1", "--try", "2"]):
        cli(*catalog, *examples, "--try", *bad, expect="invalid_input", code=1)
    keyed_row = dict(xs=[0], key=0, expected=1)
    slice_row = dict(xs=[0], expected=1)
    mutable_row = dict(xs=[0], key=0, after=[0], expected=None)
    for rows in ([], [keyed_row, slice_row], [slice_row, keyed_row],
                 [keyed_row, mutable_row], [mutable_row, keyed_row]):
        cases.write_text(json.dumps(rows))
        cli(*catalog, *examples, expect="invalid_input", code=1)
    for flag, rows in [("--infer-keyed", [keyed_row, dict(keyed_row, expected=0)]),
                       ("--infer-transform", [dict(mutable_row, after=[17])])]:
        cases.write_text(json.dumps(rows))
        direct = cli("spec", flag, *examples, expect="inconsistent", code=1)
        conflict = cli(*catalog, *examples, expect="inconsistent", code=1)
        assert conflict["index"] == direct["index"] and conflict["predictions"] == direct["predictions"]
    assert not (root / ".theseus").exists() and not (root / "verification").exists()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="theseus catalog examples ") as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
