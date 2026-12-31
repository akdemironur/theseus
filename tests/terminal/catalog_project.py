"""Rank project-wide interviews and replay a selected build without reselecting by name."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    header = root / "policy.hpp"
    header.write_text("""void clamp(int* data, int size, int limit) {
    int i = 0;
    while (i < size) {
#if MINIMUM
        if (data[i] < limit) data[i] = limit;
#else
        if (data[i] > limit) data[i] = limit;
#endif
        ++i;
    }
}
""")
    policy = root / "apply policy.cpp"
    policy.write_text('#include "policy.hpp"\nint identity(int x) { return x; }\n')
    loops = root / "loops.cpp"
    loops.write_text("""int count_equal(const int* data, int size, int key) {
    int i = 0;
    int count = 0;
    while (i < size) {
        if (data[i] == key) ++count;
        ++i;
    }
    return count;
}
void mirror(int* values, int count) {
    int first = 0;
    int end = count;
    int saved = 0;
    while (first < end) {
        --end;
        saved = values[first];
        values[first] = values[end];
        values[end] = saved;
        ++first;
    }
}
int length(const int* data, int n) { return n; }
int declaration_only(int x);
""")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"

    def entry(source, *flags):
        return dict(directory=str(root), file=str(source),
                    arguments=[compiler, "-std=c++20", *flags, "-c", str(source)])

    default = root / "compile_commands.json"
    default.write_text(json.dumps([entry(loops)]))
    alternate = root / "mixed build.json"
    minimum = entry(policy, "-DMINIMUM=1")
    entries = [entry(policy, "-DMINIMUM=0"), entry(loops, "-std=c++17"),
               minimum, entry(loops), minimum]
    alternate.write_text(json.dumps(entries))

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    def cli(*args, expect="candidates"):
        before = snapshot()
        argv = list(args) if "--json" in args else [*args, "--json"]
        run = subprocess.run([exe, *argv], cwd=root, capture_output=True, text=True, timeout=420)
        if expect not in ("generated", "checked"):
            assert snapshot() == before, args
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1"
        assert (data["status"], run.returncode) == (expect, int(expect == "invalid_input")), (
            args, run.stderr, run.stdout[:1500])
        return data

    for bad in (["--project"], ["--tu", loops.name], ["--entry", "0"], ["--target", "demo"],
                ["--compile-commands"], ["--compile-commands", ""], ["--compile-commands", "--tu"],
                ["--compile-commands", default.name, "--compile-commands", alternate.name], ["extra"]):
        cli("catalog", "--project", *bad, expect="invalid_input")
    cli("catalog", "--compile-commands", alternate.name, expect="invalid_input")
    cli("spec", "--project", expect="invalid_input")

    clean = cli("catalog", "--project")
    assert clean["scope"] == "project" and Path(clean["database"]) == default
    assert clean["complete"] is True and clean["failed"] == 0
    assert clean["count"] == 3 and clean["compatible"] == len(clean["tasks"]) == 2
    assert len(clean["units"]) == 1

    catalog = ["catalog", "--project", "--compile-commands", alternate.name]
    result = cli(*catalog)
    assert cli(*catalog) == result
    assert result["scope"] == "project" and Path(result["database"]) == alternate
    assert result["complete"] is False and result["failed"] == 1
    units, tasks = result["units"], result["tasks"]
    assert result["count"] == 9 and result["compatible"] == len(tasks) == 5
    assert [(u["index"], u["file"]) for u in units] == [(i, e["file"]) for i, e in enumerate(entries)]
    for index, unit in enumerate(units):
        if index == 1:
            assert unit["status"] == "unsupported_option" and unit["message"].strip()
            continue
        assert unit["status"] == "candidates" and re.fullmatch("[0-9a-f]{64}", unit["build"])
        assert unit["compatible"] == (2 if index == 3 else 1)
        assert unit["count"] == unit["compatible"] + 1
        skipped, = unit["skipped"]
        expected = ("length(const int *, int)", "layout") if index == 3 else ("identity(int)", "signature")
        assert (skipped["signature"], skipped["reason"]) == expected and skipped["message"].strip()
        assert not {"argv", "previewArguments", "rank"}.intersection(skipped)
    assert units[0]["build"] != units[2]["build"]

    # A one-path loop beats fewer slots. Equal layouts retain every build
    # entry, even two identical commands with the same header definition.
    assert [(t["symbolicPaths"], t["slots"], t["entryIndex"]) for t in tasks] == [
        (1, 5, 3), (2, 4, 0), (2, 4, 2), (2, 4, 4), (2, 5, 3)]
    assert len({t["target"] for t in tasks}) == len(tasks)
    for rank, task in enumerate(tasks, 1):
        index = task["entryIndex"]
        assert task["rank"] == rank and task["supported"] is True
        assert Path(task["file"]) == (loops if index == 3 else header)
        assert task["build"] == units[index]["build"]
        assert task["argv"][:2] == ["theseus", "spec"] and "--json" in task["argv"]
        args = task["previewArguments"]
        assert "--preview" in args and task["interview"] in args
        for flag, value in [("--expect-build", task["build"]), ("--entry", str(index)),
                            ("--compile-commands", str(alternate)), ("--tu", entries[index]["file"]),
                            ("--function", task["signature"])]:
            assert args.count(flag) == 1 and args[args.index(flag) + 1] == value

    # Select the second copy of the minimum build and supply independent
    # examples. Neither the header name nor bare function name pins this row.
    task = tasks[3]
    examples = root / "reviewed examples.json"
    contracts = cli("catalog", expect="suggestions")["contracts"]
    examples.write_text(json.dumps(next(c["suggestedExamples"] for c in contracts if c["name"] == "clamp-min")))
    interview = cli(*task["argv"][1:], "--examples", examples.name, expect="suggestions")
    assert interview["candidates"] == ["clamp-min"] and interview["source"]["build"] == task["build"]
    name = task["target"]
    start = ["start", "--target", name, "--examples", examples.name, *task["previewArguments"]]
    shown = cli(*start, expect="preview")
    assert shown["signature"] == task["signature"] and shown["contract"]["name"] == "clamp-min"
    assert shown["entry"]["index"] == 4 and "-DMINIMUM=1" in shown["entry"]["flags"]
    cli(*(arg for arg in start if arg != "--preview"), expect="generated")
    cfg = json.loads((root / ".theseus/project.json").read_text())
    assert cfg["active"] == name and cfg["targetEntries"][name]["entry"] == 4
    folder = root / "verification" / name
    assert (folder / "Spec.lean").read_text() == shown["spec"]
    assert (folder / "Proof.lean").read_text() == shown["proof"]
    followup = cli(*catalog)
    assert name not in {t["target"] for t in followup["tasks"]}
    assert [t["build"] for t in followup["tasks"]] == [t["build"] for t in tasks]
    cli("check", "--target", name, expect="checked")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="theseus project catalog ") as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
