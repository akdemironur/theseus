"""Discover contracts in a mixed translation unit and replay the suggested commands."""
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

    def overload(folder, name):
        text = (sdk / "examples/terminal" / folder / f"{folder}.cpp").read_text()
        start = text.rfind("\n", 0, text.index(name + "(")) + 1
        end = text.index("\n}", start) + 2
        return text[start:end].replace(name + "(", "apply(", 1)

    # A bare name cannot select any of these definitions unambiguously.
    source = root / "mixed overloads.cpp"
    source.write_text("\n\n".join([
        overload("transform", "mirror_samples"),
        overload("transform", "drop_code"),
        overload("transform", "index_prefix"),
        overload("search", "count_equal"),
        overload("adjacent", "adjacent_equal"),
        "int identity(int x) { return x; }",
        "void write_first(int* data, int n) { if (n > 0) data[0] = 0; }",
        "int length(const int* data, int n) { return n; }",
        "int declaration_only(const int* data, int n);",
    ]) + "\n")
    lines = source.read_text().splitlines()
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"

    def entry(*flags):
        return dict(directory=str(root), file=str(source),
                    arguments=[compiler, "-std=c++20", *flags, "-c", str(source)])

    (root / "compile_commands.json").write_text(json.dumps([entry()]))
    alternate = root / "two configurations.json"
    alternate.write_text(json.dumps([entry("-DVARIANT=0"), entry("-DVARIANT=1")]))

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    def cli(*args, expect="suggestions", code=0):
        before = snapshot()
        run = subprocess.run([exe, *args], cwd=root, capture_output=True, text=True, timeout=420)
        assert snapshot() == before, args
        assert run.returncode == code and run.stdout, (args, run.stderr, run.stdout[:1500])
        if "--json" not in args:
            return run.stdout
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1" and data["status"] == expect, (args, str(data)[:1500])
        return data

    static = cli("catalog", "--json")
    contracts = {c["name"]: c for c in static["contracts"]}
    assert len(contracts) == static["count"] and "candidates" not in static
    cli("catalog", "--entry", "0", "--json", expect="invalid_input", code=1)
    catalog = ["catalog", "--tu", source.name]
    human = cli(*catalog)
    result = cli(*catalog, "--compile-commands", alternate.name, "--entry", "1", "--json",
                 expect="candidates")
    assert result["entry"]["index"] == 1 and Path(result["entry"]["database"]) == alternate
    supported = {
        "apply(int *, int)": ("reverse", ["data", "length"], 5, 13),
        "apply(int *, int, int)": ("remove-key", ["data", "length", "key"], 5, 12),
        "apply(int, int *, int)": ("index-prefix", ["key", "data", "length"], 4, 9),
        "apply(const int *, int, int)": ("count-equal", ["data", "length", "key"], 5, 46),
        "apply(int, const int *)": ("adjacent-equal", ["length", "data"], 3, 46),
    }
    unsupported = {
        "identity(int)": "signature",
        "write_first(int *, int)": "layout",
        "length(const int *, int)": "layout",
    }
    candidates = {c["signature"]: c for c in result["candidates"]}
    assert result["count"] == len(result["candidates"]) == len(candidates) == 8
    assert result["compatible"] == len(supported) == 5
    assert candidates.keys() == supported.keys() | unsupported.keys()
    cases = root / "reviewed examples.json"
    for signature, row in candidates.items():
        assert signature in human
        assert Path(row["file"]) == source and row["line"] > 0
        fn = signature.split("(")[0]
        assert lines[row["line"] - 1].startswith(f'{row["result"]} {fn}(')
        assert signature == fn + "(" + ", ".join(p["type"] for p in row["parameters"]) + ")"
        if signature in unsupported:
            assert row["supported"] is False and row["reason"] == unsupported[signature]
            assert row["message"].strip() and not {"argv", "previewArguments"}.intersection(row)
            continue

        name, roles, slots, count = supported[signature]
        item = contracts[name]
        assert row["supported"] is True and (row["roles"], row["slots"]) == (roles, slots)
        for field in ("family", "profile", "interview"):
            assert row[field] == item[field]
        compatible = {c["name"] for c in contracts.values()
                      if c["family"] == item["family"] and c["requiresKey"] == item["requiresKey"]
                      and c.get("returnsBoundary") == item.get("returnsBoundary")}
        assert len(row["contracts"]) == len(compatible) == count
        assert set(row["contracts"]) == compatible

        argv = row["argv"]
        assert argv[:2] == ["theseus", "spec"] and "--json" in argv and row["interview"] in argv
        interview = cli(*argv[1:])
        assert interview["decision"] == "ambiguous" and set(interview["candidates"]) == compatible
        if row["family"] == "transform":
            assert interview["source"]["signature"] == signature
            assert interview["source"]["entry"] == result["entry"]

        # Supply independent examples from the static catalog, never outputs
        # obtained by executing the definition being reviewed.
        cases.write_text(json.dumps(item["suggestedExamples"]))
        selected = cli(*argv[1:], "--examples", cases.name)
        assert selected["decision"] == "unique" and selected["candidates"] == [name]
        args = row["previewArguments"]
        assert "--preview" in args and row["interview"] in args
        assert not {"--target", "--examples", "--json"}.intersection(args)
        shown = cli("start", "--target", "review", "--examples", cases.name, *args, "--json",
                    expect="preview")
        assert shown["entry"] == result["entry"] and shown["signature"] == signature
        contract = shown["contract"]
        assert contract["name"] == name and contract["examples"] == len(item["suggestedExamples"])
        for field in ("roles", "slots", "parameters"):
            assert contract[field] == row[field]

    # Compile the SDK array examples together under a real multi-file
    # database. Discovery must also work away from the first build entry.
    units = ["adjacent", "adjustments", "balances", "crossing", "distance",
             "excursions", "extrema", "lookup", "readings", "records", "search",
             "streaks", "subarrays", "transform", "transitions", "windows"]
    fixtures = [f"{name}/{name}.cpp" for name in units] + ["windows/indices.cpp", "windows/first.cpp"]
    for rel in fixtures:
        dest = root / rel
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(sdk / "examples/terminal" / rel, dest)
    (root / "CMakeLists.txt").write_text(
        "cmake_minimum_required(VERSION 3.20)\n"
        "project(Catalog LANGUAGES CXX)\n"
        "set(CMAKE_EXPORT_COMPILE_COMMANDS ON)\n"
        f"add_library(slices OBJECT {' '.join(fixtures)})\n"
        "target_compile_features(slices PRIVATE cxx_std_20)\n")
    subprocess.run(["cmake", "-S", ".", "-B", "build", "-G", "Ninja",
                    f"-DCMAKE_CXX_COMPILER={compiler}"], cwd=root, check=True, timeout=120)
    subprocess.run(["cmake", "--build", "build", "--parallel", "2"],
                   cwd=root, check=True, timeout=120)
    database = "build/compile_commands.json"
    entries = json.loads((root / database).read_text())
    assert len(entries) == len(fixtures)
    totals = {"query": 0, "transform": 0}
    definitions = {}
    for rel in fixtures:
        found = cli("catalog", "--compile-commands", database, "--tu", rel, "--json",
                    expect="candidates")
        entry = found["entry"]
        assert Path(entries[entry["index"]]["file"]).resolve() == root / rel
        assert found["count"] == found["compatible"] == len(found["candidates"]) > 0
        for row in found["candidates"]:
            family = "transform" if rel == "transform/transform.cpp" else "query"
            assert row["supported"] and row["family"] == family, (rel, row)
            assert row["contracts"] and set(row["contracts"]) <= contracts.keys()
            totals[family] += 1
            definitions[entry["index"], row["signature"]] = (found["build"], row)
    cli("catalog", "--project", "--json", expect="ambiguous", code=1)
    project = cli("catalog", "--compile-commands", database, "--project", "--json", expect="candidates")
    assert len(project["units"]) == 18 and project["complete"] and project["failed"] == 0
    assert project["count"] == project["compatible"] == len(project["tasks"]) == len(definitions)
    for rank, task in enumerate(project["tasks"], 1):
        assert task["rank"] == rank
        build, row = definitions.pop((task["entryIndex"], task["signature"]))
        assert task["build"] == build and all(task[k] == v for k, v in row.items())
    assert not definitions
    assert totals == {"query": 59, "transform": 34}, totals
    print(len(entries), "C++ files catalogued", totals)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="theseus catalog ") as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
