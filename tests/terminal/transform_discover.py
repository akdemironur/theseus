"""Narrow the mutable interview by C++ signature and replay its preview arguments."""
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
    source = root / "transform.cpp"
    fixture = (sdk / "examples/terminal/transform/transform.cpp").read_text()
    source.write_text(fixture + "\nint identity(int x) { return x; }\n"
                      "void write_first(int* data, int n, int x) { if (n > 0) data[0] = x; }\n")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"

    def entry(*flags):
        return dict(directory=str(root), file=str(source),
                    arguments=[compiler, "-std=c++20", *flags, "-c", str(source)])

    (root / "compile_commands.json").write_text(json.dumps([entry()]))
    # The second database needs an explicit entry even when given the filename.
    alternate = root / "two configurations.json"
    alternate.write_text(json.dumps([entry("-DVARIANT=0"), entry("-DVARIANT=1")]))
    cases = root / "floor examples.json"

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    def cli(*args, expect="suggestions", code=0):
        before = snapshot()
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert snapshot() == before, args
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1"
        assert (data["status"], run.returncode) == (expect, code), (args, str(data)[:2000])
        if data.get("decision") not in ("unique", "explicit"):
            assert "previewArguments" not in data
        return data

    infer = ["spec", "--infer-transform", "--function"]
    plain = dict(xs=[0, 2, 1], returnsBoundary=False)
    boundary = dict(xs=[1, 0, 2, 1], key=1, returnsBoundary=True)
    update = dict(xs=[1, 3, 4], key=2, returnsBoundary=False)
    catalog = cli("catalog")["contracts"]
    answers = {}
    for fn, probe, count, roles, slots in [
            ("mirror_samples", plain, 13, ["data", "length"], 5),
            ("drop_code", boundary, 12, ["data", "length", "key"], 5),
            ("clamp_min", update, 9, ["data", "length", "key"], 4),
            ("index_prefix", update, 9, ["key", "data", "length"], 4),
            ("fill_all", update, 9, ["length", "data", "key"], 4)]:
        result = cli(*infer, fn)
        assert result["decision"] == "ambiguous" and result["family"] == "transform"
        compatible = {c["name"] for c in catalog if c["family"] == "transform"
                      and c["requiresKey"] == ("key" in probe)
                      and c["returnsBoundary"] == probe["returnsBoundary"]}
        assert len(result["candidates"]) == len(compatible) == count
        assert set(result["candidates"]) == compatible
        question = result["question"]
        assert question["inputs"] == [probe] and question["maxRemaining"] == 1
        assert len(question["answers"]) == count
        choices = {}
        for answer in question["answers"]:
            name, = answer["contracts"]
            sample = answer["example"]
            assert sample["xs"] == probe["xs"] and sample.get("key") == probe.get("key")
            assert (sample["expected"] is not None) == probe["returnsBoundary"]
            choices[name] = sample
        assert choices.keys() == compatible
        # Three implementations have different bodies and parameter orders.
        # Neither fact should change the questions about intended behavior.
        if probe == update and "clamp_min" in answers:
            assert choices == answers["clamp_min"]
        answers[fn] = choices

        info = result["source"]
        assert (info["roles"], info["slots"]) == (roles, slots)
        assert info["result"] == ("int" if probe["returnsBoundary"] else "void")
        types = ["int *" if role == "data" else "int" for role in roles]
        assert [p["type"] for p in info["parameters"]] == types
        assert info["signature"] == fn + "(" + ", ".join(types) + ")"
        assert Path(info["file"]) == source and info["line"] > 0
        assert fixture.splitlines()[info["line"] - 1].startswith(f'{info["result"]} {fn}(')

    def preview(result, decision, name, examples):
        assert result["decision"] == decision and result["candidates"] == [name]
        args = result["previewArguments"]
        assert isinstance(args, list) and all(isinstance(a, str) for a in args)
        assert "--preview" in args and not {"--json", "--target"}.intersection(args)
        shown = cli("start", "--target", "floor", *args, expect="preview")
        for field in ("signature", "file", "line", "result", "entry"):
            assert shown[field] == result["source"][field]
        for field in ("roles", "slots", "parameters"):
            assert shown["contract"][field] == result["source"][field]
        assert shown["contract"]["name"] == name and shown["contract"]["examples"] == examples
        return shown

    # The interview can select a contract by examples. Only a later proof
    # can decide whether an explicitly requested alternative is implemented.
    selection = ["--tu", source.name, "--compile-commands", alternate.name, "--entry", "1"]
    examples = ["--examples", cases.name]
    cases.write_text(json.dumps([answers["clamp_min"]["clamp-min"]]))
    assert "previewArguments" not in cli("spec", "--infer-transform", *examples)
    unique = cli(*infer, "clamp_min", *selection, *examples)
    shown = preview(unique, "unique", "clamp-min", 1)
    assert shown["entry"]["index"] == 1 and Path(shown["entry"]["database"]) == alternate
    explicit = cli("spec", "--function", "clamp_min", "--transform", "clamp-max")
    preview(explicit, "explicit", "clamp-max", 0)

    # The shortest scalar probe identifies zero-key without ever
    # hitting its branch. Keep the reviewed row intact and show a
    # separate case that would distinguish a no-op.
    unchanged = answers["clamp_min"]["zero-key"]
    cases.write_text(json.dumps([unchanged]))
    weak = cli(*infer, "redact", *examples)
    assert weak["unchangedAllowed"] is True
    hint = weak["effectExample"]
    assert hint == dict(xs=[1, 3, 2, 4], after=[1, 3, 0, 4], key=2, expected=None)
    shown = preview(weak, "unique", "zero-key", 1)
    assert shown["contract"]["unchangedAllowed"] is True
    assert any("effectExample" in note for note in shown["choices"])
    assert shown["spec"].count("theorem Audit.sample") == 1
    cases.write_text(json.dumps([unchanged, hint]))
    strong = cli(*infer, "redact", *examples)
    assert strong["unchangedAllowed"] is False
    shown = preview(strong, "unique", "zero-key", 2)
    assert shown["contract"]["unchangedAllowed"] is False
    assert not any("effectExample" in note for note in shown["choices"])

    # A rise and a fall identify one named detector but leave <= possible.
    rise = answers["mirror_samples"]["mark-rise"]
    cases.write_text(json.dumps([rise]))
    partial = cli(*infer, "mark_rise", *examples)
    assert partial["countContract"] == "pair-rises" and partial["missingComparisons"] == ["tie"]
    shown = preview(partial, "unique", "mark-rise", 1)
    assert shown["contract"]["missingComparisons"] == ["tie"]
    assert "theorem Audit.countOnes" in shown["spec"]
    assert "PairCoverage.missing [[0,2,1]] = [.eq]" in shown["spec"]
    assert any("tie" in note and "effectExample" in note for note in shown["choices"])
    strong = partial["effectExample"]
    assert strong == dict(xs=[0, 2, 1, 1], after=[1, 0, 0, 0], expected=None)
    cases.write_text(json.dumps([strong]))
    full = cli(*infer, "mark_rise", *examples)
    assert full["missingComparisons"] == []
    shown = preview(full, "unique", "mark-rise", 1)
    assert "PairCoverage.missing [[0,2,1,1]] = []" in shown["spec"]
    assert not any("effectExample" in note for note in shown["choices"])

    cases.write_text(json.dumps([answers["mirror_samples"]["reverse"]]))
    mismatch = cli(*infer, "clamp_min", *examples, expect="inconsistent", code=1)
    assert mismatch["index"] == 0 and len(mismatch["predictions"]) == 9
    assert all(p["reason"] == "signature" for p in mismatch["predictions"])
    cli("spec", "--function", "drop_code", "--transform", "clamp-min", expect="unsupported", code=1)
    cli(*infer, "identity", expect="unsupported", code=1)
    cli(*infer, "write_first", expect="unsupported", code=1)
    for flag, value in [("--tu", source.name), ("--entry", "0"), ("--compile-commands", alternate.name)]:
        cli("spec", "--infer-transform", flag, value, expect="invalid_input", code=1)
    for selector in [[], ["--infer-slice"], ["--infer-keyed"], ["--contract", "count-equal"]]:
        cli("spec", "--function", "clamp_min", *selector, expect="invalid_input", code=1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
