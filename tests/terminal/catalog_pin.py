"""Replay catalog selections across macro variants and header changes."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    source = root / "loops.cpp"
    header = root / "policy.h"
    header.write_text("#define COMPARE <\n")
    source.write_text("""#include "policy.h"
int count_equal(const int* data, int size, int key) {
    int i = 0;
    int count = 0;
    while (i < size) {
#if VARIANT
        if (data[i] == key) ++count;
#else
        if (data[i] != key) ++count;
#endif
        ++i;
    }
    return count;
}
void clamp(int* data, int size, int limit) {
    int i = 0;
    while (i < size) {
        if (data[i] COMPARE limit) data[i] = limit;
        ++i;
    }
}
""")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    entries = [dict(directory=str(root), file=str(source),
                    arguments=[compiler, "-std=c++20", f"-DVARIANT={i}", "-c", str(source)])
               for i in (0, 1)]
    database = root / "compile_commands.json"
    database.write_text(json.dumps(entries))

    def snapshot():
        return {p: p.read_bytes() if p.is_file() else None for p in root.rglob("*")}

    def cli(*args, expect="suggestions"):
        before = snapshot()
        argv = list(args) if "--json" in args else [*args, "--json"]
        run = subprocess.run([exe, *argv], cwd=root, capture_output=True, text=True, timeout=420)
        if expect != "generated":
            assert snapshot() == before, args
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        assert data["schema"] == "theseus.project/v1"
        code = int(expect in ("invalid_input", "stale"))
        assert (data["status"], run.returncode) == (expect, code), (args, run.stdout[:1500])
        return data

    examples = {c["name"]: c["suggestedExamples"] for c in cli("catalog")["contracts"]}
    catalog = ["catalog", "--tu", source.name, "--entry", "1"]
    result = cli(*catalog, expect="candidates")
    digest = result["build"]
    assert re.fullmatch("[0-9a-f]{64}", digest)
    assert result["entry"]["index"] == 1 and "-DVARIANT=1" in result["entry"]["flags"]
    pin = ["--expect-build", digest]

    def unpin(args):
        i = args.index(pin[0])
        assert args.count(pin[0]) == 1 and args[i:i + 2] == pin
        return args[:i] + args[i + 2:]

    rows = {row["family"]: row for row in result["candidates"]}
    previews = {}
    for family, name in [("query", "count-equal"), ("transform", "clamp-min")]:
        row = rows[family]
        cases = root / f"{family}.json"
        cases.write_text(json.dumps(examples[name]))
        args = row["previewArguments"]
        unpin(args)
        previews[family] = ["start", "--target", family, "--examples", cases.name, *args]
        shown = cli(*previews[family], expect="preview")
        assert shown["entry"] == result["entry"] and shown["contract"]["name"] == name

    query = rows["query"]["argv"][1:]
    assert not {"--expect-build", "--tu", "--entry", "--function", "--compile-commands"}.intersection(query)
    assert "source" not in cli(*query)
    cli(*query, *pin, expect="invalid_input")
    spec = [*rows["transform"]["argv"][1:], "--examples", "transform.json"]
    for args in (spec, unpin(spec)):
        interview = cli(*args)
        assert interview["source"]["build"] == digest
        unpin(interview["previewArguments"])
    handoff = ["start", "--target", "review", *interview["previewArguments"]]
    cli(*handoff, expect="preview")
    for args in (spec, previews["query"]):
        cli(*args, *pin, expect="invalid_input")
        cli(*unpin(args), "--expect-build", "z" * 64, expect="invalid_input")
        cli(*unpin(args), "--expect-build", digest[:-1], expect="invalid_input")

    # Seed a real project, then ensure stale writes preserve all its files.
    write = [a for a in previews["transform"] if a != "--preview"]
    cli(*(a for a in previews["query"] if a != "--preview"), expect="generated")
    database.write_text(json.dumps(entries[::-1]))
    for args in (spec, handoff, write):
        cli(*args, expect="stale")
    database.write_text(json.dumps(entries))
    header.write_text("#define COMPARE >\n")
    changed = cli(*catalog, expect="candidates")
    assert changed["entry"] == result["entry"] and changed["build"] != digest
    assert [c["signature"] for c in changed["candidates"]] == [c["signature"] for c in result["candidates"]]
    for args in (spec, previews["transform"], write):
        cli(*args, expect="stale")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="theseus pin ") as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
