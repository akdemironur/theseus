"""Match a portable query by layout, then replay one suggested check verbatim."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    old, new, archive = root / "A", root / "B", root / "reviewed query.json"

    def cli(cwd, *args, expect, code=0):
        command = [exe, *args]
        if "--json" not in args:
            command.append("--json")
        run = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        if cwd == new:
            assert not (new / ".theseus").exists() and not (new / "verification").exists()
        return data

    def project(folder, **sources):
        folder.mkdir()
        entries = []
        for name, text in sources.items():
            path = folder / f"{name}.cpp"
            path.write_text(text)
            entries.append(dict(directory=str(folder), file=str(path),
                                arguments=[compiler, "-std=c++20", "-c", str(path)]))
        (folder / "compile_commands.json").write_text(json.dumps(entries))

    source = (Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp").read_text()
    project(old, search=source)
    (old / "cases.json").write_text(json.dumps([dict(xs=[-7, 3, -7], key=-7, expected=2)]))
    target = ["--target", "counts"]
    cli(old, "start", *target, "--function", "count_equal", "--contract", "count-equal",
        "--examples", "cases.json", expect="generated")
    digest = cli(old, "lock", *target, expect="locked")["lock"]
    cli(old, "pack-query", *target, "--expect-lock", digest, "--out", archive, expect="packed")
    old.rename(root / "moved")

    # A second translation unit forces the suggested command to retain the selection.
    count = source[source.index("int count_equal("):]
    hits = source.replace("count_equal", "hits")
    misses = count.replace("count_equal", "misses").replace("data[i] == key", "data[i] != key")
    swapped = count.replace("count_equal", "swapped").replace("int size, int key", "int key, int size")
    project(new, search="\n".join([hits, misses, swapped, "int identity(int x) { return x; }"]),
            other=count)
    request = ["match-query", "--from-query", archive, "--tu", "search.cpp", "--expect-lock"]
    cli(new, *request, "0" * 64, expect="stale", code=1)
    result = cli(new, *request, digest, expect="candidates")
    assert "trust" not in result and result["compatible"] == 2
    assert result["expected"] == dict(name="count-equal", roles=["data", "length", "key"], slots=5)
    rows = {row["signature"].split("(")[0]: row for row in result["candidates"]}
    reasons = {"hits": "compatible", "misses": "compatible", "lower_bound": "layout",
               "swapped": "layout", "identity": "unsupported"}
    assert len(result["candidates"]) == len(reasons) and rows.keys() == reasons.keys()
    assert rows["swapped"]["rolesDiffer"] and not rows["swapped"]["slotsDiffer"]
    assert rows["lower_bound"]["slotsDiffer"] and not rows["lower_bound"]["rolesDiffer"]
    assert rows["identity"]["message"]
    for name, reason in reasons.items():
        row = rows[name]
        assert row["reason"] == reason and row["match"] is (reason == "compatible"), row
        assert "trust" not in row
        if row["match"]:
            assert row["contract"]["roles"] == ["data", "length", "key"]
            assert row["contract"]["slots"] == 5
            assert row["argv"][:2] == ["theseus", "check-query"] and digest in row["argv"]
        else:
            assert "argv" not in row

    checked = cli(new, *rows["hits"]["argv"][1:], expect="verified")
    assert checked["signature"] == rows["hits"]["signature"]
    assert checked["reviewedLock"] == digest and checked["trust"]["replay"] == "empty-kernel"
    rejected = cli(new, *rows["misses"]["argv"][1:], expect="refuted", code=1)
    assert rejected["trust"]["replay"] == "empty-kernel"
    assert rejected["witness"] == dict(xs=[-7], key=-7, expected=1, observed=0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
