"""Discover and prove mutable C++ for loops, then refute a write past the prefix."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SOURCE = """void raise_floor(int* data, int n, int limit) {
    for (int i = 0; i < n; ++i) {
        if (data[i] < limit) data[i] = limit;
    }
}

void stamp(int limit, int* data, int n) {
    for (int i = 0; i < n; i++) {
        if (i < limit) data[i] = i;
    }
}

void number_rows(int* data, int n) {
    int i = 0;
    for (; i < n; ++i) {
        data[i] = i + 1;
    }
}

int remove_key(int* data, int n, int key) {
    int kept = 0;
    for (int i = 0; i < n; ++i) {
        if (data[i] != key) {
            data[kept] = data[i];
            kept++;
        }
    }
    return kept;
}

void countdown(int* data, int n, int value) {
    for (int i = n; i > 0; i--) {
        data[i - 1] = value;
    }
}

void next_min(int* data, int n) {
    for (int i = 0; i + 1 < n; i++) {
        if (data[i + 1] < data[i]) data[i] = data[i + 1];
    }
}

void next_max(int* data, int n) {
    int i = 0;
    while (n > 1 + i) {
        if (data[i + 1] > data[i]) data[i] = data[i + 1];
        ++i;
    }
}

void unsafe_rows(int* data, int n) {
    for (int i = 0; i + 1 <= n; ++i) data[i] = i + 1;
}

void stop_early(int* data, int n) {
    for (int i = 0; i < n; ++i) {
        if (data[i] < 0) break;
        data[i] = i + 1;
    }
}

void skip_negative(int* data, int n) {
    for (int i = 0; i < n; ++i) {
        if (data[i] < 0) continue;
        data[i] = i + 1;
    }
}
"""


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, text=True,
                             capture_output=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        print(*args, result["status"], flush=True)
        assert result["schema"] == "theseus.project/v1"
        assert (run.returncode, result["status"]) == (code, expect), (args, str(result)[:3000])
        return result

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "mutable.cpp"
    source.write_text(SOURCE)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    catalog = cli("catalog", "--tu", source.name, expect="candidates")
    rows = {row["signature"].split("(")[0]: row for row in catalog["candidates"]}
    assert catalog["count"] == len(rows) == 10 and catalog["compatible"] == 8
    for fn in ("stop_early", "skip_negative"):
        assert rows[fn]["supported"] is False and rows[fn]["reason"] == "layout"
        assert "previewArguments" not in rows[fn]
        cli("spec", "--function", fn, "--infer-transform", expect="unsupported", code=1)
    assert not (root / "verification").exists()

    cases = root / "examples.json"
    for fn, name, roles, slots, sample in [
            ("next_min", "pair-min", ["data", "length"], 3,
             dict(xs=[0, 2, 1], after=[0, 1, 1], expected=None)),
            ("next_max", "pair-max", ["data", "length"], 3,
             dict(xs=[0, 2, 1], after=[2, 2, 1], expected=None)),
            ("countdown", "fill", ["data", "length", "key"], 4,
             dict(xs=[1, 3, 4], key=2, after=[2, 2, 2], expected=None)),
            ("raise_floor", "clamp-min", ["data", "length", "key"], 4,
             dict(xs=[1, 3, 4], key=2, after=[2, 3, 4], expected=None)),
            ("stamp", "index-prefix", ["key", "data", "length"], 4,
             dict(xs=[1, 3, 4], key=2, after=[0, 1, 4], expected=None)),
            ("number_rows", "number-rows", ["data", "length"], 3,
             dict(xs=[1, 0, 2, 1], after=[1, 2, 3, 4], expected=None)),
            ("remove_key", "remove-key", ["data", "length", "key"], 5,
             dict(xs=[1, 0, 2, 1], key=1, after=[0, 2, 2, 1], expected=2))]:
        row = rows[fn]
        assert row["supported"] and row["family"] == "transform" and name in row["contracts"]
        assert (row["roles"], row["slots"]) == (roles, slots)
        empty = dict(sample, xs=[], after=[], expected=None if sample["expected"] is None else 0)
        cases.write_text(json.dumps([empty, sample]))
        request = ["--function", fn, "--infer-transform", "--examples", cases.name]
        spec = cli("spec", *request, expect="suggestions")
        assert spec["decision"] == "unique" and spec["candidates"] == [name]
        assert spec["source"]["signature"] == row["signature"]
        target = ["--target", fn]
        started = cli("start", *target, *request, expect="generated")
        contract = started["contract"]
        assert (contract["name"], contract["roles"], contract["slots"]) == (name, roles, slots)
        assert contract["examples"] == 2 and contract["profile"] == "library"
        cli("check", *target, expect="checked")

    cases.unlink()

    # The final test of i+1 <= n can overflow when n is INT_MAX.
    # A proposed bound is no assumption. It must hold on all successors.
    assert rows["unsafe_rows"]["supported"]
    cli("start", "--target", "unsafe", "--function", "unsafe_rows",
        "--transform", "number-rows", expect="generated")
    failed = cli("check", "--target", "unsafe", expect="open", code=2)
    assert failed["module"] == "Proof"
    assert any("guard.lhs.safe" in d["data"] and "⊢ Fits" in d["data"]
               for d in failed["diagnostics"])

    target = ["--target", "stamp"]
    digest = cli("lock", *target, expect="locked")["lock"]
    approved = [*target, "--expect-lock", digest]
    verified = cli("verify", *approved, expect="verified")
    assert verified["lock"] == digest and "Proof" in verified["replayed"]

    # The extra write is in bounds, but the reviewed frame protects index 2.
    assert SOURCE.count("if (i < limit)") == 1
    source.write_text(SOURCE.replace("if (i < limit)", "if (i <= limit)"))
    changed = cli("refute-transform", *approved, "--from-examples", expect="counterexample")
    assert changed["transform"] == "index-prefix" and changed["region"] == "preserved"
    assert changed["search"] == "examples" and changed["origin"] == {"sample": 1}
    assert changed["tested"] == 2 and changed["refutationLock"] != digest
    assert "Proof" in changed["replayed"]
    assert changed["witness"] == dict(kind="cell", xs=[1, 3, 4], key=2,
                                      index=2, expected=[4], observed=2)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
