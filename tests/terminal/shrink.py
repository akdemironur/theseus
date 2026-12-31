"""Shrink a locked example whose key is absent from the default probe values."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    def cli(command, *args, expect, code=0):
        run = subprocess.run([exe, command, "--target", "counts", *args, "--json"],
                             cwd=root, capture_output=True, text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(command, *args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "search.cpp"
    original = (Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp").read_text()
    source.write_text(original)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    sample = dict(xs=[42, -7, 3, 42, 42], key=42, expected=3)
    cases = root / "cases.json"
    cases.write_text(json.dumps([sample]))
    cli("start", "--function", "count_equal", "--contract", "count-equal",
        "--examples", cases.name, expect="generated")
    digest = cli("lock", expect="locked")["lock"]
    cases.unlink()  # The reviewed spec is the only surviving source of examples.

    guard = "if (data[i] == key)"
    assert original.count(guard) == 1
    source.write_text(original.replace(guard, "if (key != 42) " + guard))
    probe = ["counterexample", "--expect-lock", digest]
    bounded = cli(*probe, expect="inconclusive", code=2)
    assert bounded["reason"] == "no_mismatch" and bounded["tested"] == 363
    probe.append("--from-examples")
    cli(*probe, "--max-length", "1", expect="invalid_input", code=1)
    cli(*probe, "--values", "[42]", expect="invalid_input", code=1)
    assert cli(*probe, "--fuel", "1", expect="inconclusive", code=2)["reason"] == "fuel_exhausted"
    found = cli(*probe, expect="counterexample")
    assert found["search"] == "examples" and found["tested"] == found["pairs"] == 1
    assert found["lock"] == digest and found["trust"]["replay"] == "empty-kernel"
    assert found["witness"] == dict(xs=[42], key=42, expected=1, observed=0)
    origin = found["origin"]
    assert origin["sample"] == 0 and origin["attempts"] == 5
    assert origin["xs"] == sample["xs"] and origin["key"] == sample["key"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
