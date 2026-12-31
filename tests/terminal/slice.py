"""Select an array query directly during generation, independently of the C++ body."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:2500]
        return data

    infer = "--infer-slice"
    start = ["start", "--target", "peak", "--function", "argmax_last"]
    generate = ["generate", "--target", "peak", infer]
    # There is no project yet. Ambiguity should precede even database selection.
    prompt = cli("spec", infer, expect="suggestions")
    failed = cli(*start, infer, expect="ambiguous_contract", code=1)
    for field in ["question", "candidates", "batchInputs", "decision", "considered", "examples"]:
        assert failed[field] == prompt[field]
    for extra in [["--from-query", "missing", "--expect-lock", "0" * 64],
                  ["--contract", "argmax-last"], [infer]]:
        cli(*start, infer, *extra, expect="invalid_input", code=1)
    cli(*generate, "--apply", expect="invalid_input", code=1)
    cli("check", infer, expect="invalid_input", code=1)
    human = subprocess.check_output([exe, "spec", infer], cwd=root, text=True)
    assert "key null" not in human and "six inputs" in human
    assert not list(root.iterdir())

    cases = root / "peak.json"
    examples = ["--examples", cases.name]
    cases.write_text('[{"xs":[1],"expected":5}]')
    assert cli(*start, infer, *examples, expect="inconsistent", code=1)["index"] == 0
    assert list(root.iterdir()) == [cases]

    # Reference rule: choose the rightmost occurrence of the greatest value.
    rows = [dict(xs=xs, expected=max(range(len(xs)), key=lambda i: (xs[i], i)))
            for xs in prompt["batchInputs"]]
    rows.append(dict(xs=[], expected=0))
    cases.write_text(json.dumps(rows))
    chosen = cli("spec", infer, *examples, expect="suggestions")
    assert chosen["arguments"] == ["--contract", "argmax-last", *examples]

    base = exe.parents[1]
    if base.name == "build" and base.parent.name == ".lake":
        base = exe.parents[3]
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "extrema.cpp"
    shutil.copyfile(base / "examples/terminal/extrema" / source.name, source)
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    preview = cli(*start, infer, *examples, "--preview", expect="preview")
    explicit = cli(*start, *chosen["arguments"], "--preview", expect="preview")
    for field in ["spec", "proof", "contract"]:
        assert preview[field] == explicit[field]
    assert not (root / "verification").exists()
    created = cli(*start, infer, *examples, expect="generated")
    assert created["contract"] == preview["contract"]
    folder = root / "verification/peak"
    assert (folder / "Spec.lean").read_text() == preview["spec"]
    assert (folder / "Proof.lean").read_text() == preview["proof"]
    blocked = cli(*generate, expect="ambiguous_contract", code=1)
    assert blocked["question"] == prompt["question"]
    assert cli(*generate, *examples, expect="generated")["created"] == []
    cli("check", "--target", "peak", expect="checked")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
