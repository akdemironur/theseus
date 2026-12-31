"""Elaborate a pinned preview before registering a target or touching an existing project."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def exercise(root, exe):
    source = root / "array loops.cpp"
    source.write_text("""int count_equal(const int* data, int size, int key) {
    int i = 0;
    int count = 0;
    while (i < size) {
        if (data[i] == key) ++count;
        ++i;
    }
    return count;
}
void clamp(int* data, int size, int limit) {
    int i = 0;
    while (i < size) {
        if (data[i] < limit) data[i] = limit;
        ++i;
    }
}
""")
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))

    def snapshot():
        return {p: (p.stat().st_mtime_ns, p.read_bytes()) if p.is_file() else None
                for p in root.rglob("*")}

    def cli(*args, expect="preview", code=0):
        before = snapshot()
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        if expect != "generated":
            assert snapshot() == before, args
        assert run.stdout, (args, run.stderr)
        result = json.loads(run.stdout)
        assert result["schema"] == "theseus.project/v1"
        assert (result["status"], run.returncode) == (expect, code), (args, run.stderr, run.stdout[:1800])
        return result

    catalog = cli("catalog", "--project", expect="candidates")
    tasks = {task["family"]: task for task in catalog["tasks"]}
    query = tasks["query"]
    name = query["target"]
    args = query["previewArguments"]
    assert args[args.index("--expect-build") + 1] == query["build"]
    base = ["start", "--target", name, *(a for a in args if a not in ("--preview", query["interview"]))]
    cases = root / "reviewed examples.json"
    cases.write_text(json.dumps([dict(xs=[-4, 1, -4], key=-4, expected=2)]))
    start = [*base, "--contract", "count-equal", "--examples", cases.name]
    for bad in [[*start, "--check"], [*start, "--preview", "--check", "--check"],
                ["spec", "--contract", "count-equal", "--check"]]:
        cli(*bad, expect="invalid_input", code=1)

    before = snapshot()
    draft = subprocess.run([exe, *base, "--preview", "--check"], cwd=root, capture_output=True,
                           text=True, timeout=420)
    assert draft.returncode == 2 and "Register the draft" in draft.stdout, draft.stdout[:1500]
    assert "theseus explain ID" not in draft.stdout and snapshot() == before

    # An ordinary preview can render this alternative. Elaborating it
    # must fail in Proof, leaving the same target free to try again.
    wrong = [*base, "--preview", "--contract", "count-lt"]
    assert cli(*wrong)["contract"]["name"] == "count-lt"
    failed = cli(*wrong, "--check", expect="lean_error", code=1)
    assert failed["module"] == "Proof" and failed["diagnostics"]

    plain = cli(*start, "--preview")
    checked = cli(*start, "--preview", "--check")
    assert "check" not in plain and checked["check"]["status"] == "checked"
    for key in ("target", "entry", "signature", "translation", "spec", "proof", "contract", "choices"):
        assert checked[key] == plain[key], key
    assert checked["signature"] == query["signature"] and checked["contract"]["name"] == "count-equal"
    assert checked["contract"]["examples"] == 1
    assert not (root / ".theseus").exists() and not (root / "verification").exists()

    generated = cli(*start, expect="generated")
    folder = root / "verification" / name
    assert generated["contract"] == checked["contract"]
    assert sha256((folder / "Imported.lean").read_bytes()).hexdigest() == checked["translation"]
    assert (folder / "Spec.lean").read_text() == checked["spec"]
    assert (folder / "Proof.lean").read_text() == checked["proof"]
    cli(*start, "--preview", "--check", expect="conflict", code=1)

    # Replay the catalog's original inference arguments alongside a real
    # registered target. A changed source must invalidate the same command.
    transform = tasks["transform"]
    contracts = cli("catalog", expect="suggestions")["contracts"]
    examples = next(c["suggestedExamples"] for c in contracts if c["name"] == "clamp-min")
    cases.write_text(json.dumps(examples))
    preview = ["start", "--target", transform["target"], *transform["previewArguments"],
               "--examples", cases.name, "--check"]
    shown = cli(*preview)
    assert shown["check"]["status"] == "checked" and shown["contract"]["name"] == "clamp-min"
    source.write_text(source.read_text().replace("data[i] < limit", "data[i] > limit"))
    cli(*preview, expect="stale", code=1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="/tmp", prefix="theseus preview ") as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
