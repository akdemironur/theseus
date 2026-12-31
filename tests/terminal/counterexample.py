"""Refute three edits against one locked query without changing its project files."""
from bisect import bisect_left
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SEARCH = Path(__file__).resolve().parents[2] / "examples/terminal/search/search.cpp"


def check_regression(compiler, snippet, baseline, edited):
    # Only execute the generated predicate with these two trusted fixture bodies.
    # Explicit exit codes keep the test active in release builds.
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "regression.cpp"
        binary = Path(tmp) / "regression"
        driver.write_text(f"""namespace baseline {{
{baseline}
}}
namespace edited {{
{edited}
}}
{snippet}
int main() {{
    if (!theseus_regression(baseline::lower_bound)) return 1;
    if (theseus_regression(edited::lower_bound)) return 2;
    return 0;
}}
""")
        subprocess.run([compiler, "-std=c++20", "-pedantic-errors", "-DNDEBUG",
                        driver, "-o", binary], check=True, timeout=30)
        subprocess.run([binary], check=True, timeout=10)


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, run.stderr
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    source = root / "search.cpp"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    # A witness must call the real declaration, even with a nonstandard layout.
    baseline = SEARCH.read_text().replace("lower_bound(const int* data, int size, int key)",
                                         "lower_bound(int key, const int* data, int size)")
    source.write_text(baseline)
    target = ["--target", "bounds"]
    (root / "cases.json").write_text(json.dumps([
        dict(xs=[-2, 0, 0], key=0, expected=1),
        dict(xs=[0, -1], key=-1, expected=None),
    ]))
    generated = cli("start", *target, "--function", "lower_bound",
                    "--contract", "lower-bound", "--examples", "cases.json", expect="generated")
    assert generated["contract"]["roles"] == ["key", "data", "length"]
    digest = cli("lock", *target, expect="locked")["lock"]
    folder = root / "verification/bounds"
    files = [folder / name for name in ("contract.lock.json", "Spec.lean", "Proof.lean",
                                        "Imported.lean", "source.json")]
    files.append(root / ".theseus/project.json")
    snapshot = {p: p.read_bytes() for p in files}

    def probe(*args, expect="inconclusive", code=2, lock=digest):
        data = cli("counterexample", *target, "--expect-lock", lock, *args,
                   expect=expect, code=code)
        for path, original in snapshot.items():
            assert path.read_bytes() == original, path
        if expect == "inconclusive":
            assert not data.get("witness") and not data.get("trust")
            assert "regression_cpp" not in data
        return data

    def change(old, new):
        assert baseline.count(old) == 1
        source.write_text(baseline.replace(old, new))

    def mismatch(length, *args):
        data = probe(*args, expect="counterexample", code=0)
        assert data["lock"] == digest and data["trust"]["replay"] == "empty-kernel"
        assert data["trust"]["translation"] == data["translation"] != data["originalTranslation"]
        assert len(data["refutationLock"]) == 64 and data["refutationLock"] != digest
        row = data["witness"]
        xs, key = row["xs"], row["key"]
        assert len(xs) == length and xs == sorted(xs)
        assert row["expected"] == bisect_left(xs, key) != row["observed"]
        check_regression(compiler, data["regression_cpp"], baseline, source.read_text())
        return data

    comparison = "data[mid] < key"
    change(comparison, "data[mid] <= key")
    cli("counterexample", *target, expect="invalid_input", code=1)
    for flags in [("--fuel", "0"), ("--max-length", "9"), ("--max-length", "8"),
                  ("--values", "[1,1]"), ("--values", "[]"), ("--values", "[2147483648]")]:
        probe(*flags, expect="invalid_input", code=1)
    probe(lock="0" * 64, expect="stale", code=1)
    for path in [folder / "Spec.lean", folder / "Imported.lean"]:
        path.write_bytes(snapshot[path] + b"-- edited\n")
        cli("counterexample", *target, "--expect-lock", digest, expect="stale", code=1)
        path.write_bytes(snapshot[path])
    assert probe("--fuel", "1")["reason"] == "fuel_exhausted"
    short = probe("--max-length", "0")
    assert short["reason"] == "no_mismatch" and short["tested"] == short["pairs"] == 3
    result = mismatch(1)
    assert result["tested"] == 4 and result["pairs"] == 363
    diff, = result["operatorChanges"]
    assert diff["before"] == comparison and diff["after"] == "data[mid] <= key"
    assert diff["line"] == 7 and Path(diff["file"]).resolve() == source
    strict = result["witness"]
    assert strict["xs"] == [strict["key"]] and strict["observed"] == 1
    change(comparison, "data[mid] > key")
    reversed_order = mismatch(1, "--values", "[-3,4]")["witness"]
    assert reversed_order["xs"] == [-3] and reversed_order["key"] == 4
    assert reversed_order["observed"] == int(reversed_order["xs"][0] > reversed_order["key"])
    change("return lo;", "return lo + 1;")
    assert mismatch(0)["witness"]["observed"] == 1

    # These searches establish neither equivalence nor a different normal return.
    change(comparison, "key > data[mid]")
    equivalent = probe()
    assert equivalent["reason"] == "no_mismatch"
    assert (equivalent["tested"], equivalent["excluded"]) == (105, 258)
    change("data[i] == key", "data[i] != key")
    assert probe("--max-length", "1")["reason"] == "no_mismatch"
    change("return lo;", "return lo / (size - size);")
    assert probe("--max-length", "1")["reason"] == "fault"

    # Keep the generated claim suffix, but change the objective in a new,
    # valid lock. Its meaning could depend on the imported program.
    source.write_text(baseline)
    spec = folder / "Spec.lean"
    spec.write_text(spec.read_text().replace(": Nat := xs.findIdx", ": Nat := let _ := program; xs.findIdx"))
    custom = cli("lock", *target, "--revision", expect="locked")["lock"]
    assert custom != digest
    cli("counterexample", *target, "--expect-lock", custom, expect="unsupported", code=1)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
