"""A valid split and individually legal cells can hide a lost value."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from counterexample import check_regression


def observe(root, compiler, xs, key):
    # Observe the entire output of this trusted native fixture in a single call.
    driver = root / "observe.cpp"
    driver.write_text(f"""#include "transform.cpp"
#include <cstdio>
int main() {{
    int xs[] = {{{xs[0]}, {xs[1]}}};
    int boundary = split_below({key}, xs, 2);
    std::printf("%d %d %d\\n", boundary, xs[0], xs[1]);
}}
""")
    binary = root / "observe"
    subprocess.run([compiler, "-std=c++20", "-pedantic-errors", driver, "-o", binary],
                   check=True, timeout=30)
    output = subprocess.check_output([binary], text=True, timeout=10)
    return list(map(int, output.split()))


def exercise(root, exe):
    def cli(*args, expect, code=0):
        run = subprocess.run([exe, *args, "--json"], cwd=root, capture_output=True,
                             text=True, timeout=420)
        assert run.stdout, (args, run.stderr)
        data = json.loads(run.stdout)
        print(*args, data["status"], data.get("witness", ""), flush=True)
        assert data["schema"] == "theseus.project/v1"
        assert (run.returncode, data["status"]) == (code, expect), str(data)[:3000]
        return data

    sdk = exe.parents[1]
    if sdk.name == "build" and sdk.parent.name == ".lake":
        sdk = exe.parents[3]
    source = root / "transform.cpp"
    baseline = (sdk / "examples/terminal/transform/transform.cpp").read_text()
    source.write_text(baseline)
    compiler = shutil.which(os.environ.get("CLANGXX", "clang++-22")) or shutil.which("clang++")
    assert compiler, "Clang 22 required"
    (root / "compile_commands.json").write_text(json.dumps([{
        "directory": str(root), "file": str(source),
        "arguments": [compiler, "-std=c++20", "-c", str(source)]
    }]))
    target = ["--target", "split"]
    # The original function leaves [1,0] unchanged at pivot 0. The
    # opposite order is a valid answer for the same unordered contract.
    examples = root / "cases.json"
    examples.write_text(json.dumps([
        dict(xs=[], key=1, after=[], expected=0),
        dict(xs=[1, 0], key=0, after=[0, 1], expected=0)]))
    cli("start", *target, "--function", "split_below", "--transform", "partition-lt",
        "--examples", examples.name, expect="generated")
    digest = cli("lock", *target, expect="locked")["lock"]
    request = ["refute-transform", *target, "--expect-lock", digest,
               "--values", "[0,1]", "--max-length", "2"]
    good = cli(*request, expect="inconclusive", code=2)
    assert good["reason"] == "no_mismatch" and good["tested"] == 14
    assert "witness" not in good and "refutationLock" not in good

    examples.write_text("[]")
    reviewed = ["refute-transform", *target, "--expect-lock", digest, "--from-examples"]
    ok = cli(*reviewed, expect="inconclusive", code=2)
    assert (ok["search"], ok["reason"], ok["tested"], ok["pairs"]) == ("examples", "no_mismatch", 2, 2)
    assert not {"origin", "values", "maxLength", "witness"} & ok.keys()

    # On the right side, overwrite each new element with the first.
    # Both indices refer to the same slot until the side has two elements.
    end = "++split;\n        }"
    assert end in baseline
    edited = baseline.replace(end, end + " else { values[scan] = values[split]; }", 1)
    source.write_text(edited)
    report = cli(*reviewed, "--out", "evidence", expect="counterexample")
    assert report["origin"] == {"sample": 1}
    assert report["search"] == "examples" and report["tested"] == report["pairs"] == 2
    assert report["boundary"]["profile"] == "library" and "trust" not in report
    assert report["refutationLock"] != digest
    row = report["witness"]
    assert row["kind"] == "multiplicity" and "index" not in row
    xs, key = row["xs"], row["key"]
    assert sorted(xs) == [0, 1] and key == 0

    boundary, *after = observe(root, compiler, xs, key)
    assert boundary == sum(x < key for x in xs)
    assert all(x in xs and (x < key) == (i < boundary) for i, x in enumerate(after))
    value = row["value"]
    assert value in xs and row["expected"] == xs.count(value)
    assert row["observed"] == after.count(value) != row["expected"]

    alias = "\nconstexpr auto lower_bound = split_below;\n"
    check_regression(compiler, report["regression_cpp"], baseline + alias, edited + alias)
    replay = cli("verify", *target, "--bundle", "evidence", "--expect-lock",
                 report["refutationLock"], expect="verified")
    assert "Proof" in replay["replayed"] and "trust" not in replay


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory).resolve(), Path(sys.argv[1]).resolve(strict=True))
