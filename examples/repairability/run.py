"""Reproduce the Dart repairability example with a local Theseus SDK."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


here = Path(__file__).resolve().parent
repo = here.parents[1]
power = "dart::Utils::IsPowerOfTwo<unsigned int>"
shift = "dart::Utils::ShiftForPowerOfTwo<unsigned int>"


def dart_source():
    # Keep the two original methods and the non-debug ASSERT from the pinned
    # Dart headers. The two callers are small examples added for this experiment.
    platform = repo / "examples/dart/platform"
    utils = (platform / "utils.h").read_text().splitlines(keepends=True)
    assertion = (platform / "assert.h").read_text().splitlines(keepends=True)[265]
    assert assertion.startswith("#define ASSERT(condition)")
    excerpt = assertion + utils[10] + "".join(utils[12:14] + utils[30:46])
    return excerpt + "};\n}\n\n" + (here / "callers.cpp").read_text()


def project(cli, root, source, targets):
    root.mkdir()
    cpp = root / "caller.cpp"
    cpp.write_text(source)
    clang = shutil.which("clang++-22") or shutil.which("clang++")
    if not clang:
        raise SystemExit("Install Clang 22 and put clang++-22 or clang++ on PATH.")
    command = [clang, "-std=c++20", "-DNDEBUG", "-c", str(cpp)]
    (root / "compile_commands.json").write_text(json.dumps([
        dict(file=str(cpp), directory=str(root), arguments=command)]))

    def run(*args, save=None):
        print(root.name, *args, flush=True)
        proc = subprocess.run([cli, *args, "--json"], cwd=root, text=True,
                              stdout=subprocess.PIPE, env=dict(os.environ, LEAN_NUM_THREADS="1"))
        if proc.returncode:
            raise SystemExit(proc.stdout or f"Theseus exited with code {proc.returncode}")
        if save:
            (root / save).write_text(proc.stdout)
        return json.loads(proc.stdout)

    run("init")
    for target, function in targets.items():
        run("inspect", "--target", target, "--function", function)
        run("generate", "--target", target)
    return run


def certificate(report, status):
    assert report["status"] == status, report
    assert report["theorem"] == "App.result : App.Claim App.program"
    assert report["replayed"] == ["Imported", "Spec", "Proof", "TerminalAudit"]
    assert report["boundary"]["profile"] == "semantic"
    assert not report["boundary"]["outside"] and not report["boundary"]["missing"]
    assert report["trust"]["replay"] == "empty-kernel"


def analyze(cli, root, source):
    run = project(cli, root, source, dict(emit="materialize(unsigned int)", gate="classify(unsigned int)"))
    labels = [dict(args=[x], expected=y) for x, y in [(0, 0), (8, 1), (3, 0)]]
    shifts = list(range(32))
    (root / "shifts.json").write_text(json.dumps(dict(cases=labels[:1], returns=shifts)))
    (root / "cases.json").write_text(json.dumps(dict(cases=labels)))
    (root / "both.json").write_text(json.dumps(dict(cases=labels, returns=[0, 1])))

    result = run("repairability", "--target", "emit", "--editable", shift,
                 "--request", "shifts.json", "--out", "shifts", save="shift-result.json")
    certificate(result, "impossible")
    assert result["inhabited"] and result["actions"] == [[i, []] for i in shifts]
    print("No shift from 0 through 31 makes materialize(0) return 0.")

    result = run("requirements", "--target", "gate", "--editable", "decide",
                 "--request", "cases.json", "--out", "bit", save="bit-result.json")
    certificate(result, "minimum_information")
    assert result["bits"] == 1 and result["cases"] == len(labels)
    print("For these three inputs, decide needs exactly one additional bit.")

    sites = run("localize", "--target", "gate", "--editable", power, "--editable", "decide",
                "--request", "both.json", "--out", "sites", save="site-result.json")
    assert sites["status"] == "analyzed" and sites["complete"]
    unchanged, downstream, upstream, both = sites["reports"]
    certificate(unchanged, "impossible")
    certificate(downstream, "impossible")
    certificate(upstream, "verified_repair")
    assert downstream["editable"] == result["editable"]
    assert upstream["requiredKeys"] == upstream["editable"] == sites["mandatory"]
    assert len(sites["mandatory"]) == 1 and "IsPowerOfTwo" in sites["mandatory"][0]
    certificate(both, "verified_repair")
    print("Every successful selection has to allow edits to IsPowerOfTwo.")


def check_fix(cli, root, source, fix):
    old = "    return (x & (x - 1)) == 0;\n"
    assert source.count(old) == 1
    fixed = source.replace(old, fix)
    run = project(cli, root, fixed, dict(power=power + "(unsigned int)"))
    target = root / "verification/power"
    for file in ("Spec.lean", "Proof.lean"):
        shutil.copyfile(here / file, target / file)
    lock = run("lock", "--target", "power", save="lock.json")
    result = run("trust", "--target", "power", "--expect-lock", lock["lock"], save="result.json")
    certificate(result, "verified")
    print("Dart's corrected helper returns the right answer for every unsigned 32-bit input.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O to enable certificate checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, required=True, help="Theseus executable")
    parser.add_argument("--out", type=Path, required=True, help="New directory for the projects and reports")
    args = parser.parse_args()
    cli = args.cli.resolve(strict=True)
    out = args.out.resolve()
    out.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as steps:
        subprocess.run([sys.executable, "-B", repo / "tests/terminal/dart_example.py",
                        "--extract", steps], check=True)
        fix = (Path(steps) / "fix").read_text()
    source = dart_source()
    analyze(cli, out / "lab", source)
    check_fix(cli, out / "fixed", source, fix)
