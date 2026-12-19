"""Replay controls. The --smoke example uses two synthetic, conflicting Lean modules."""
from argparse import ArgumentParser
import csv
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("scripts").resolve()))
import framework_replay as replay


def reject(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("accepted a negative replay control")


def controls():
    with replay.MANIFEST.open() as fh:
        rows = list(csv.DictReader(fh, delimiter="\t"))
    cases = []
    for r in rows:
        point = f"edge-{r['index']}" if r["kind"] == "edge" else f"{r['seed']}:{r['index']}"
        cases.append(dict(family=r["family"], point=point, source_sha256=r["source_sha256"],
                          case={k: int(r[k]) for k in ("shape", "n", "k")}))
    assert replay.coverage(cases)["full"]
    assert not replay.coverage(cases[:-1])["full"]
    repeated = next(c for c in cases if sum(r["source_sha256"] == c["source_sha256"] for r in cases) > 1)
    other = [r for r in cases if r != repeated]
    twin = next(r for r in other if r["source_sha256"] == repeated["source_sha256"])
    changed = replay.coverage([*other, twin])
    assert not changed["full"] and changed["duplicates"] and changed["missing"]
    assert not replay.coverage([dict(cases[0], source_sha256=""), *cases[1:]])["full"]
    reject(lambda: replay.replay_outputs([], []))
    reject(lambda: replay.replay_outputs(["replaying A", "replaying A"], ["A", "B"]))
    reject(lambda: replay.inventory(["A\tother/A.olean\t1\tInit"], Path("case"), ["A"]))
    reject(lambda: replay.inventory(["A\tcase/A.olean\t1\tOther"], Path("case"), ["A"]))
    print("replay controls passed")


def smoke(work):
    generated = work / "synthetic"
    generated.mkdir()
    # Two different values for the same module and constant names. Importing
    # the other case's object would give the wrong witness.
    plan = []
    for i, value in enumerate((7, 13)):
        folder = generated / f"{i:03d}-reference"
        out = folder / "after"
        out.mkdir(parents=True)
        source = folder / "case.cpp"
        source.write_text("// synthetic replay control\n")
        case = dict(family="reference", n=value, shape=0, k=0)
        point = f"synthetic-{i}"
        plan.append(["draw", point, case])
        replay.write(folder / "manifest.json", dict(case=case, point=point, sha256=replay.digest(source),
                                                   stage="complete", after="pass"))
        for mod, text in (
                ("Client", f"def Candidate.value : Nat := {value}\n"),
                ("Audit", f"import Client\ntheorem Candidate.checked : Candidate.value = {value} := rfl\n")):
            lean = out / f"{mod}.lean"
            lean.write_text(text)
            subprocess.run(["lean", "-j1", "-R", out, "-o", lean.with_suffix(".olean"), lean],
                           env=dict(os.environ, LEAN_PATH=str(out)), check=True, timeout=60)
    replay.write(generated / "inputs.json", plan)
    replay.write(generated / "results.json", [replay.read(p) for p in sorted(generated.glob("*/manifest.json"))])
    cmd = [sys.executable, "-B", replay.__file__]
    checks = work / "cases"
    checked = work / "fresh"
    subprocess.run([*cmd, "cases", generated, checks, "--rss-mib", "2400"], check=True)
    rows = replay.validated(checks)["rows"]
    assert rows[0]["files"]["Client"]["olean_sha256"] != rows[1]["files"]["Client"]["olean_sha256"]
    subprocess.run([*cmd, "fresh", checked, checks, "--rss-mib", "2400"], check=True)
    result = replay.read(checked / "summary.json")
    assert result["fresh"] and result["complete"] and not result["coverage"]["launch"]["full"]
    assert set(("Client", "Audit", "GeneratedAudit")) <= set(result["closure"])
    wrong = subprocess.run([*cmd, "fresh", work / "short", checks, "--require-launch"])
    assert wrong.returncode == 1 and not replay.read(work / "short/summary.json")["fresh"]
    bad = generated / "000-reference/after/Audit.olean"
    bad.write_bytes(b"changed")
    reject(lambda: replay.validated(checks))
    bad.unlink()
    reject(lambda: replay.validated(checks))
    print("two conflicting synthetic cases and one fresh root checked")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--smoke", action="store_true")
    args = cli.parse_args()
    controls()
    if args.smoke:
        with TemporaryDirectory() as path:
            smoke(Path(path).resolve())
