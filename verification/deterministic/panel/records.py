"""Reconcile historical matched rows against raw, independently regenerated meter reports."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import panel
from predecessor import REVISION as PROOF_REVISION, canonical, digest, key, read, require, same


def stage(run, ledger, name):
    successes = [r for r in ledger["attempts"] if r["stage"] == name and r["status"] == "ok"]
    require(len(successes) == 1, f"need one {name} success")
    row, = successes
    require(Path(row["path"]).name == row["path"], "nonlocal stage")
    path = canonical(run / row["path"])
    same(read(path / "commands.json"), row["commands"], f"{name} commands")
    require(all(c["code"] == 0 for c in row["commands"]), f"{name} command failed")
    return path, row


def central(run, ledger, b0, plan):
    path, row = stage(run, ledger, "central-replay")
    result = row["result"]
    require(digest(path / "tests/Audit.olean") == result["root_sha256"], "stale audit root")
    check_axioms = panel.reader(b0, panel.AXIOMS).check_axioms
    require(check_axioms((b0 / "tests/Audit.lean").read_text(), (path / "000.log").read_text(),
                         "Theseus") == 5641, "missing axiom reports")
    lines = (path / "001.log").read_text().splitlines()
    closure = dict(line.split("\t") for line in lines)
    require(len(closure) == len(lines) == result["modules"]
            and closure["tests.Audit"] == str(path / "tests/Audit.olean"), "audit closure")
    modules = set()
    for case in plan["cases"]:
        a, = case["attempts"]
        modules.update([a["module"], case["link_module"], *(i["module"] for i in case["imports"])])
        if "adapter_module" in a:
            modules.add(a["adapter_module"])
    for mod in modules:
        obj = run / "current/.lake/build/lib/lean" / (mod.replace(".", "/") + ".olean")
        require(closure.get(mod) == str(obj), f"unreplayed or shadowed module {mod}")
    cmd = ["lake", "env", "leanchecker", "--fresh", "-v", "tests.Audit"]
    same(row["commands"][2]["argv"], cmd, "central replay command")
    require((path / "002.log").read_text().splitlines() == ["replaying tests.Audit with --fresh"],
            "missing central replay")
    return dict(root="tests.Audit", scope="current build, excluding trial objects",
                modules=sorted(modules), command=cmd, closure=key(closure), result=result)


def arm_records(b0, run, ledger, arm, inventory, tasks, meter):
    folder, stage_row = stage(run, ledger, "measurement-" + arm)
    directory = folder / "runs"
    launch = run / "launch"
    project = launch if arm == "legacy" else run / "current"
    revision = ledger["launch" if arm == "legacy" else "revision"]
    build, built = stage(run, ledger, "launch-build" if arm == "legacy" else "current-build")
    cli = build / "theseus"
    require(digest(cli) == built["result"]["cli_sha256"], "different CLI")
    env = dict(os.environ, THESEUS_PROJECT=str(project), THESEUS_BASELINE=str(launch),
               THESEUS=str(cli), LEAN_NUM_THREADS="1")
    plan_path = f"verification/measurement-{arm}.json"
    plan = read(b0 / plan_path)
    # Trusted, frozen script only. Never execute a command from the evidence.
    args = [sys.executable, "-I", "-B", str(b0 / panel.METER), "report",
            str(b0 / plan_path), str(directory)]
    output = subprocess.check_output(args, env=env, cwd=b0, timeout=meter.SECONDS)
    require(len(stage_row["commands"]) == 2, "incomplete meter run")
    for i, action in enumerate(("run", "report")):
        cmd = stage_row["commands"][i]
        same(cmd["argv"], ["python3", "-B", panel.METER, action, plan_path, str(directory)],
             "meter recipe")
        require(cmd["cwd"] == str(run / "current") and
                all(cmd["settings"][k] == env[k] for k in
                    ("THESEUS", "THESEUS_PROJECT", "THESEUS_BASELINE")), "wrong meter inputs")
        require((folder / f"{i:03d}.log").read_bytes() == output, f"changed {action} report")
    summary = read(directory / "summary.json")
    same(json.loads(output), summary, f"{arm} regeneration")
    same(summary["eligible"], stage_row["result"], "ledger summary")
    require(summary["eligible"]["completed_tasks"] == 21 and len(summary["rows"]) == 54,
            "incomplete matched arm")
    inputs = read(directory / "inputs.json")
    machine = read(directory / "machine.json")
    rows = []
    for i, case in enumerate(plan["cases"]):
        t = tasks[case["id"]]
        a, = case["attempts"]
        linked = meter.link_sources(case, t, inventory)
        for j, label in enumerate(panel.PASSES):
            r = summary["rows"][2*i+j]
            same([*panel.identity(r), r["pass"]], [*panel.identity(case), label], "matched order")
            require(r["outcome"] == "complete proof" and not r["failure"]
                    and r["class"] == a["class"], "incomplete or misclassified proof")
            trial = directory / f"{i:03d}-0-{label}"
            stages = read(trial / "stages.json")
            require(stages[-1]["stage"] == "audit" and
                    all(s["returncode"] == 0 and not s["timeout"] for s in stages), "failed stage")
            rows.append(dict(r, arm=arm, revision=revision, cohort="preservation",
                round=0, seed=None, point=None, ordinal=i, trial=str(trial),
                declaration=a["claim"], type_pin=inventory["signatures"][r["target"]],
                definition=inputs["files"][str(meter.module_file(a["module"]))],
                link=case["link"], recipe=key(case), dependencies=key(inputs["files"]),
                support=dict(rules=a["rules"], hints=a["hints"], bindings=t["adapters"]),
                sources_linked={f: inputs["files"][f] for f in linked},
                imports=case["imports"], controls=t["controls"], stage="audit", residuals=[],
                audit=digest(trial / "Trial.lean"), stages=key(stages),
                replay_scope="current-build" if arm == "framework" else None, report=args))
    return dict(machine=machine, inputs=key(inputs), records=rows,
                environment={k: env[k] for k in ("THESEUS", "THESEUS_PROJECT",
                                                 "THESEUS_BASELINE", "LEAN_NUM_THREADS")})


def assemble(b0, run):
    files = panel.sources(b0)
    ledger = read(run / "ledger.json")
    require(ledger["revision"] in {PROOF_REVISION, panel.REVISION}
            and ledger["checkout"] == str(run), "wrong verification revision or evidence path")
    inventory = read(b0 / panel.INVENTORY)
    require(ledger["launch"] == inventory["baseline"], "wrong historical launch")
    plan = read(b0 / panel.PLAN)
    meter = panel.meter_at(b0)
    tasks, _ = panel.targets(meter, b0, files, inventory, plan)
    return dict(schema=1, ledger=digest(run / "ledger.json"),
                sources=key(files), generators={k: files[k] for k in (
                    "fuzz/proof_campaign.py", "fuzz/framework_campaign.py")},
                nonpasses=[r["path"] for r in ledger["attempts"] if r["status"] != "ok"],
                replay=central(run, ledger, b0, plan),
                arms={arm: arm_records(b0, run, ledger, arm, inventory, tasks, meter)
                      for arm in ("legacy", "framework")})


def validate(expected, reported):
    """Compare against reconstructed rows before exposing any aggregate."""
    same(sorted(reported), sorted(expected), "top-level fields")
    for k in expected.keys() - {"arms"}:
        same(reported[k], expected[k], k)
    same(sorted(reported["arms"]), sorted(expected["arms"]), "arm inventory")
    for arm, reference in expected["arms"].items():
        selected = reported["arms"][arm]
        same(sorted(selected), sorted(reference), f"{arm} fields")
        for k in reference.keys() - {"records"}:
            same(selected[k], reference[k], f"{arm} {k}")
        actual = selected["records"]
        require(len(actual) == len(reference["records"]), f"{arm} missing or extra trial")
        for i, (r, e) in enumerate(zip(actual, reference["records"], strict=True)):
            same(sorted(r), sorted(e), f"{arm} trial {i} fields")
            for k in sorted(e):
                same(r[k], e[k], f"{arm} trial {i} {k}")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--b0", type=Path, required=True)
    p.add_argument("--run", type=Path, required=True)
    p.add_argument("--check", type=Path)
    args = p.parse_args()
    result = assemble(canonical(args.b0), canonical(args.run))
    if args.check:
        validate(result, read(canonical(args.check)))
        print(f"Reconciled 2 × 54 historical rows and central module coverage, digest {key(result)}")
    else:
        print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    require(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -I -B")
    main()
