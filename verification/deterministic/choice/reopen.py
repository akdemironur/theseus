"""Reopen one typed local argument. The edited sibling stays in its original parent."""
from pathlib import Path
import argparse
import json
import os
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe
from probe import CASES, ROOT, SRC, digest, require, run


def source(case):
    original = probe.generate(case, "reuse")
    head, body = original.split("  have old : Plan.Checked ")
    old, remainder = body.split("  have current : Plan.Matches ")
    statement, proof = old.split(" := by\n", 1)
    require("intro facts" in proof and "world a Pair." in statement, "missing local proof")
    edited = (head.replace("import Measured\n", "import MeasuredRecall\n") +
              "  have old : Plan.Checked " + statement + " :=\n" +
              f'    reopen_file% "{case.lower()}.dag.json" a\n' +
              "  have current : Plan.Matches " + remainder)
    return edited


def negative(case):
    side, _, _, _, ns, _, _ = CASES[case]
    return f"""import MeasuredRecall
import Reuse{case}
open Theseus.Framework.Revalidate {ns}

/-- error: local proof has different typed inputs -/
#guard_msgs in
example (a : Args) : Plan.Checked law (world a Pair.edit{side}) (prior a) :=
  cpp_reopen% "{case.lower()}.dag.json" a

/-- error: invalid proof data -/
#guard_msgs in
example (a : Args) : Plan.Checked law (world a Pair.{side.lower()}) (prior a) :=
  cpp_reopen% "invalid.dag.json" a

/-- error: expected a local proof data basename -/
#guard_msgs in
example (a : Args) : Plan.Checked law (world a Pair.{side.lower()}) (prior a) :=
  cpp_reopen% "../{case.lower()}.dag.json" a
"""


def execute(out, prior, case):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = [Path(d) for d in env["LEAN_PATH"].split(os.pathsep)]
    require(paths and all(d.is_absolute() for d in paths), "absolute LEAN_PATH required")
    proof = prior / (case.lower() + ".dag.json")
    tape = SRC / (case.lower() + ".json")
    inputs = [Path(__file__), Path(probe.__file__), SRC / f"Receipt{case}.lean", proof, tape,
              ROOT / "lean-toolchain", ROOT / "lake-manifest.json"]
    for name in ("MeasuredRecall", "Measured", "CommandCost", "ReceiptProfiles",
                 "Reuse" + case, "Observers", "Theseus.Framework.ProofRecall",
                 "Theseus.Framework.ProofData"):
        inputs.append(next(d / (name.replace(".", "/") + ".olean") for d in paths
                           if (d / (name.replace(".", "/") + ".olean")).is_file()))
    pins = {str(f): digest(f) for f in inputs}
    out.mkdir()
    (out / "inputs.json").write_text(json.dumps(pins, sort_keys=True))
    for f in (tape, proof):
        shutil.copyfile(f, out / f.name)
    (out / "invalid.dag.json").write_bytes(proof.read_bytes()[:32])
    flags = ["lean", "-j1", "-DElab.async=false", "-R", out]
    active = "Measured" + case
    check = "Check" + case
    controls = "Negative" + case
    for label, name, contents in (("consumer", active, source(case)),
                                  ("audit", check, probe.audit(case)),
                                  ("controls", controls, negative(case))):
        file = out / (name + ".lean")
        file.write_text(contents)
        if label == "audit":
            env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
        lines = run(out, label, [*flags, "-o", file.with_suffix(".olean"), file], env)
        if label == "consumer":
            commands = parse(lines, case)
        else:
            require(not lines, "unexpected " + label + " output")
    modules = [active, check, controls]
    replay = run(out, "replay", ["leanchecker", "-v", *modules], env)
    require(sorted(replay.splitlines()) == sorted("replaying " + m for m in modules), "replay")
    require(pins == {str(f): digest(f) for f in inputs}, "inputs changed")
    report = dict(case=case, bytes=proof.stat().st_size, commands=commands, candidates=0,
                  replay=modules, savingsCredit=False)
    (out / "checked.json").write_text(json.dumps(report, indent=2, sort_keys=True))
    print(case, report["bytes"], commands[0]["elaboration"])


def parse(lines, case):
    side, _, _, _, ns, _, _ = CASES[case]
    result = []
    data = lines.splitlines()
    require(len(data) == 4, "expected two measured commands and two axiom reports")
    for name in [ns + ".exchanged", "Observers.retained" + side]:
        row = json.loads(data.pop(0))
        require(row["schema"] == "theseus.command-cost/2" and row["name"] == name and
                row["ok"] and row["split"] and not row["search"] and
                row["checking"] + row["elaboration"] == row["raw"], "invalid split")
        require(data.pop(0) == f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "assumptions")
        result.append(row)
    phases = [span["phase"] for span in result[0]["intervals"]]
    require(phases.count("replay") == phases.count("validation") == 2, "missing receipt or node")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("prior", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    require(ROOT not in args.out.resolve().parents, "use an external output")
    execute(args.out.resolve(), args.prior.resolve(), args.case)
