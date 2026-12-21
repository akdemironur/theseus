"""Generate the same two typed consumers with ranked or recorded decisions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "tests/framework/receipts"
CASES = {
    "Count": ("A", "ready", "Ready", "policy", "Count.Replay",
              ["Count.Cursor.test", "Count.Readable.compare", "Count.Cursor.advance"] * 2, [1, 2]),
    "Reset": ("B", "support", "inputs", "cfg", "OwnerReset.Replay",
              ["OwnerReset.Replace.dropSaved", "OwnerReset.Nested.enter"], [1]),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate(case, arm):
    """Preserve the consumer's local implication, sibling and observer verbatim."""
    side, arg, ty, cfg, ns, _, tape = CASES[case]
    name = case.lower()
    source = (SRC / f"Receipt{case}.lean").read_text()
    head, tail = source.split("def external := ")
    _, rest = tail.split("theorem exchanged ")
    pre, proof = rest.split(" := by\n  have old :")
    sig = f"(a : Args) ({arg} : {ty} a) :"
    require(pre.startswith(sig) and pre.count("external.ordinals") == 1, "unexpected statement")
    result = pre.removeprefix(sig).replace("external.ordinals", str(tape))
    selection = (f"resolve_file% ReceiptCases.{name} {cfg} plan"
                 if arm == "resolve" else f'load_file% "{name}.json"')
    decision = f"""cost_theorem exchanged : ∀ (a : Args), {ty} a →{result} := by
  intro a {arg}
  let external : File := {selection}
  have accepted : Plan.Accepted ReceiptCases.{name} (prior a) external :=
    validate% (by exact ⟨by decide,rfl,⟨rfl⟩⟩)
  have old :"""
    require(proof.count("(accepted a)") == 1 and proof.count(f"theorem retained{side}") == 1,
            "missing decision or observer")
    proof = proof.replace("(accepted a)", "accepted")
    proof = proof.replace(f"theorem retained{side}", f"cost_theorem retained{side}")
    return "import Measured\n" + head.rstrip() + "\n\n" + decision + proof


def materialize(dst, case, arm):
    dst.mkdir()
    source = dst / f"Measured{case}.lean"
    source.write_text(generate(case, arm))
    if arm == "reuse":
        receipt = case.lower() + ".json"
        shutil.copyfile(SRC / receipt, dst / receipt)
    return source


def audit(case):
    side, _, ty, _, ns, _, tape = CASES[case]
    if case == "Count":
        expected = "Iteration a Pair.editA edited"
        forbid = "``Pair.editB,``Count.Counter.increment"
        requires = "``Count.Cursor.advance,``Count.Counter.assign,``Count.Readable.compare,``Pair.a"
    else:
        expected = "Parent a Pair.editB 3"
        forbid = "``Pair.editA,``OwnerReset.Replace.dropOld"
        requires = ("``OwnerReset.Nested.body,``OwnerReset.Nested.enter,``OwnerReset.Replace.capture,"
                    "``OwnerReset.Replace.dropSaved,``OwnerReset.Replace.liftReplacement,``Pair.b")
    return f"""import Measured{case}
import tests.framework.AuditParts

open Lean Theseus Theseus.Tests Theseus.Framework.Revalidate {ns}

example : ∀ a : Args, {ty} a →
    plan.readBack (plan.capture (world a Pair.edit{side})) {tape} =
      some (plan.resolve (world a Pair.edit{side}),[]) ∧
    {expected} ∧ plan.resolve (world a Pair.edit{side}) = (prior a).answer := exchanged

example : Observers.Goal{side} Pair.edit{side} Pair.Edits.get{side}.key :=
  Observers.retained{side}

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for m in [`ReceiptCount,`ReceiptReset,`ReceiptExport,`MaintenanceTrace] do
    if env.header.moduleNames.contains m then throwError "prior provider imported"
  let blocked := [``parent,``File.parse,``File.propose,``Plan.encode,``ChoiceTrace.collect]
  checkPass env [``exchanged] ([{forbid}] ++ blocked)
    [``Plan.Checked.exchange,``Plan.Checked.revalidate,``Plan.coverage,``Plan.readBack,
      ``Pair.edit{side},{requires}]
  checkPass env [``Observers.retained{side}] (``exchanged :: blocked)
    [``Observers.lift,``Observers.Selected.observe,``Observers.load{side}]
  checkParts env [`Measured{case}] blocked [``exchanged,``Observers.retained{side}]
"""


def run(folder, label, argv, env):
    start = time.monotonic_ns()
    p = subprocess.run(argv, env=env, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=240, check=False)
    row = dict(elapsedNs=time.monotonic_ns() - start, cmd=list(map(str, argv)),
               path=env["LEAN_PATH"], threads=env["LEAN_NUM_THREADS"], status=p.returncode)
    (folder / (label + ".json")).write_text(json.dumps(row, sort_keys=True))
    (folder / (label + ".log")).write_text(p.stdout)
    (folder / (label + ".err")).write_text(p.stderr)
    require(p.returncode == 0 and not p.stderr, f"check {label}.log and {label}.err")
    return p.stdout


def measure(folder, case, arm):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = env["LEAN_PATH"].split(os.pathsep)
    require(all(Path(d).is_absolute() for d in paths), "absolute LEAN_PATH required")
    files = [Path(__file__), SRC / ("Receipt" + case + ".lean"),
             SRC / (case.lower() + ".json"), ROOT / "lean-toolchain", ROOT / "lake-manifest.json"]
    for name in ("Measured", "CommandCost", "ReceiptProfiles", "Reuse" + case, "Observers",
                 "Theseus.Framework.ChoiceTrace", "Theseus.Framework.ChoiceMode"):
        files.append(next(Path(d) / (name.replace(".", "/") + ".olean") for d in paths
                          if (Path(d) / (name.replace(".", "/") + ".olean")).is_file()))
    inputs = {str(f): digest(f) for f in files}
    source = materialize(folder, case, arm)
    (folder / "inputs.json").write_text(json.dumps(inputs, sort_keys=True))
    flags = ["lean", "-j1", "-DElab.async=false", "-R", folder]
    run(folder, "consumer", [*flags, "-o", source.with_suffix(".olean"), source], env)
    check = folder / ("Check" + case + ".lean")
    check.write_text(audit(case))
    env["LEAN_PATH"] = str(folder) + os.pathsep + env["LEAN_PATH"]
    run(folder, "audit", [*flags, "-o", check.with_suffix(".olean"), check], env)
    run(folder, "replay", ["leanchecker", "-v", source.stem, check.stem], env)
    require(inputs == {str(f): digest(f) for f in files}, "changed during check")
    report = verify(folder, case, arm)
    (folder / "checked.json").write_text(json.dumps(report, indent=2, sort_keys=True))
    return report


def verify(folder, case, arm):
    side, _, _, _, ns, attempts, tape = CASES[case]
    first, other = ns + ".exchanged", "Observers.retained" + side
    name = "Measured" + case
    require((folder / (name + ".lean")).read_text() == generate(case, arm), "consumer")
    require((folder / ("Check" + case + ".lean")).read_text() == audit(case), "audit")
    for label in ("consumer", "audit", "replay"):
        require(json.loads((folder / (label + ".json")).read_text())["status"] == 0, label)
        require(not (folder / (label + ".err")).read_bytes(), "unexpected diagnostics")
    require(not (folder / "audit.log").read_bytes(), "audit produced diagnostics")
    for mod in (name, "Check" + case):
        require((folder / (mod + ".olean")).is_file(), mod)
    replay = (folder / "replay.log").read_text().splitlines()
    require(sorted(replay) == ["replaying Check" + case, "replaying " + name], "kernel coverage")
    data, axioms = [], []
    for line in (folder / "consumer.log").read_text().splitlines():
        if line.startswith("{"):
            data.append(json.loads(line))
        else:
            axioms.append(line)
    require(axioms == [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                       for n in (first, other)], "axiom coverage")
    choices = [row for row in data if row["schema"] == "theseus.choices/1"]
    expected = dict(schema="theseus.choices/1", attempts=attempts, ordinals=tape)
    require(choices == ([expected] if arm == "resolve" else []), "choice trace")
    rows = [row for row in data if row["schema"] == "theseus.command-cost/2"]
    require([r["name"] for r in rows] == [first, other] and len(data) == len(choices)+2,
            "measured commands")
    for row in rows:
        require(row["ok"] and row["raw"] == row["stop"] - row["start"], "command")
        require(all(row["start"] <= span["start"] <= span["stop"] <= row["stop"]
                    for span in row["intervals"]), "span")
        if row["split"]:
            require(row["search"] + row["checking"] + row["elaboration"] == row["raw"], "cost")
            labels = row["kernelLabels"]
            require(f"typechecking declarations [{row['name']}]" in labels and
                    len(labels) == len(set(labels)), "declarations")
        else:
            require(row["checking"] is None and row["elaboration"] is None, "no split")
    require(rows[0]["validation"] > 0 and
            (rows[0]["search"] > 0) == (arm == "resolve") and
            (rows[0]["replay"] > 0) == (arm == "reuse"), "missing work")
    require(not rows[1]["search"] and not rows[1]["replay"], "observer")
    return dict(case=case, arm=arm, candidates=len(attempts) if choices else 0,
                commands=rows, replay=replay, split=all(r["split"] for r in rows),
                savingsCredit=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("arm", choices=("resolve", "reuse"))
    parser.add_argument("out", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    require(ROOT not in args.out.parents, "use an external directory")
    result = measure(args.out, args.case, args.arm)
    print(json.dumps({k: v for k, v in result.items() if k != "commands"}, sort_keys=True))
