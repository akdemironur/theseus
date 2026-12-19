"""Kernel-checked source obligations, diagnostics, individual replay and repair."""
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT / "tests/framework"
sys.path.insert(0, str(ROOT / "scripts"))
from framework_vc_inventory import totals

sys.path.insert(0, str(ROOT / "fuzz"))
from proof_campaign import screen
from source_views import check_axioms, digest, lean, run


def import_program(folder, record):
    for p in (".lake", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        (folder / p).symlink_to(ROOT / p)
    cmd = [os.environ["THESEUS"], "import", "case.cpp", "Program.lean", "--name", "Erase.program"]
    src = folder / "case.cpp"
    saved = src.read_text()
    try:
        src.write_text("// old\n" + saved)
        run(folder, record, "old", *cmd, "--write")
    finally:
        src.write_text(saved)
    old = (folder / "Program.lean").read_bytes()
    stale = run(folder, record, "stale", *cmd, status=1)
    if not stale.startswith("Missing or stale translation ") or old != (folder / "Program.lean").read_bytes():
        raise ValueError("stale translation was accepted or overwritten")
    run(folder, record, "generate", *cmd, "--write")
    text = (folder / "Program.lean").read_text()
    run(folder, record, "fresh", *cmd)
    if text != (folder / "Program.lean").read_text() or digest(saved) not in text:
        raise ValueError("missing source digest or changed translation")
    record.update(source=digest(saved), program=digest(text))
    lean(folder, record, "Program")


def messages(log):
    return [json.loads(line) for line in log.splitlines() if line.startswith('{"')]


def residuals(log):
    return [row for item in messages(log) if item.get("schema") == 1 for row in item["obligations"]]


def reject(folder, record, name, text, kind, fragment, suffix=""):
    screen(text)
    out = lean(folder, record, name, text, status=1)
    errors = [line for line in out.splitlines() if "error:" in line]
    if not errors or any("error: unsolved goals" not in line for line in errors):
        raise ValueError(f"unexpected failure for {name}: {errors}")
    rows = residuals(out)
    hits = [row for row in rows if row["class"] == kind and fragment in row["goal"]
            and row["id"].endswith(suffix)]
    if not hits or any(not all([row["span"]["first"], row["span"]["last"], row["rule"],
                               row["required"], row["resources"], row["assumptions"]]) for row in hits):
        raise ValueError(f"missing source condition for {name}: {rows}")
    record.setdefault("rejected", {})[name] = hits
    return hits


def loop_controls(folder, record, text):
    end = "    cpp_report\nend Erase\n"
    bound = text[:text.index("    cpp_vc_next")]
    weak = bound.replace("valid k := k ≤ xs.length", "valid k := k ≤ 2147483647")
    weak = weak.replace("rw [lengthOf]; omega", "rw [lengthOf]; simp; try omega")
    first = reject(folder, record, "Weak", weak + end, "arithmetic", "k < xs.length", "index.pure.bound")
    key = first[0]["id"]
    replay = weak.replace('cpp_replay "index.pure.bound"', f'cpp_replay "{key}"')
    again = reject(folder, record, "Replay", replay + end, "arithmetic", "k < xs.length", key)
    if first != again:
        raise ValueError("unstable replay")
    wrong = text[:text.index('    cpp_replay "next.footprint"')]
    wrong = wrong.replace("data := erased xs", "data _ := xs").replace("  · simp [remaining,erased]\n", "")
    wrong = wrong[:wrong.index('    cpp_report "index')] + wrong[wrong.index("    cpp_vc_next"):]
    reject(folder, record, "Incorrect", wrong + end, "footprint", "xs.set", "next.footprint")
    progress = bound + "    cpp_vc_next (k+1)\n    cpp_vc_auto\n" + end
    reject(folder, record, "Rank", progress, "progress", "rank", "next.progress")
    short = text[:text.index('  cpp_report "loop.initiation"')].replace("slots _ := 2", "slots _ := 1")
    reject(folder, record, "Cost", short + '  cpp_report "loop.cost"\nend Erase\n',
           "cost", "2 =", "loop.cost")
    return key


def cleanup_controls(folder, record, text):
    text = text.replace("\nend Erase", "  cpp_report\nend Erase")
    missing = text.replace("attribute [local cpp_resource] obligation", "")
    frames = reject(folder, record, "Missing", missing, "footprint", "guardOwn", "cleanup.ready")
    if len(frames) != 2 or not any("a < b" in row["assumptions"] for row in frames):
        raise ValueError("missing branch hypotheses or lost frame")
    no_law = text.replace("destroy γ c n a b (n+1) true, ", "")
    reject(folder, record, "Cleanup", no_law, "cleanup", "Cleaning")
    wrong = text.replace("    AttemptSpec := by", """    ∀ γ i order args k vs (c : Caller) n a b,
      gather order args = ([.loc x,.num a,.num b],vs) →
      escapesCleanup ex k = false → Fits n → n < 2147483647 → Fits a → Fits b →
      Call γ restore i fn order args (c.mem n) (point γ x c.generation n) k vs
        (fun e out v => iprop(
           ⌜v = [event] ∧
             (if a < b then e = .raised ex ∧ out = thrown c n ∧ out.load ex.loc = .ok (.num n)
              else e = .value (.num (n+1)) ∧ out = normal c n)⌝ ∗ point γ x c.generation n)) := by""")
    reject(folder, record, "Exceptional", wrong, "exceptional", "load ex.loc")


def audit():
    source = (ROOT / "tests/LogicDependencies.lean").read_text()
    checks = source[source.index("private def dependencies"):source.index("/-- A public tactic")]
    return """import Clearing
import SlotUpdate
import Releasing
import Lean
open Lean Theseus Theseus.Logic
""" + checks + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let prior := header.moduleNames.toList.filter fun m =>
    [`Theseus.Applications,`Theseus.Library,`Theseus.Trial].any (·.isPrefixOf m)
  importBarrier [`Clearing,`SlotUpdate] (prior ++ [`Releasing])
  importBarrier [`Releasing] ((prior.erase `Theseus.Applications.RestoreContracts) ++
    [`Clearing,`SlotUpdate,`Theseus.Logic.Witnesses])
  let ban := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.traverse,
    `Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.Logic.Witnesses,`Theseus.Logic.adequacy]
  for m in header.moduleNames, data in header.moduleData do
    if [`Clearing, `SlotUpdate, `Releasing].contains m then
      audit s!"all {m}" (data.constants.toList.map (·.name)) ban []
  audit "range" [``Erase.clearAll] ban [``Erase.program, ``Framework.VC.loop, ``Framework.VC.advance,
    ``Framework.Buffer.Runs.annotate, ``Framework.Buffer.Runs.write, ``Indexed.slice.update,
    ``Framework.Definition.position, ``Erase.lengthOf, ``Erase.oneMore]
  audit "effect" [``Erase.write] ban [``Erase.program, ``Framework.VC.Effects.finish,
    ``Framework.VC.Effects.store, ``Indexed.write]
  let framed := [``Erase.program, ``Framework.Statement.framedAssign, ``Indexed.write,
    ``Framework.Take.existsLeft, ``Framework.Take.pureLeft]
  audit "scalar frame" [``Erase.clearReferent] ban framed
  audit "slice frame" [``Erase.clearIndexed] ban (framed ++ [``Indexed.slice.focus, ``Framework.Take.restore])
  audit "exit" [``Erase.bothExits] ban [``Framework.Activation.Body.branch,
    ``Framework.Activation.Body.call, ``Framework.Activation.Body.raise, ``Framework.Activation.Body.ret,
    ``Framework.Activation.Cleaning.explicit, ``Framework.Activation.Cleaning.done]
namespace Erase
#print axioms lengthOf
#print axioms oneMore
#print axioms wrong
#print axioms clearAll
#print axioms write
#print axioms clearReferent
#print axioms clearIndexed
#print axioms obligation
#print axioms bothExits
end Erase
"""


def verify(folder, record, controls=True, cleanup=True):
    import_program(folder, record)
    text = (FIX / "ConditionsLoop.lean").read_text()
    slot = (FIX / "ConditionsStore.lean").read_text()
    exits = (FIX / "ConditionsCleanup.lean").read_text()
    if controls:
        key = loop_controls(folder, record, text)
        text = text.replace('cpp_replay "index.pure.bound"', f'cpp_replay "{key}"')
    if cleanup:
        cleanup_controls(folder, record, exits)
    logs = {}
    for module, body in [("Clearing", text), ("SlotUpdate", slot), ("Releasing", exits)]:
        screen(body)
        output = lean(folder, record, module, body)
        rows = messages(output)
        if module == "Clearing":
            current = [r for r in residuals(output) if r["id"].endswith("index.pure.bound")]
            if len(current) != 1 or (controls and current[0]["id"] != key):
                raise ValueError("lost repair target")
            record["bound"] = current[0]
        if module == "Releasing":
            if {r["class"] for r in rows if r.get("closed")} != {"normal", "exceptional"}:
                raise ValueError("missing branch")
        logs[module] = output
    record["conditions"] = totals(logs)
    code = audit()
    output = lean(folder, record, "Check", code)
    record["audited"] = check_axioms(code, output, "Erase")
    if record["audited"] != 9:
        raise ValueError("missing proof audits")


if __name__ == "__main__":
    os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "case.cpp").write_bytes((FIX / "erase.cpp").read_bytes())
        record = {}
        verify(folder, record)
        print("Verified loop, assignment, both exits and controls", record["conditions"])
