"""The same public counting mode with subtraction and a private by-value copy."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from framework_conditions import ROOT, FIX, screen
from source_views import check_axioms, lean, run
from framework_measure import explicit_invocation


def audit():
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    return """import CountedLink
import CountedWitness
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let prior := [`Theseus.Logic.Many,`Theseus.Logic.LoopClient,`Theseus.Logic.LoopLink,
    `Theseus.Logic.Programs,`Theseus.Logic.Bump]
  importBarrier [`CountedClient] (`CountedBody :: `CountedDebit :: `CountedWitness :: prior)
  importBarrier [`CountedBody] (`CountedClient :: `CountedDebit :: `CountedWitness :: prior)
  importBarrier [`CountedDebit] (`CountedClient :: `CountedBody :: `CountedWitness :: prior)
  importBarrier [`CountedWitness] [`CountedClient,`CountedDebit,`CountedBody,`CountedLink]
  let ban := [`Theseus.run,`Theseus.explore,`Theseus.traverse,`Theseus.Steps,`Theseus.Logic.adequacy,
    `Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.Applications,`Theseus.Library]
  let header := (← getEnv).header
  for name in header.moduleNames, data in header.moduleData do
    if [`CountedDebit,`CountedBody,`CountedClient,`CountedLink,`CountedWitness].contains name then
      audit s!"all {name}" (data.constants.toList.map (·.name))
        (if name == `CountedWitness then [] else ban) []
  audit "lower" [``Budget.debit] ban [``Budget.program,``Framework.Definition.refSpec]
  audit "apply" [``Budget.settle] (``Budget.debit :: ban)
    [``Budget.program,``Framework.Counted.fromBody,``Framework.Counted.prove,
     ``Framework.Counted.advance,``counted_loop_canonical,``wp_loop_head]
  audit "open" [``Budget.client] (``Budget.debit :: ``Budget.settle :: ``counted_loop_canonical :: ban)
    [``Budget.program,``Framework.Counted.fromMain,``Framework.Counted.call,``counted_main,``Triple.use]
  audit "verified" [``Budget.verified] ban
    [``Budget.debit,``Budget.settle,``Budget.client,``Linked.close,``wp,``world]
  audit "seen" [``Budget.seen] [``VerifiedMain,``Triple,``Budget.verified]
    [``Budget.program,`Theseus.run,`Theseus.initial_sound]
namespace Budget
#print axioms debit
#print axioms settle
#print axioms client
#print axioms verified
#print axioms seen
end Budget
"""


def verify(folder, record):
    src = (FIX / "count_down.cpp").read_text()
    (folder / "case.cpp").write_text(src)
    for path in (".lake", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        (folder / path).symlink_to(ROOT / path)
    cmd = [os.environ["THESEUS"], "import", "case.cpp", "Program.lean", "--name", "Budget.program"]
    run(folder, record, "write", *cmd, "--write")
    run(folder, record, "read", *cmd)
    lean(folder, record, "Program")
    data = {}
    for mod, name in (("CountedClient", "client"), ("CountedBody", "settle"),
                      ("CountedDebit", "debit"), ("CountedLink", ""), ("CountedWitness", "")):
        code = (FIX / f"{mod}.lean").read_text()
        data[mod] = code
        screen(code)
        if name and not explicit_invocation(code, name, "client" if name == "client" else "body"):
            raise ValueError(f"unexpected proof invocation for {name}")
        lean(folder, record, mod, code)
    body = data["CountedBody"]
    client = data["CountedClient"]
    for mod, code, expect in (
        ("Wrong", body.replace("x-2*(k-r)", "x-2*(k-r)+1"), "unsolved goals"),
        ("Stale", body.replace('"debit"', '"fee"'), "found 0"),
        ("Ambiguous", body.replace("(op :", "(op dup :"), "found 2"),
        ("Missing", client.replace('"settle"', '"cancel"'), "unsolved goals"),
        ("Competing", client.replace("(contract :", "(contract other :"), "unsolved goals"),
        ("Post", client.replace("= 16", "= 17"), "unsolved goals"),
    ):
        screen(code)
        output = lean(folder, record, mod, code, status=1)
        errors = [line for line in output.splitlines() if "error" in line]
        if not errors or any(expect not in e for e in errors):
            raise ValueError(f"wrong negative result for {mod}: {errors}")
        if mod == "Wrong" and not any("toNat" in line and "+ 1 = x" in line
                                      for line in output.splitlines()):
            raise ValueError(f"initialization goal lost {output[:500]}")
        if mod in ("Missing", "Competing"):
            matches = 2 if mod == "Competing" else 0
            if f"found {matches}" not in output or "∃ z, CountEffect" not in " ".join(output.split()):
                raise ValueError(f"missing effect obligation {output[:500]}")
        if mod in ("Missing", "Competing", "Stale", "Ambiguous") and "case.cpp:" not in output:
            raise ValueError("missing source location")
    code = audit()
    report = lean(folder, record, "Audit", code)
    if check_axioms(code, report, "Budget") != 5:
        raise ValueError("missing counted audits")


if __name__ == "__main__":
    os.environ["THESEUS"] = str(Path(os.getenv("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve())
    with TemporaryDirectory() as tmp:
        verify(Path(tmp), {})
        print("Checked decreasing callback, open client, link, witness and six controls")
