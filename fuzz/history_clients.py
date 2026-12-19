"""Opt-in Ephyra histories for paired contracts. See docs/HistoryClients.md."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import mkdtemp

from proof_campaign import BOUNDARIES, Case, draws, execute, translate
from proof_mini import sample_proof
from proof_history import HEADER
from source_views import ROOT, setup, digest, write, run, check_axioms

LINK = ["--link", HEADER]


def variant(case, guard, original=False):
    if case.family == "mini":
        return case.library().source(), case.spec()
    call = case.library()
    spec = call.spec()
    source = call.source()
    if guard:
        early = 41 + case.shape % 17
        source = source.replace("  return v.capacity();",
                                f"  if (v.size()) return {early};\n  return v.capacity();")
        spec["early"] = bool(spec["sizes"][-1])
        if spec["early"]:
            spec["allowed"] = [early]
    n = len(spec["ops"])
    spec["room"] = 95 + n * (9 * (2 + n) + 27) + 2 * n + int(guard)
    if spec["room"] > 2**31 or not 0 <= spec["allowed"][0] <= 255:
        raise ValueError("outside the object or observation budget")
    if not all(0 <= size <= cap <= 31 for size, cap in
               zip(spec["sizes"], spec["capacities"], strict=True)):
        raise ValueError("invalid intermediate inventory")
    if original:
        if guard:
            raise ValueError("the original caller has no capacity probe")
        return source, spec
    names = r"\b(first|second|p|v|keep|code)\b"
    source = re.sub(names, lambda m: m[1] + "_" + str(case.shape), source)
    # Shift declaration ids and all locations away from the launch script.
    source = source.replace("int main", "int identity(int x) { return x; }\n\nint main")
    source = source.replace("\n  ", "\n" + " " * (1 + case.n % 7))
    return source, spec


def caller(answer, count=1):
    partners = " ".join(f"(h{i} : History.Spec program c.v c.pv s)" for i in range(count))
    return f"""import Program
import Theseus.Applications.Series.Interface
namespace Campaign
open Theseus Library.Mini Logic

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem caller {{c : Caller.Views}} {{s : Append.SourceView}}
    (ops : Caller.Spec program c) {partners} :
    VerifiedMain program (· = {answer}) (fun _ => False) := by cpp_client

end Campaign
"""


def dependency_checks():
    source = (ROOT / "tests/LogicDependencies.lean").read_text()
    return source[source.index("private def dependencies"):source.index("/-- A public tactic")]


def audit(spec):
    return """import Caller
import Lean
namespace Campaign
open Lean Theseus Theseus.Logic
open Library.Mini Applications.Series

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

private def args := cpp_select% (Framework.Companion.read Caller.Spec program)
theorem projected : History.output args.lines = """ + str(spec["capacities"][-1]) + """ ∧
    args.lines.foldl surviving 2 = """ + str(spec["sizes"][-1]) + """ := ⟨rfl,rfl⟩
theorem room : History.demand args.lines.length + extra args.probe = """ + str(spec["room"]) + """ := rfl
#print axioms projected
#print axioms room
#print axioms caller
""" + dependency_checks() + """
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Caller] [`Theseus.Library.Mini.Client,`Theseus.Library.Mini.ClientRules,
    `Theseus.Library.Mini.HistoryClientFrame,`Theseus.Library.Mini.HistoryClient,
    `Theseus.Library.Mini.HistoryRules,`Theseus.Library.Mini.HistorySource,
    `Theseus.Library.Mini.HistoryProgram,`Theseus.Applications.HistoryGuard,
    `Theseus.Library.Mini.HistoryWitness,`Theseus.Applications.SeriesWitness,
    `Theseus.Library.Mini.Implementation,`Theseus.Library.Mini.HistoryLink,
    `Theseus.Applications.Series.Public,`Theseus.Applications.SeriesLink]
  audit "Generated history caller" [``caller] [``Theseus.run,``OutcomeOf,``Theseus.explore,``adequacy]
    [``program,``Framework.Companion.verify,``Framework.Companion.read,``Framework.Sites.collect,
     ``runLines,``observe,``Framework.ResultGuard.returnAt,``History.rollback,``Caller.close]

end Campaign
"""


def recovering(answer):
    return f"""import Program
import Theseus.Applications.ReusingInput
namespace Campaign
open Theseus Library.Mini Applications.Reusing Logic

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem caller {{c : Caller.Views}} (ops : Caller.Spec program c) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  apply checked ops (cpp_select% (inspect program)) <;> rfl

end Campaign
"""


def recovery_audit(spec):
    (_, copy), (_, move) = spec["catches"]
    return f"""import Caller
import Lean
namespace Campaign
open Lean Theseus Theseus.Logic Library.Mini Applications.Reusing
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

private def req := cpp_select% (inspect program)
theorem observed : req.args.afterCopy = {copy} ∧ req.args.afterMove = {move} := ⟨rfl,rfl⟩
theorem room : 512 + 2 * req.args.noOps.length = {512 + 2*len(spec['extra'])} := rfl
#print axioms caller
#print axioms observed
#print axioms room
""" + dependency_checks() + """
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Caller] [`Theseus.Library.Mini.Client,`Theseus.Library.Mini.ClientRules,
    `Theseus.Library.Mini.ClientRollback,`Theseus.Library.Mini.ClientReuse,
    `Theseus.Library.Mini.ClientLink,`Theseus.Library.Mini.Program,`Theseus.Library.Mini.ClientSource,
    `Theseus.Library.Mini.Implementation,`Theseus.Applications.ReusingOpen]
  audit "Generated recovery caller" [``caller] [``Theseus.run,``OutcomeOf,``Theseus.explore,``adequacy]
    [``program,``Applications.Reusing.inspect,``Applications.Reusing.verify,``Framework.Sites.collect,
     ``Caller.copyAttemptRule,``Caller.moveAttemptRule,``Caller.successfulMove,``Caller.close]
end Campaign
"""


def witness(answer, record):
    return f"""import Program
import Theseus.Library.Execution
import Theseus.Library.Dynamic.InventoryWitness
namespace Campaign
open Theseus
set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 10000 (by decide +kernel)
#print axioms witness
""" + sample_proof(record["spec"]["schedule"], record["allocations"]) + """
#print axioms allocation_sample
end Campaign
"""


def link(answer, rollback):
    companion = "" if rollback else " (History.implementation linked)"
    required = "" if rollback else ",``History.implementation"
    return f"""import Caller
import Theseus.Library.Mini.Implementation
import Theseus.Logic.Normal
import Lean
namespace Campaign
open Lean Theseus Library Mini Logic

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller (Mini.implementation linked){companion}

theorem safe : NormalResult program {answer} := verified.normal

#print axioms linked
#print axioms verified
#print axioms safe
""" + dependency_checks() + f"""
set_option maxHeartbeats 10000000
run_cmd Lean.Elab.Command.liftCoreM do
  importBarrier [`Caller] [`Theseus.Library.Mini.Implementation,`Theseus.Applications.Series.Public]
  let bounded := [``Theseus.run,``Theseus.explore,``Theseus.traverse,``Theseus.Steps,``OutcomeOf]
  audit "Generated linked history" [``verified] (``adequacy :: bounded)
    [``caller,``linked,``Header.Linked,``Mini.implementation{required}]
  audit "Generated history prefixes" [``safe] bounded [``verified,``adequacy,``Theseus.Step]

end Campaign
"""


def trial(folder, case, guard, controls, base, original=False):
    folder.mkdir()
    source, spec = variant(case, guard, original)
    record = dict(case=asdict(case), spec=spec, guard=guard, controls=[], automatic=False)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), base)))

    def build(mod, text=None, status=0):
        if text:
            (folder / f"{mod}.lean").write_text(text)
        out = run(folder, record, mod, "lean", "-j1", "-R", ".", "-o", f"{mod}.olean",
                  f"{mod}.lean", status=status, env=env)
        if text and not status:
            record.setdefault("audits", {})[mod] = check_axioms(text, out, "Campaign")
        return out

    try:
        record["stage"] = "translation"
        (folder / HEADER).parent.mkdir(exist_ok=True, parents=True)
        shutil.copy2(ROOT / HEADER, folder / HEADER)
        (folder / "case.cpp").write_text(source)
        imported = translate(folder, controls, LINK)
        record.update(program=digest(imported), source=digest(source),
                      header=digest((folder / HEADER).read_text()))
        if controls:
            record["controls"] += ["stale_source", "edited_id", "stale_header"]
        build("Program")
        answer, = spec["allowed"]
        rollback = case.family == "mini"
        record["stage"] = "caller"
        build("Caller", recovering(answer) if rollback else caller(answer))
        record["stage"] = "audit"
        build("Audit", recovery_audit(spec) if rollback else audit(spec))
        record["stage"] = "link"
        build("Link", link(answer, rollback))
        # Require the checked link before passing the source to either compiler.
        record["stage"] = "execution"
        execute(folder, spec["allowed"], record, link=LINK)
        record["stage"] = "witness"
        build("Witness", witness(answer, record))
        record["stage"] = "controls"
        if controls and rollback:
            out = build("Wrong", recovering(answer + 1), status=1)
            if "rfl" not in out or "failed" not in out:
                raise ValueError(f"wrong result failure stage {out[:800]}")
            record["controls"].append("Wrong")
        if controls and not rollback:
            for name, claim, tag in [
                    ("Wrong", caller(answer + 1), "case answer"),
                    ("Missing", caller(answer, 0), "missing compatible companion"),
                    ("Ambiguous", caller(answer, 2), "ambiguous contracts")]:
                out = build(name, claim, status=1)
                if tag not in out or "unsolved goals" not in out or "case.cpp" not in out:
                    raise ValueError(f"wrong {name} diagnostic {out[:800]}")
                record["controls"].append(name)
        record["automatic"] = not rollback
        record["stage"] = "complete"
    finally:
        write(folder / "record.json", record)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--rollback", action="store_true",
                        help="assisted two-failure rollback family instead of paired automatic histories")
    args = parser.parse_args()
    if "EPHYRA_TESTS" not in os.environ:
        parser.error("set EPHYRA_TESTS explicitly")
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "proofs"], cwd=ROOT, check=True)
    family = "mini" if args.rollback else "history"
    cases = draws(family)
    if args.boundaries:
        cases += [("edge", str(i), Case(family, *row))
                  for i, row in enumerate(BOUNDARIES[family])]
    if not cases:
        parser.error("no cases selected")
    work = Path(mkdtemp(prefix="theseus-history-")).resolve()
    print(work, flush=True)
    setup(work)
    base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                   text=True, timeout=60).strip()
    summary = dict(cases=[(kind, key, asdict(c)) for kind, key, c in cases], passed=[], failed={},
                   driver=digest(Path(__file__).read_text()),
                   settings={k: v for k, v in os.environ.items() if k.startswith("EPHYRA_")})
    write(work / "summary.json", summary)
    for i, (_, _, case) in enumerate(cases):
        for guard in ([False] if args.rollback else [False, True]):
            name = f"{i:04d}-" + ("guarded" if guard else "direct")
            try:
                trial(work / name, case, guard, args.controls, base)
                summary["passed"].append(name)
                print(name, "passed", case, flush=True)
            except Exception as e:
                summary["failed"][name] = str(e)
                print(name, "failed", case, str(e), flush=True)
            write(work / "summary.json", summary)
    if summary["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
