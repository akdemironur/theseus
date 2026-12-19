"""Replay byte-identical pointer and iterator clients through the public contracts."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
import subprocess
from tempfile import mkdtemp
from time import monotonic

from comparison_cases import frozen, spec_hash
from proof_campaign import ROOT, checked, draws, execute, screen
from search_clients import HEADER, LINK, Search, audit, caller, link, translate
from source_views import setup, digest, write, run, check_axioms
from framework_measure import explicit_invocation


def witness(answer):
    return f"""import Program
import Theseus.Library.Execution
namespace Probe
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
theorem witness : OutcomeOf program (.normal {answer}) :=
  Library.Execution.witness 2000 (by decide +kernel)
#print axioms witness
end Probe
"""


def evidence(case, answer):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    other = Search(case.shape ^ 2, case.n, case.k).selection
    return """import Link
import Witness
import Audit
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + f"""
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let banned := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.OutcomeOf,`Theseus.Reaches,
    `Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,`Theseus.Library.Search.implementation]
  importBarrier [`Witness] [`Audit,`Link,`Caller]
  importBarrier [`Caller] [`Audit,`Link,`Witness,`Theseus.Applications.Seek.Implementation]
  importBarrier [`Link] [`Witness,`Audit,`Theseus.Library.Search.Implementation]
  audit "caller" [``Probe.caller] banned [``Probe.program,``Framework.Aggregate.close]
  audit "link" [``Probe.verified] banned
    [``Probe.program,``Probe.linked,``Probe.caller,``Applications.Seek.implementation]
  audit "adequacy" [``Probe.safe] [``Theseus.run,``Probe.witness] [``Probe.verified,``adequacy]
  audit "witness" [``Probe.witness] [``Probe.verified,``Probe.caller,``VerifiedMain]
    [``Probe.program,``initial_sound]

namespace Probe
open Library.Search
private def q := cpp_select% (Framework.Aggregate.arguments Spec program)
theorem admissible : Caller.Conditions q.file q.input :=
  Applications.SeekClient.accepted (by decide)
theorem inhabited : ∃ f a, Caller.Conditions f a := ⟨_,_,admissible⟩
set_option maxRecDepth 8192 in
theorem entry : Caller.Entry q.file q.input program := by constructor <;> rfl

theorem reject_wrong_capacity :
    q.input.d.fn q.input.mode ≠ Selection.{other}.template.fn q.input.mode :=
  Selection.distinct q.input.c .{other} q.input.mode q.input.mode (.inl (by decide))

theorem reject_foreign_end (m : Memory) (i j : Iter.Position) (ne : i.owner ≠ j.owner) :
    ¬ Iter.Span m i j := fun h => ne h.same

theorem reject_wrong_result : ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro bad
  have := Outcome.normal.inj (bad.only witness)
  omega

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal {answer} :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩

#print axioms admissible
#print axioms inhabited
#print axioms entry
#print axioms reject_wrong_capacity
#print axioms reject_foreign_end
#print axioms reject_wrong_result
#print axioms exactResult
end Probe
"""


def stale(folder, record):
    out, source, header = [folder / f for f in ("Program.lean", "case.cpp", HEADER)]
    cmd = [os.environ["THESEUS"], "import", source.name, out.name, "--name", "Probe.program", *LINK]
    for name, target, edited in [
            ("stale_source", source, source.read_text()+"// stale\n"),
            ("stale_header", header, header.read_text()+"// stale\n"),
            ("edited_id", out, out.read_text().replace('"d0"', '"d999"', 1))]:
        previous = target.read_text()
        if previous == edited:
            raise ValueError(f"ineffective edit in {target}")
        target.write_text(edited)
        try:
            before = out.read_bytes()
            log = run(folder, record, name, *cmd, status=1)
            if before != out.read_bytes() or not log.startswith("Missing or stale translation "):
                raise ValueError(f"wrong rejection {name}")
            record["controls"].append(name)
        finally:
            target.write_text(previous)
    run(folder, record, "restored", *cmd)


def exercise(folder, case, point, controls, base):
    folder.mkdir()
    spec, source = case.spec(), case.render("source")
    start = monotonic()
    record = dict(point=point, case=asdict(case), spec=spec, source_sha256=digest(source),
                  structure_sha256=digest(case.structure()), spec_sha256=spec_hash(spec),
                  controls=[], automatic_client=False, stage="import")
    write(folder / "input.json", record)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), base)))
    (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")

    def build(mod, text=None, expect=0, reason=None):
        if text:
            if mod not in ("Audit", "Final"):
                screen(text)
            (folder / f"{mod}.lean").write_text(text)
        out = run(folder, record, mod, "lean", "-j1", "-R", ".", "-o", f"{mod}.olean",
                  f"{mod}.lean", status=int(bool(reason)), env=env)
        if reason:
            if reason not in out or "unsolved goals" not in out or "case.cpp" not in out:
                raise ValueError(f"wrong {mod} diagnostic {out[:800]}")
            record["controls"].append(mod)
        elif text and check_axioms(text, out, "Probe") != expect:
            raise ValueError(f"incomplete axiom report in {mod}")

    try:
        translate(folder, record, source)
        record["controls"].append("stale_selection")
        if controls:
            stale(folder, record)
        record["stage"] = "execution"
        execute(folder, spec["allowed"], record, nodes=10_000_000, link=LINK)
        build("Program")
        selection = spec["selection"]
        answer, = spec["allowed"]
        code = caller(selection, answer)
        if not explicit_invocation(code, "Probe.caller", "client"):
            raise ValueError("expected common invocation")
        build("Caller", code)
        build("Audit", audit(spec["private_slots"]), 2)
        build("Link", link(selection, answer), 3)
        build("Witness", witness(answer), 1)
        build("Final", evidence(case, answer), 7)
        if controls:
            other = Search(case.shape ^ 2, case.n, case.k).selection
            build("Wrong", caller(selection, answer + 1), reason="case answer")
            build("Capacity", caller(other, answer), reason="no compatible dictionary")
            build("Ambiguous", caller(selection, answer, 2), reason="ambiguous dictionaries")
        record["controls"].extend(["wrong_capacity", "foreign_end", "wrong_result"])
        run(folder, record, "kernel", "leanchecker", "Program", "Caller", "Audit", "Link",
            "Witness", "Final", env=env)
        record.update(stage="pass", automatic_client=True)
    except Exception as exc:
        record["error"] = str(exc)
    record["elapsed"] = monotonic()-start
    write(folder / "result.json", record)
    print(point, record["stage"], record.get("error", "")[:850], flush=True)
    return record


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--frozen", action="store_true")
    mode.add_argument("--direct", action="store_true")
    parser.add_argument("--point", help="restrict --frozen to one SEED:INDEX or edge-INDEX")
    args = parser.parse_args()
    if args.point and not args.frozen:
        parser.error("--point requires --frozen")
    work = Path(mkdtemp(prefix="theseus-seek-launch-")).resolve()
    print(work, flush=True)
    setup(work)
    checked("cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked", "--example", "proofs")
    (work / "regressions").mkdir()
    os.environ["EPHYRA_REGRESSIONS_DIR"] = str(work / "regressions")
    clean = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                   env=clean, text=True, timeout=60).strip()
    os.environ["LEAN_PATH"] = base
    tasks = frozen("search", args.point) if args.frozen else [(c,p) for _,p,c in draws("search")]
    if not tasks:
        parser.error("empty selection")
    summary = dict(selection=vars(args), driver=digest(Path(__file__).read_text()),
                   planned=[(asdict(c),point) for c,point in tasks])
    write(work / "summary.json", summary)
    records = [exercise(work / f"{i:03}", c, p, i == 0 or p.endswith(":0"), base)
               for i, (c, p) in enumerate(tasks)]
    summary.update(passed=sum(r["automatic_client"] for r in records),
                   failures=[r["point"] for r in records if not r["automatic_client"]],
                   shapes=len({r["structure_sha256"] for r in records}),
                   sources=len({r["source_sha256"] for r in records}))
    write(work / "summary.json", summary)
    if summary["failures"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
