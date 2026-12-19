"""Opt-in search caller campaign. See SearchClients.md."""
from argparse import ArgumentParser
from dataclasses import asdict
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import mkdtemp

from proof_campaign import BOUNDARIES, Case, stream, execute
from proof_search import HEADER, SELECTION, Search
from source_views import ROOT, setup, digest, write, run, check_axioms

LINK = ["--link", HEADER, "--include", str(Path(HEADER).parent), "--instantiate", SELECTION]


def variant(case, guard):
    call = case.library()
    spec = call.spec()
    answer, = spec["allowed"]
    if not (0 <= spec["first"] <= spec["last"] <= len(spec["inputs"]) == call.capacity):
        raise ValueError("invalid interval")
    source = call.source()
    names = {"a": "samples_", "r": "window_"}
    if guard:
        other = Search(case.shape ^ 1, case.n, case.k)
        probe = other.spec()
        early = 31 + case.shape
        name = "cursor_index" if other.cursor else "pointer_index"
        source = source.replace("    return int", f"    if (search::{name}(a, r)) return {early};\n"
                               "    return int")
        if probe["allowed"] != [answer]:
            raise ValueError("inconsistent interface instantiations")
        spec["probe"] = probe
        spec["calls"] = 1 if answer else 2
        spec["allowed"] = [early if answer else 0]
        spec["paid"] = probe["private_slots"] + (0 if answer else spec["private_slots"])
    else:
        spec.update(calls=1, paid=spec["private_slots"])
    source = re.sub(r"\b(a|r)\b", lambda m: names[m[1]] + str(case.k), source)
    source = source.replace("\n    ", "\n" + " " * (1 + case.n % 7))
    return source, spec


def translate(folder, record, source):
    cli = os.environ["THESEUS"]
    for file in [HEADER, SELECTION]:
        (folder / file).parent.mkdir(exist_ok=True, parents=True)
        shutil.copy2(ROOT / file, folder / file)
    (folder / "case.cpp").write_text(source)
    out = folder / "Program.lean"
    cmd = [cli, "import", "case.cpp", out.name, "--name", "Probe.program", *LINK]
    selection = folder / SELECTION
    saved = selection.read_text()
    selection.write_text(saved + "// previous selection source\n")
    try:
        run(folder, record, "previous", *cmd, "--write")
    finally:
        selection.write_text(saved)
    old = out.read_bytes()
    stale = run(folder, record, "stale", *cmd, status=1)
    if old != out.read_bytes() or not stale.startswith("Missing or stale translation "):
        raise ValueError("wrong stale selection response")
    run(folder, record, "generate", *cmd, "--write")
    imported = out.read_text()
    run(folder, record, "fresh", *cmd)
    inputs = {x: digest((folder / x).read_text()) for x in ("case.cpp", HEADER, SELECTION)}
    if imported != out.read_text() or not all(d in imported for d in inputs.values()):
        raise ValueError("translation is missing source digests")
    record.update(inputs=inputs, program=digest(imported))


def caller(selection, result, count=1):
    contracts = " ".join(f"(s{i} : Spec program Selection.{selection}.template)" for i in range(count))
    return f"""import Program
import Theseus.Applications.SeekClient.Interface
namespace Probe
open Theseus Library.Search Logic

theorem caller {contracts} :
    VerifiedMain program (· = {result}) (fun _ => False) := by cpp_client

end Probe
"""


def audit(paid):
    source = (ROOT / "tests/LogicDependencies.lean").read_text()
    checks = source[source.index("private def dependencies"):source.index("/-- A public tactic")]
    return """import Caller
import Lean
namespace Probe
open Lean Theseus Theseus.Logic
open Theseus.Applications.SeekClient

private def args := cpp_select% (Framework.Aggregate.arguments Library.Search.Spec program)
private def charges (q : Request) : Nat :=
  match q.probe with
  | none => slots q.input
  | some probe => slots (probe.query q.input) + if q.input.answer = 0 then slots q.input else 0

theorem cost : charges args = """ + str(paid) + """ := rfl
#print axioms cost
#print axioms caller
""" + checks + """
set_option maxHeartbeats 10000000
run_cmd Lean.Elab.Command.liftCoreM do
  let mods := (← getEnv).header.moduleNames.toList
  for mod in mods do
    if (`Theseus.Applications.Seek).isPrefixOf mod || (`Theseus.Library.Search.Implementation).isPrefixOf mod ||
       mod == `Theseus.Library.Search.Library || mod == `Theseus.Library.Search.Client ||
       mod == `Theseus.Library.Search.Link || mod == `Theseus.Applications.SeekLink ||
       mod == `Theseus.Library.Search.Witness || mod == `Theseus.Applications.SeekWitness then
      throwError "unexpected module {mod}"
  audit "Abstract caller" [``caller] [``Theseus.run,``OutcomeOf,``Theseus.explore,``adequacy]
    [``program,``Framework.Aggregate.close,``Framework.Aggregate.parse,
      ``Applications.SeekClient.callAt,``Applications.SeekClient.cleanup,``Library.Search.Spec.framed,
      ``Framework.ResultGuard.returnAt,``Library.Search.values.join,``Library.Search.values.split]

end Probe
"""


def link(selection, answer):
    return f"""import Caller
import Theseus.Applications.Seek.Implementation
import Theseus.Logic.Normal
namespace Probe
open Theseus Library.Search Logic

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  caller (Applications.Seek.implementation linked .{selection})

theorem safe : NormalResult program {answer} := verified.normal

#print axioms linked
#print axioms verified
#print axioms safe
end Probe
"""


def trial(folder, case, guard, controls, base):
    folder.mkdir()
    (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")
    source, spec = variant(case, guard)
    record = dict(case=asdict(case), spec=spec, guard=guard, controls=[])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), base)))

    def build(mod, text=None, status=0):
        if text:
            (folder / f"{mod}.lean").write_text(text)
        out = run(folder, record, mod, "lean", "-j1", "-R", ".", "-o", f"{mod}.olean",
                  f"{mod}.lean", status=status, env=env)
        if text and not status:
            record.setdefault("audits", {})[mod] = check_axioms(text, out, "Probe")
        return out

    try:
        translate(folder, record, source)
        record["stage"] = "execution"
        # Match the existing search campaign budget. Require a complete set.
        execute(folder, spec["allowed"], record, nodes=10_000_000, link=LINK)
        build("Program")
        selection = spec["selection"]
        answer, = spec["allowed"]
        build("Caller", caller(selection, answer))
        record["automatic"] = True
        build("Audit", audit(spec["paid"]))
        build("Link", link(selection, answer))
        if controls:
            other = Search(case.shape ^ 2, case.n, case.k).selection
            for name, claim, tag in [
                    ("Wrong", caller(selection, answer + 1), "case answer"),
                    ("Capacity", caller(other, answer), "no compatible dictionary"),
                    ("Ambiguous", caller(selection, answer, 2), "ambiguous dictionaries")]:
                out = build(name, claim, status=1)
                if tag not in out or "unsolved goals" not in out or "case.cpp" not in out:
                    raise ValueError(f"wrong {name} diagnostic {out[:800]}")
                record["controls"].append(name)
        record["stage"] = "complete"
    finally:
        write(folder / "record.json", record)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    if "EPHYRA_TESTS" not in os.environ:
        parser.error("set EPHYRA_TESTS explicitly")
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "proofs"], cwd=ROOT, check=True)
    cases = stream("draw", "search")
    if args.boundaries:
        cases += [Case("search", *row) for row in BOUNDARIES["search"]]
    if not cases:
        parser.error("no cases selected")
    work = Path(mkdtemp(prefix="theseus-seek-")).resolve()
    print(work, flush=True)
    setup(work)
    # Native import elaborates the generated term from the case directory.
    # Exclude any inherited overlay, including previous case-local oleans.
    clean = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT,
                                   env=clean, text=True, timeout=60).strip()
    os.environ["LEAN_PATH"] = base
    summary = dict(cases=[asdict(c) for c in cases], passed=[], failed={},
                   driver=digest(Path(__file__).read_text()),
                   settings={k: v for k, v in os.environ.items() if k.startswith("EPHYRA_")})
    write(work / "summary.json", summary)
    for i, case in enumerate(cases):
        for guard in [False, True]:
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
