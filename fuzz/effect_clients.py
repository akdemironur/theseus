"""Opt-in direct integer reference updates, frames and repeated calls."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
from tempfile import mkdtemp
from time import monotonic
from typing import NamedTuple

from source_views import (BIN, ROOT, check_axioms, digest, execute, lean,
                          setup, translate, write)
from framework_measure import explicit_invocation

SEED = 549211
LOW, HIGH = -(2**31), 2**31 - 1


class Case(NamedTuple):
    form: int
    calls: int
    order: int
    initial: int
    style: int

    def first(self):
        # The literal -2147483648 would first form a wider positive operand.
        # Reach INT_MIN via the final decrementation instead.
        change = self.calls * (1, -1, 3, -2)[self.form]
        return (0, -17, 7, HIGH - max(change, 0), max(LOW + 1, LOW - change))[self.initial]

    def prediction(self):
        if not (0 <= self.form < 4 and 1 <= self.calls <= 16 and 0 <= self.order < 4
                and 0 <= self.initial < 5 and 0 <= self.style < 32):
            raise ValueError("outside the eligible domain")
        # Keep the independent object by identity even for equal payloads.
        x = self.order % 2
        frame = 1 - x
        heap = [self.first(), self.first()]
        outputs = []
        for _ in range(self.calls):
            old = heap[x]
            heap[x] = (old + 1, old - 1, old + 3, old - 2)[self.form]
            if not LOW <= heap[x] <= HIGH or heap[frame] != self.first():
                raise ValueError("unsafe update or frame loss")
            outputs.append(heap[x])
        a, b = (heap[x], outputs[-1]) if self.order < 2 else (outputs[-1], heap[x])
        u, v = a - heap[frame], b - heap[frame]
        answer = u + v + 128
        if not (-48 <= u <= 48 and -48 <= v <= 48 and 0 <= answer <= 255):
            raise ValueError("invalid observation or intermediate")
        return dict(allowed=[answer], locals=heap, outputs=outputs, frame=frame,
                    slots=2 + self.calls)

    def source(self):
        p, cell, keep, result = [f"{s}{self.style}" for s in ("value", "cell", "kept", "out")]
        gap = "\n" * (1 + self.style // 8)
        pad = " " * (1 + self.style % 8)
        expr = (f"++{p}", f"--{p}", f"{p} = {p} + 3", f"{p} = {p} - 2")[self.form]
        header = (f"#pragma once{gap}inline int adjust(int& {p}) {{{gap}"
                  f"{pad}{expr};\n{pad}return {p};\n}}\n")
        names = [cell, keep] if self.order % 2 == 0 else [keep, cell]
        lines = [f"int {name} = {self.first()};" for name in names]
        for index in range(self.calls):
            out = f"{result}_{index}"
            lines.append(f"int {out} = adjust({cell});")
        a, b = (cell, out) if self.order < 2 else (out, cell)
        lines.append(f"return ({a} - {keep}) + ({b} - {keep}) + 128;")
        client = f'#include "adjust.hpp"{gap}int main() {{\n' + "".join(
            f"{pad}{line}\n" for line in lines) + "}\n"
        return header, client

    def shape(self):
        # Identity and use order are relevant even when both literals agree.
        return self.form, self.calls, self.order, self.first() < 0

    def smaller(self):
        for other in stream("shrink", *self):
            if (other.form != self.form or other[2:4] != self[2:4]
                    or (other.calls == 1) != (self.calls == 1) or sum(other) >= sum(self)):
                raise ValueError("invalid shrink")
            yield other

    def update(self):
        return ("n + 1", "n - 1", "n + 3", "n - 2")[self.form]

    def result(self, wrong=False):
        change = ("1", "(-1)", "3", "(-2)")[self.form]
        return f"(128 + {1 if wrong else 2} * {change} * {self.calls})"

    def body(self):
        z = self.update()
        return f"""import Theseus.Framework.Reference
import Library
open Theseus Theseus.Logic Theseus.Framework
namespace Views
theorem implementation {{p : Program}} (link : Header.Linked library p)
    (n : Int) (_input : Fits n) (room : Fits ({z})) :
    Write p "adjust" n ({z}) ({z}) := by
  cpp_verify using link
end Views
"""

    def caller(self, limited=False):
        z = self.update()
        condition = ""
        if limited:
            # Synthetic budget sufficient for one fewer monotone update.
            step = (1, -1, 3, -2)[self.form]
            last = self.first() + (self.calls - 1) * step
            relation = "<" if step > 0 else ">"
            condition = f" n {relation} ({last}) →"
        return f"""import Theseus.Framework.Client
import Program
open Theseus Theseus.Logic
namespace Views
theorem caller (spec : ∀ n, Fits n → Fits ({z}) →{condition}
    RefEffect program (refName "adjust") n ({z})) :
    VerifiedMain program (· = {self.result()}) (fun _ => False) := by
  cpp_client
end Views
"""

    def link(self):
        return f"""import Body
import Caller
open Theseus Theseus.Logic
namespace Views
theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide
theorem verified : VerifiedMain program (· = {self.result()}) (fun _ => False) :=
  caller fun n fit room => (implementation linked n fit room).spec
end Views
"""

    def witness(self):
        return f"""import Theseus.Library.Execution
import Theseus.Logic.WP
import Program
open Theseus Theseus.Logic
namespace Views
set_option maxRecDepth 65536
theorem witness : OutcomeOf program (.normal {self.result()}) :=
  Library.Execution.witness 2000 (by decide +kernel)
theorem rejected : ¬ VerifiedMain program (· = {self.result(True)}) (fun _ => False) := by
  intro wrong
  have h := Outcome.normal.inj (wrong.only witness)
  exact (by decide +kernel : ({self.result()} : Int) ≠ {self.result(True)}) h
end Views
"""


EDGES = (Case(0, 1, 0, 3, 0), Case(1, 2, 1, 4, 7),
         Case(2, 3, 2, 3, 15), Case(3, 4, 3, 4, 31))
STRESS = tuple(Case(0, n, 0, 2, 0) for n in (1, 2, 4, 8, 16))


def stream(action, *args, **settings):
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env.update({f"EPHYRA_{k}": str(v) for k, v in settings.items()})
    output = subprocess.check_output([BIN / "effect_clients", action, *map(str, args)],
                                     cwd=ROOT, env=env, text=True, timeout=60)
    return [Case(*map(int, line.split())) for line in output.splitlines()]


def audit(case):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    resume = ",``Framework.Client.resumeEffect" if case.calls > 1 else ""
    return """import Link
import Evidence
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + f"""
namespace Views
theorem exactSet (o : Outcome) : OutcomeOf program o ↔ o = .normal {case.result()} :=
  ⟨verified.only, fun h => h.symm ▸ witness⟩

#print axioms implementation
#print axioms caller
#print axioms linked
#print axioms verified
#print axioms witness
#print axioms rejected
#print axioms exactSet
end Views
""" + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let excluded := [`Theseus.Library,`Theseus.Trial,`Theseus.Applications,`Theseus.Fixture,
    `Theseus.Examples,`Theseus.Logic.Programs,`Theseus.Logic.Witnesses]
  let banned := excluded ++ [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.Steps,
    `Theseus.RollbackTrace.record,`Theseus.AllocationTrace.record,`Theseus.CoreLife.ground,
    `Theseus.CoreLife.Accepted,`Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.RollbackTrace.Walk,
    `Theseus.Logic.adequacy,`Views.witness,`Views.rejected,`Views.exactSet]
  let unavailable := h.moduleNames.toList.filter fun m => excluded.any (·.isPrefixOf m)
  importBarrier [`Body] ([`Caller,`Program,`Link,`Evidence] ++ unavailable)
  importBarrier [`Caller] ([`Body,`Library,`Link,`Evidence] ++ unavailable)
  importBarrier [`Link] (`Evidence :: unavailable)
  importBarrier [`Evidence] [`Body,`Caller,`Link,`Theseus.Framework.Client]
  for mod in h.moduleNames, data in h.moduleData do
    if [`Body,`Caller,`Library,`Program,`Link,`Evidence].contains mod then
      audit s!"all declarations of {mod}" (data.constants.toList.map (·.name))
        (if mod == `Evidence then [] else banned) []
  audit "body" [``Views.implementation]
    ([``Views.program,``Views.caller,``VerifiedMain] ++ banned)
    [``Views.library,``Framework.Definition.write,``Header.Linked.function,``Framework.WriteReturn.ret]
  audit "caller" [``Views.caller]
    ([``Views.implementation,``Views.library,``Views.linked,``Framework.Write] ++ banned)
    [``Views.program,``Framework.Client.frameEffect,``Framework.Client.direct,
     ``Source.Reads.kept,``Source.Finish.ret,``Triple.use,``RefEffect""" + resume + """]
  audit "link" [``Views.verified] banned
    [``Views.implementation,``Views.caller,``Views.linked,``Views.program,``Framework.Write.spec]
  audit "witness" [``Views.witness] [``Views.verified,``VerifiedMain,``wp]
    [``Views.program,``initial_sound,``OutcomeOf]
  audit "refutation" [``Views.rejected] [``Views.verified] [``Views.witness,``VerifiedMain.only]
  audit "exact" [``Views.exactSet] [] [``Views.verified,``Views.witness,``VerifiedMain.only]
"""


def check_generator():
    stream("check")
    draws = stream("draw", SEED=SEED, TESTS=512)
    if (len(draws) != 512 or len({c.shape() for c in draws}) < 120
            or len({c.source() for c in draws}) < 480):
        raise ValueError("insufficient diversity")
    for case in (*draws, *EDGES, *STRESS):
        case.prediction()
        if (not explicit_invocation(case.body(), "Views.implementation", "body")
                or not explicit_invocation(case.caller(), "Views.caller", "client")):
            raise ValueError("expected the common invocation")
    for i in (0, 1, 2, 3, 511):
        case = draws[i]
        if stream("draw", TESTS=0, REPLAY=f"{SEED}:{i}") != [case]:
            raise ValueError("replay mismatch")
        while smaller := next(case.smaller(), None):
            case = smaller
        if case.style or case.calls > 2:
            raise ValueError("incomplete reduction")
    frozen = digest(json.dumps([(c, c.source(), c.prediction(), c.body(), c.caller())
                               for c in (*draws[:4], *EDGES, *STRESS)], sort_keys=True))
    if frozen != "39d2985eb08ecef71bd3b4a885d2ce8b9356e098a1f4acad92183c25e4576922":
        raise ValueError("changed development inputs")
    return frozen


def exercise(folder, case, point):
    start = monotonic()
    folder.mkdir()
    replay = (f"python3 fuzz/effect_clients.py --edge {point[5:]}" if point.startswith("edge-")
              else "python3 fuzz/effect_clients.py --stress" if point.startswith("stress-")
              else f"EPHYRA_TESTS=0 EPHYRA_REPLAY={point} python3 fuzz/effect_clients.py")
    if folder.name.startswith("reduction-"):
        replay += " --shrink"
    record = dict(point=point, replay=replay, stage="prediction", case=case._asdict())
    try:
        prediction = case.prediction()
        header, caller = case.source()
        proofs = {"Body": case.body(), "Caller": case.caller(), "Link": case.link(),
                  "Limit": case.caller(True), "Evidence": case.witness(), "Audit": audit(case)}
        record.update(spec=prediction, shape=case.shape(), header_sha256=digest(header),
                      caller_sha256=digest(caller), proofs={k: digest(v) for k, v in proofs.items()})
        (folder / "adjust.hpp").write_text(header)
        (folder / "case.cpp").write_text(caller)
        write(folder / "input.json", record)
        translate(folder, record, None)
        execute(folder, record)
        for mod in ("Library", "Program", "Caller", "Body", "Link"):
            lean(folder, record, mod, proofs.get(mod))
        log = lean(folder, record, "Limit", proofs["Limit"], status=1)
        # The denied input is the last step's argument. Check the actual call site.
        line = next((i, row) for i, row in reversed(list(enumerate(caller.splitlines(), 1)))
                    if "adjust(" in row)
        site = f"case.cpp:{line[0]}:{line[1].index('adjust(') + 1}"
        if (log.count("error:") != 1 or "unsolved goals" not in log or site not in log
                or log.count("⊢ ") != 1
                or not any(op in log.split("⊢ ")[1] for op in (" < ", " > "))):
            raise ValueError("wrong failure stage or obligation on synthetic contract")
        record["denied_input"] = site
        lean(folder, record, "Evidence", proofs["Evidence"])
        report = lean(folder, record, "Audit", proofs["Audit"])
        record["axiom_reports"] = check_axioms(proofs["Audit"], report, "Views")
        record["stage"] = "complete"
    except Exception as error:
        record["error"] = str(error)
        raise
    finally:
        record["wall_s"] = monotonic() - start
        write(folder / "manifest.json", record)
    print(folder.name, point, case, "passed", flush=True)
    return record


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--edge", type=int, choices=range(len(EDGES)))
    mode.add_argument("--boundaries", action="store_true")
    mode.add_argument("--stress", action="store_true")
    parser.add_argument("--shrink", action="store_true")
    args = parser.parse_args()
    script = Path(__file__).resolve()
    crate = script.with_name("Cargo.toml")
    subprocess.run(["cargo", "build", "--manifest-path", crate, "--locked", "--example",
                    "effect_clients", "--example", "proofs"], cwd=ROOT, check=True)
    frozen = check_generator()
    if args.check:
        print("effect_clients generator, diversity, replay and shrinker passed", frozen)
        return
    if args.edge is not None:
        cases = [(f"edge-{args.edge}", EDGES[args.edge])]
    elif args.stress:
        cases = [(f"stress-{c.calls}", c) for c in STRESS]
    else:
        settings = {k: os.environ["EPHYRA_" + k] for k in ("SEED", "TESTS", "REPLAY")
                    if os.environ.get("EPHYRA_" + k)}
        labels = [f'{settings.get("SEED", SEED)}:{i}' for i in range(int(settings.get("TESTS", 4)))]
        if "REPLAY" in settings:
            labels.insert(0, settings["REPLAY"])
        cases = list(zip(labels, stream("draw", **settings), strict=True))
        if args.boundaries:
            cases.extend((f"edge-{i}", c) for i, c in enumerate(EDGES))
    if not cases or (args.shrink and (len(cases) != 1 or not os.environ.get("EPHYRA_REPLAY"))):
        parser.error("need cases, --shrink requires a single replay with EPHYRA_TESTS=0")
    work = Path(mkdtemp(prefix="theseus-effect-clients-"))
    print(work, flush=True)
    setup(work)
    summary = dict(planned=cases, input_freeze=frozen, passed={}, failures={},
                   code={script.name: digest(script.read_text()),
                         "effect_clients.rs": digest(
                             (script.parent / "examples/effect_clients.rs").read_text()),
                         "framework_measure.py": digest(
                             (ROOT / "scripts/framework_measure.py").read_text())},
                   sources=len({c.source() for _, c in cases}), shapes=len({c.shape() for _, c in cases}))
    write(work / "summary.json", summary)
    for i, (point, case) in enumerate(cases):
        key = f"case-{i}"
        try:
            record = exercise(work / key, case, point)
            summary["passed"][key] = {k: record["commands"][k]["wall_s"] for k in
                                      ("Body", "Caller", "Link", "Limit", "Evidence", "Audit")}
        except Exception as error:
            summary["failures"][key] = str(error)
            print(key, point, str(error)[:500], file=sys.stderr)
        finally:
            summary["peak_child_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            write(work / "summary.json", summary)
    records = [json.loads(p.read_text()) for p in work.glob("case-*/manifest.json")]
    summary.update(complete_sets=sum(r.get("complete", False) for r in records),
                   native_runs=sum(len(r.get("native", [])) for r in records))
    write(work / "summary.json", summary)
    print(f'{len(summary["passed"])}/{len(cases)} audited pairs, {summary["sources"]} sources, '
          f'{summary["shapes"]} shapes')
    if summary["failures"]:
        raise SystemExit(1)
    if args.shrink:
        point, c = cases[0]
        path = [c]
        while smaller := next(c.smaller(), None):
            exercise(work / f"reduction-{len(path)}", smaller, point)
            c = smaller
            path.append(c)
        write(work / "minimum.json", dict(kind="synthetic denied final precondition",
                                          point=point, cases=path))


if __name__ == "__main__":
    main()
