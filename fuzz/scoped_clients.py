"""Opt-in Ephyra source, proof and native test for scoped workers."""
from argparse import ArgumentParser
from itertools import combinations
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
from tempfile import mkdtemp
from time import monotonic
from typing import NamedTuple

from source_views import BIN, ROOT, check_axioms, digest, lean, run, setup, write
from framework_measure import explicit_invocation

HERE = Path(__file__).resolve().parent
SEED = 470127
MAX = 2**31 - 1
EXTERNALS = ("_Z10lock_scopev", "_Z12unlock_scopev", "_Z7begin_aRi", "_Z7begin_bRi",
             "_Z5end_av", "_Z5end_bv")


class Case(NamedTuple):
    form: int
    left: int
    right: int
    initial: int
    style: int

    def counts(self):
        # Code zero means one outer guard. Other codes count nested blocks.
        return max(1, self.left), max(1, self.right)

    def prediction(self):
        if not all(0 <= n < lim for n, lim in zip(self, (4, 4, 4, 10, 32), strict=True)):
            raise ValueError("invalid worker grammar")
        left, right = self.counts()
        n = left + right
        # Each ordered release is a full expression inside one exclusive
        # critical section. All owner orders preserving each worker are legal.
        amount = 1 + self.form % 2
        xs = [self.initial + k * amount for k in range(n + 1)]
        if not (all(0 <= x <= MAX - amount for x in xs[:-1]) and 0 <= xs[-1] <= 255):
            raise ValueError("unsafe observation")
        orders = []
        for positions in combinations(range(n), left):
            orders.append([[int(i not in positions), xs[i], xs[i + 1]] for i in range(n)])
        return dict(exit=xs[-1], commits=xs[1:], histories=orders, scopes=n)

    def source(self):
        pad = " " * (1 + self.style % 8)
        gap = "\n" * (1 + self.style // 8)
        x, shared = f"value{self.style}", f"local{self.style}"
        cond, action = ((f"{x} < 2147483647", f"++{x};") if self.form % 2 == 0 else
                        (f"{x} <= 2147483645", f"{x} = {x} + 2;"))
        if self.form >= 2:
            action = "{ " + action + " }"
        header = (f"#pragma once{gap}inline int adjust(int& {x}) {{{gap}"
                  f"{pad}if ({cond}) {action}\n{pad}return {x};\n}}\n")
        lines = ['#include "adjust.hpp"', 'extern void lock_scope();', 'extern void unlock_scope();',
                 'struct Hold {', '  Hold() { lock_scope(); }', '  ~Hold() { unlock_scope(); }', '};']
        for suffix, count in (("a", self.left), ("b", self.right)):
            arg = f"{suffix}{self.style}"
            lines.append(f"void work_{suffix}(int& {arg}) {{")
            for i in range(max(count, 1)):
                if count:
                    lines.append(pad + "{")
                lines.extend((pad + f"Hold guard{i};", pad + f"adjust({arg});"))
                if count:
                    lines.append(pad + "}")
            lines.extend(("}", f"extern void begin_{suffix}(int&);", f"extern void end_{suffix}();"))
        lines.extend(("int main() {", f"  int {shared} = {self.initial};",
                      f"  begin_a({shared});", f"  begin_b({shared});",
                      "  end_a();", "  end_b();", f"  return {shared};", "}"))
        return header, gap.join(lines) + "\n"

    def smaller(self):
        for c in stream("shrink", *self):
            if c[:4] != self[:4] or c.style >= self.style:
                raise ValueError("invalid scoped shrink")
            yield c

    def contract(self):
        cond = "x < 2147483647" if self.form % 2 == 0 else "x ≤ 2147483645"
        return f"""import Theseus.Framework.Operation
namespace Views
def effect (x : Int) := if {cond} then x + {1 + self.form % 2} else x
end Views
"""

    def result(self):
        a, b = self.counts()
        return f"({self.initial} + {self.form % 2 + 1} * ({a} + {b}))"

    def caller(self, bad=False):
        result = self.result() + (" + 1" if bad else "")
        return f"""import Job
import Contract
open Theseus.Framework
namespace Views
theorem caller (spec : Operation program "adjust" effect) :
    client.Correct effect (· = {result}) := by
  cpp_client
end Views
"""

    def link(self):
        return f"""import Caller
import Body
open Theseus
namespace Views
theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide
theorem verified : client.Correct effect (· = {self.result()}) :=
  caller (implementation linked)
end Views
"""


BODY = """import Contract
import Library
open Theseus Theseus.Framework
namespace Views
theorem implementation {p : Program} (link : Header.Linked library p) :
    Operation p "adjust" effect := by
  cpp_verify using link
end Views
"""

JOB = """import Theseus.Framework.Scheduled
import Program
open Theseus.Framework.Scoped
namespace Views
def abi : ABI where
  guard := "Hold"
  lock := "lock_scope"
  unlock := "unlock_scope"
  start t := if t then "begin_b" else "begin_a"
  join t := if t then "end_b" else "end_a"
  worker t := if t then "work_b" else "work_a"
  operation := "adjust"
def client := cpp_workers% program abi
end Views
"""

EDGES = (Case(0, 0, 0, 0, 0), Case(1, 1, 1, 9, 15), Case(2, 2, 0, 0, 9), Case(3, 3, 3, 9, 31))


def stream(action, *args, **settings):
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env.update({f"EPHYRA_{k}": str(v) for k, v in settings.items()})
    out = subprocess.check_output([BIN / "scoped_clients", action, *map(str, args)], text=True,
                                  cwd=ROOT, env=env, timeout=60)
    return [Case(*map(int, line.split())) for line in out.splitlines()]


def check_generator():
    stream("check")
    draws = stream("draw", SEED=SEED, TESTS=512)
    if len(draws) != 512 or len({c[:3] for c in draws}) != 64 or len({c.source() for c in draws}) < 480:
        raise ValueError("insufficient scoped generator diversity")
    for c in (*draws, *EDGES):
        c.prediction()
        if (not explicit_invocation(BODY, "Views.implementation", "body") or
                not explicit_invocation(c.caller(), "Views.caller", "client")):
            raise ValueError("expected the common invocation")
    for i in (0, 1, 2, 3, 511):
        c = draws[i]
        if stream("draw", TESTS=0, REPLAY=f"{SEED}:{i}") != [c]:
            raise ValueError("replay mismatch")
        while smaller := next(c.smaller(), None):
            c = smaller
        if c.style:
            raise ValueError("shrinking did not reach the shortest layout")
    return digest(json.dumps(draws))


def translate(folder, record):
    for path in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (folder / path).symlink_to(ROOT / path)
    sync = [item for symbol in EXTERNALS for item in ("--external", symbol)]
    for src, mod, name, flags in (("adjust.hpp", "Library", "library", ["--library"]),
                                  ("case.cpp", "Program", "program", ["--link", "adjust.hpp", *sync])):
        cmd = [os.environ["THESEUS"], "import", src, mod + ".lean", "--name", "Views." + name, *flags]
        run(folder, record, "write-" + mod, *cmd, "--write")
        run(folder, record, "read-" + mod, *cmd)


def native(folder, record):
    oracle = record["spec"]
    record["native"] = []
    for env in ("CXX", "CLANGXX"):
        for opt in ("-O0", "-O2"):
            tag = env + opt
            run(folder, record, "build-" + tag, os.environ[env], "-std=c++20", "-pedantic-errors",
                opt, "-pthread", "case.cpp", "runtime.cpp", "-o", "case")
            out = run(folder, record, tag, "./case", status=oracle["exit"])
            history = [list(map(int, row.split())) for row in out.splitlines()]
            if history not in oracle["histories"]:
                raise ValueError("native release history differs from specification")
            record["native"].append(history)


def validate(case, expected, text, request):
    """Check full call/reply interval, worker order and commit/response consistency."""
    seen = set()
    for line in text.splitlines():
        answer, *events = line.split()
        if int(answer) != expected["exit"] or len(events) != 12 * expected["scopes"]:
            raise ValueError("worker exit or event count")
        counts = [0, 0]
        pending = [None, None]
        state = case.initial
        trace = []
        for i in range(0, len(events), 4):
            kind = events[i]
            t, seq, value = map(int, events[i + 1:i + 4])
            if t not in (0, 1) or seq != counts[t]:
                raise ValueError("worker identity or sequence number")
            if kind == "c" and pending[t] is None and value == 0:
                pending[t] = "wait"
            elif kind == "m" and pending[t] == "wait":
                trace.append([t, state, value])
                state = pending[t] = value
            elif kind == "r" and pending[t] == value:
                counts[t] += 1
                pending[t] = None
            else:
                raise ValueError("malformed invocation, release or return")
        if tuple(counts) != case.counts() or trace not in expected["histories"]:
            raise ValueError("lost or malformed commit")
        if request != "all" and (events[:8] != "c 0 0 0 c 1 0 0".split()
                                 or trace[0][0] != int(request == "right")):
            raise ValueError("did not exercise requested overlap")
        seen.add(tuple(e[0] for e in trace))
    possible = {tuple(e[0] for e in trace) for trace in expected["histories"]}
    if not seen or (request == "all" and seen != possible):
        raise ValueError("companion release outcomes differ from oracle")
    return sorted(seen)


def execute(folder, record, case):
    env = dict(os.environ, LEAN_PATH=str(folder))
    record["machine"] = {}
    requests = ["left", "right"]
    if record["spec"]["scopes"] == 2:
        requests.append("all")
    for req in requests:
        out = run(folder, record, req, "lake", "env", "lean", "-j1", "--run", "ScopedRun.lean", req, env=env)
        record["machine"][req] = validate(case, record["spec"], out, req)
    record["complete_companion"] = "all" in requests


def evidence(case):
    return f"""import ScopedRun
open Theseus Theseus.Library.Concurrent
namespace Views
set_option maxRecDepth 8192
theorem witness :
    ∃ h es, Path program client.config (.boot (initial program))
      (.finish h es (.final (.normal {case.result()}))) := by
  have seen : (sample true).map (·.exit) = some {case.result()} := rfl
  obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp seen
  rw [client.entry.initial,←eq]
  exact ⟨r.log,r.events,r.path⟩
end Views
"""


def safety(case, commits):
    return f"""import Theseus.Framework.ParallelResult
import Link
open Theseus.Framework.Scoped
namespace Views
theorem safe : client.Guarantees effect {commits} {case.result()} :=
  Checked.guarantees verified rfl rfl
end Views
"""


def audit(case):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    return """import Safety
import Evidence
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + f"""
namespace Views
theorem exactSet (o : Outcome) :
    (∃ h es, Library.Concurrent.Path program client.config (.boot (initial program))
      (.finish h es (.final o))) ↔ o = .normal {case.result()} := by
  constructor
  · rintro ⟨_,_,path⟩
    exact (safe.teardown path).1
  · rintro rfl
    exact witness

theorem rejected : ¬ client.Correct effect (· = {case.result()} + 1) := by
  intro bad
  obtain ⟨_,_,path⟩ := witness
  have wrong : ({case.result()} : Int) = {case.result()} + 1 :=
    Library.Concurrent.Verified.outcome bad path
  exact (by decide : ({case.result()} : Int) ≠ {case.result()} + 1) wrong

#print axioms caller
#print axioms implementation
#print axioms linked
#print axioms verified
#print axioms safe
#print axioms witness
#print axioms exactSet
#print axioms rejected
end Views
""" + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let excluded := [`Theseus.Trial,`Theseus.Applications,`Theseus.Examples,
    `Theseus.Fixture,`Theseus.Library.Concurrent.Cell,`Theseus.Library.Concurrent.FIFO]
  let allowed := [`Theseus.Library.Concurrent.Protocol,`Theseus.Library.Concurrent.Contract,
    `Theseus.Library.Concurrent.Machine,`Theseus.Library.Concurrent.Race,
    `Theseus.Library.Queue.ClientArray,`Theseus.Library.Reverse.ClientArray]
  let denied := h.moduleNames.toList.filter fun m =>
    excluded.any (·.isPrefixOf m) || ((`Theseus.Library).isPrefixOf m && !allowed.contains m)
  let banned := excluded ++ [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.Steps,
    `Theseus.CoreLife.ground,`Theseus.CoreLife.Accepted,`Theseus.Reaches,`Theseus.RollbackTrace.Walk,
    `Theseus.Library.Concurrent.Scheduler,`Views.witness,`Views.rejected,`Views.exactSet]
  importBarrier [`Body] ([`Job,`Caller,`Program,`Link,`Safety,`Evidence,`ScopedRun] ++ denied)
  importBarrier [`Caller] ([`Body,`Library,`Link,`Safety,`Evidence,`ScopedRun] ++ denied)
  importBarrier [`Link] ([`Safety,`Evidence,`ScopedRun] ++ denied)
  importBarrier [`Evidence] [`Contract,`Body,`Library,`Caller,`Link,`Safety]
  importBarrier [`Safety] [`Evidence,`ScopedRun,`Theseus.Library.Concurrent.ScheduleWorkers]
  for mod in h.moduleNames, data in h.moduleData do
    if [`Body,`Job,`Caller,`Contract,`Library,`Program,`Link].contains mod then
      audit s!"all declarations of {mod}" (data.constants.toList.map (·.name)) banned []
  audit "body" [``Views.implementation] ([``Views.program,``Views.caller] ++ banned)
    [``Views.library,``Framework.Definition.operation,``Header.Linked.function,``Source.Body.branch,
      ``Source.Body.invoke,``Step]
  audit "caller" [``Views.caller] ([``Views.implementation,``Views.library,``Views.linked] ++ banned)
    [``Views.program,``Framework.Scoped.Entry,``Framework.Scoped.Checked.prove,``Framework.Operation,
     ``Framework.Scoped.method,``Framework.Scoped.cleanup,``Indexed.retire_array]
  audit "link" [``Views.verified] banned
    [``Views.implementation,``Views.caller,``Views.linked]
  audit "safety" [``Views.safe] [``Views.witness,`Theseus.Library.Concurrent.Scheduler]
    [``Views.verified,``Library.Concurrent.Verified.adequacy,``Library.Concurrent.Verified.recover,
      ``Library.Concurrent.Path.raceFree,``Framework.Scoped.teardown,``Framework.Scoped.progress]
  audit "existence" [``Views.witness] [``Views.caller,``Views.implementation,``Library.Concurrent.Verified]
    [``Views.program,``Library.Concurrent.Scheduler.run]
  audit "exact set" [``Views.exactSet] [] [``Views.safe,``Views.witness]
  audit "false postcondition" [``Views.rejected] [``Views.verified]
    [``Views.witness,``Library.Concurrent.Verified.outcome]
"""


def exercise(folder, case, point):
    start = monotonic()
    folder.mkdir()
    record = dict(case=case, replay=point, stage="eligibility")
    try:
        spec = record["spec"] = case.prediction()
        header, client = case.source()
        for name, content in (("adjust.hpp", header), ("case.cpp", client),
                              ("runtime.cpp", (HERE / "scoped_runtime.cpp").read_text())):
            (folder / name).write_text(content)
        proofs = dict(Job=JOB, Contract=case.contract(), Body=BODY, Caller=case.caller(),
                      Link=case.link(), Safety=safety(case, spec["commits"]), Reject=case.caller(True),
                      ScopedRun=(HERE / "ScopedRun.lean").read_text(), Evidence=evidence(case),
                      Audit=audit(case))
        write(folder / "scripts.json", proofs)
        translate(folder, record)
        # The strict caller runs first, before the library module even exists as an olean.
        for mod in ("Program", "Job", "Contract", "Caller", "Library", "Body", "Link", "Safety"):
            lean(folder, record, mod, proofs.get(mod))
        denied = lean(folder, record, "Reject", proofs["Reject"], status=1)
        row, = [i for i, s in enumerate(client.splitlines(), 1) if "return " in s]
        if (denied.count("error:") != 1 or "unsolved goals" not in denied or
                f"case.cpp:{row}:10" not in denied or denied.count("⊢ ") != 1 or
                "iterate" not in denied):
            raise ValueError("wrong rejection site or obligation")
        for mod in ("ScopedRun", "Evidence"):
            lean(folder, record, mod, proofs[mod])
        report = lean(folder, record, "Audit", proofs["Audit"])
        record["axiom_reports"] = check_axioms(proofs["Audit"], report, "Views")
        execute(folder, record, case)
        native(folder, record)
        record["stage"] = "complete"
    except Exception as error:
        record["error"] = str(error)
        raise
    finally:
        record["wall_s"] = monotonic() - start
        write(folder / "manifest.json", record)
    print(folder.name, point, case, "passed", flush=True)
    return record


def minimize(work, case, point, failed):
    """Shrink a replay of a failure at its stage or the paired rejection."""
    path = [case]
    stage = failed or "complete"
    count = 0
    while True:
        for c in case.smaller():
            folder = work / f"reduction-{count}"
            count += 1
            try:
                exercise(folder, c, point)
                observed = "complete"
            except Exception:
                observed = json.loads((folder / "manifest.json").read_text())["stage"]
            if observed == stage:
                case = c
                path.append(c)
                break
        else:
            break
    write(work / "minimum.json", dict(stage=failed or "paired wrong result", point=point, cases=path))


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--boundaries", action="store_true")
    modes.add_argument("--edge", type=int, choices=range(len(EDGES)))
    parser.add_argument("--shrink", action="store_true")
    opts = parser.parse_args()
    subprocess.run(["cargo", "build", "--locked", "--manifest-path", HERE / "Cargo.toml",
                    "--example", "scoped_clients"], cwd=ROOT, check=True)
    frozen = check_generator()
    if opts.check:
        print("scoped_clients generator, diversity, replay and shrink checks passed", frozen)
        return
    if opts.edge is not None:
        plan = [(f"edge-{opts.edge}", EDGES[opts.edge])]
    else:
        settings = {k: os.environ["EPHYRA_" + k] for k in ("SEED", "TESTS", "REPLAY")
                    if os.environ.get("EPHYRA_" + k)}
        labels = [f'{settings.get("SEED", SEED)}:{i}' for i in range(int(settings.get("TESTS", 4)))]
        if "REPLAY" in settings:
            labels.insert(0, settings["REPLAY"])
        plan = list(zip(labels, stream("draw", **settings), strict=True))
        if opts.boundaries:
            plan.extend((f"edge-{i}", c) for i, c in enumerate(EDGES))
    if not plan or (opts.shrink and (len(plan) != 1 or not os.environ.get("EPHYRA_REPLAY"))):
        parser.error("need cases, --shrink requires a single replay and EPHYRA_TESTS=0")
    work = Path(mkdtemp(prefix="theseus-scoped-clients-"))
    print(work, flush=True)
    setup(work)
    sources = [HERE / f for f in ("scoped_clients.py", "examples/scoped_clients.rs",
                                  "ScopedRun.lean", "scoped_runtime.cpp")]
    sources.append(ROOT / "scripts/framework_measure.py")
    summary = dict(plan=plan, stream=frozen, code={p.name: digest(p.read_text()) for p in sources},
                   flags=["-std=c++20", "-pedantic-errors", "-pthread", "-O0/-O2"],
                   sources=len({c.source() for _, c in plan}), shapes=len({c[:3] for _, c in plan}),
                   passed={}, failed={}, complete_companions=0, native_runs=0)
    write(work / "summary.json", summary)
    for i, (point, case) in enumerate(plan):
        folder = work / f"case-{i}"
        try:
            r = exercise(folder, case, point)
            summary["passed"][folder.name] = {k: r["commands"][k]["wall_s"] for k in
                                              ("Caller", "Body", "Link", "Safety", "Evidence", "Audit")}
        except Exception as error:
            summary["failed"][folder.name] = str(error)
            print(folder.name, point, str(error)[:600], file=sys.stderr)
        finally:
            r = json.loads((folder / "manifest.json").read_text())
            summary["native_runs"] += len(r.get("native", []))
            summary["complete_companions"] += int(r.get("complete_companion", False))
            summary["peak_child_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            write(work / "summary.json", summary)
        if opts.shrink:
            minimize(work, case, point, None if r["stage"] == "complete" else r["stage"])
    print(f'{len(summary["passed"])}/{len(plan)} audited, {summary["shapes"]} shapes, '
          f'{summary["native_runs"]} native runs, {summary["complete_companions"]} complete companions')
    if summary["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
