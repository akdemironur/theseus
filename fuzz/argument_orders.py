"""Opt-in Ephyra argument proofs. Build Theseus.Framework.Order first.

Run with --check or EPHYRA_SEED=427007 EPHYRA_TESTS=4 and --boundaries.
Use EPHYRA_REPLAY=427007:1 EPHYRA_TESTS=0 with --shrink to reduce one replay.
Native differences fail by default after all proof obligations are checked.
--report-d1 accepts only exact recurrences documented in DISAGREEMENTS.md.
These are still counted as failed native comparisons.
The two calls use distinct int parameters. For a single live, initialized,
mutable int, parameter initialization in either order includes all of each
argument's effects. The assignment converts its new value to int and postfix
increment supplies the old one. The final read happens in a later statement.
C++20 N4861 https://timsong-cpp.github.io/cppwp/n4861/expr.call#8
https://timsong-cpp.github.io/cppwp/n4861/intro.execution#8
https://timsong-cpp.github.io/cppwp/n4861/intro.execution#9
https://timsong-cpp.github.io/cppwp/n4861/expr.ass#1
https://timsong-cpp.github.io/cppwp/n4861/conv.lval#3.4
https://timsong-cpp.github.io/cppwp/n4861/expr.post.incr#1
https://cplusplus.github.io/CWG/issues/2599.html
"""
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

from source_views import BIN, ROOT, check_axioms, digest, lean, run, setup, write


class Case(NamedTuple):
    operands: int
    expression: int
    observation: int
    style: int
    n: int

    def prediction(self):
        if not all(0 <= i < limit for i, limit in zip(self, (3, 2, 2, 32, 8), strict=True)):
            raise ValueError("outside the eligible input domain")
        n = self.n
        # Values in parameter order and final local. LR then RL.
        paths = (((n, n + 1, n + 2), (n + 1, n, n + 2)),
                 ((9, 9, 10), (9, n, 9)),
                 ((n, 9, 9), (9, 9, 10)))[self.operands]
        allowed = []
        for x, y, z in paths:
            r = (10*x + y, x + 8*y)[self.expression]
            answer = (r + z, z + 2*r)[self.observation]
            if not (0 <= max(x, y) <= 9 and 0 <= z <= 10 and 0 <= r <= 99 and 0 <= answer <= 208):
                raise ValueError("native observation outside bounds")
            allowed.append(answer)
        if len(set(allowed)) != 2:
            raise ValueError("control requires a distinguishing observation")
        return dict(paths=paths, allowed=allowed)

    def source(self):
        fn, x, y, i, r = [f"{s}{self.style}" for s in ("combine", "lhs", "rhs", "cell", "out")]
        args = ((f"{i}++", f"{i}++"), (f"{i} = 9", f"{i}++"),
                (f"{i}++", f"{i} = 9"))[self.operands]
        body = (f"{x} * 10 + {y}", f"{x} + {y} * 8")[self.expression]
        observe = (f"{r} + {i}", f"{i} + {r} * 2")[self.observation]
        prefix = "int extra(int n) { return n; }\n" if self.style % 2 else ""
        return (prefix + "\n" * (self.style // 2)
                + f"int {fn}(int {x}, int {y}) {{ return {body}; }}\n"
                f"int main() {{\n  int {i} = {self.n};\n"
                f"  int {r} = {fn}({', '.join(args)});\n  return {observe};\n}}\n")

    def smaller(self):
        for c in stream("shrink", *self):
            if c[:3] != self[:3] or sum(c) >= sum(self):
                raise ValueError("invalid reduction")
            yield c


EDGES = (Case(0, 0, 0, 0, 0), Case(1, 1, 1, 31, 7), Case(2, 0, 1, 1, 7))
SEED = 427007

# Exact native reports only. Never consulted by the generator, model,
# proof scripts or reduction policy. See D1 for sources and derivations.
D1_COMPILERS = ("g++ (Ubuntu 15.2.0-16ubuntu1) 15.2.0", "Ubuntu clang version 22.1.2 (1ubuntu1)")
D1 = (
    ("83da0dc8f15733890f48135f6b8ac1a410e5871a2658f6198339860f47cd7e3a", 153, 172, 188),
    ("d179f553e0eac43fedefcc3b8cdde62d801c922a066f1e43200fb64a60800a2b", 153, 172, 188),
    ("bc863d4402416a4be089588158cbdbaa7c57cd8219f76023b626d51893a14eef", 167, 208, 210),
    ("3810bcd998271e044fb9f6a64234ab20664025a5b6e26547e586dc6bf08e51b4", 167, 208, 210),
    ("7e6695a12a7f0f1f4de7c9f1e01d126ba434a2119ddb2ead04debc7de2e6ffd6", 27, 208, 210),
    ("fdc50f30fc9dbd41823e47e8aac88260eb1b5ff3c0dcbcbf7c2cfa060f7e7645", 88, 91, 99),
    ("2ec6f0aa9ff4c012de851b45a38ef608bd4b4d575235f66d9e157517ca2461a6", 88, 91, 99),
    ("81ef76aada398f81208a101b50336af6f1321ea6b812ee5aa9ecb37ce0d441d8", 81, 91, 99),
)


def recorded(compilers, sha, allowed, observed):
    return compilers == D1_COMPILERS and any(
        sha == source and allowed == [x, y] and observed == [z, z, x, x]
        for source, x, y, z in D1)


def stream(action, *args, **settings):
    env = {k: v for k, v in os.environ.items() if not k.startswith("EPHYRA_")}
    env.update({f"EPHYRA_{k}": str(v) for k, v in settings.items()})
    output = subprocess.check_output([BIN / "argument_orders", action, *map(str, args)],
                                     cwd=ROOT, env=env, text=True, timeout=60)
    return [Case(*map(int, row.split())) for row in output.splitlines()]


def check_generator():
    sha, x, y, z = D1[0]
    actual = [z, z, x, x]
    if (not recorded(D1_COMPILERS, sha, [x, y], actual)
            or recorded(("other", D1_COMPILERS[1]), sha, [x, y], actual)
            or recorded(D1_COMPILERS, "other", [x, y], actual)
            or recorded(D1_COMPILERS, sha, [x, y], [z + 1, z, x, x])
            or recorded(D1_COMPILERS, sha, [x, y], [z, z, x, z])):
        raise ValueError("D1 classification control failed")
    stream("check")
    cases = stream("draw", SEED=SEED, TESTS=256)
    if len(cases) != 256 or len({c[:3] for c in cases}) != 12 or len(set(cases)) < 220:
        raise ValueError("missing draws or insufficient diversity")
    for i in (0, 1, 2, 3, 255):
        c = cases[i]
        if stream("draw", TESTS=0, REPLAY=f"{SEED}:{i}") != [c]:
            raise ValueError("unstable replay")
        while smaller := next(c.smaller(), None):
            c = smaller
        if c[3:] != (0, 0):
            raise ValueError("reduction failed")
    rows = [(c, c.prediction(), c.source()) for c in (*cases[:4], *EDGES)]
    frozen = digest(json.dumps(rows, sort_keys=True))
    if frozen != "822ae21f78e072b5f8332d67da7207392e93f28608cbd4999ca7cab1037e4461":
        raise ValueError("changed development inputs")
    return frozen


def declared(case, unique=False):
    # A mathematical contract rendered from the input. No computed outcome or
    # execution witness is available in the body prover's module.
    n = str(case.n)
    arguments = (((n, f"({n}+1)", f"({n}+2)"), (f"({n}+1)", n, f"({n}+2)")),
                 (("9", "9", "10"), ("9", n, "9")),
                 ((n, "9", "9"), ("9", "9", "10")))[case.operands]

    def expression(x, y):
        return (f"{x}*10+{y}", f"{x}+{y}*8")[case.expression]

    def result(x, y, z):
        r = expression(x, y)
        return (f"({r})+{z}", f"{z}+({r})*2")[case.observation]

    left, right = [result(*path) for path in arguments]
    goal = f"t = {left}" if unique else f"t = {left} ∨ t = {right}"
    scale = ("x*10", "y*8")[case.expression]
    total = expression("x", "y")
    return f"""import Theseus.Framework.Order
import Program
open Theseus Theseus.Logic Theseus.Framework.Order
namespace Orders
theorem calculate (x y : Int) (scale : Fits ({scale})) (result : Fits ({total})) :
    Calculate program (byValue "combine{case.style}") x y ({total}) := by
  cpp_order

theorem caller : VerifiedMain program (fun t => {goal}) (fun _ => False) := by
  cpp_order
end Orders
"""


def evidence(left, right):
    return f"""import Theseus.Explore
import Theseus.Logic.WP
import Program
namespace Orders
open Theseus Theseus.Logic
deriving instance DecidableEq for Outcome
set_option maxRecDepth 8192
theorem left : OutcomeOf program (.normal {left}) :=
  explore_sound (nodes := 500) (fuel := 100) (arity := 2) (by decide +kernel)
theorem right : OutcomeOf program (.normal {right}) :=
  explore_sound (nodes := 500) (fuel := 100) (arity := 2) (by decide +kernel)
theorem reject : ¬ VerifiedMain program (· = {left}) (fun _ => False) := by
  intro wrong
  cases wrong.only right
end Orders
"""


def audit(left, right):
    checks = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = checks[checks.index("private def dependencies"):checks.index("/-- A public tactic")]
    return """import Body
import Evidence
import Lean
open Lean Theseus Theseus.Logic Theseus.Framework.Order
""" + traversal + f"""
namespace Orders
theorem exactSet (o : Outcome) :
    OutcomeOf program o ↔ o = .normal {left} ∨ o = .normal {right} := by
  constructor
  · intro reachable
    have h := caller.outcome reachable
    cases o with
    | normal z => exact Or.imp (congrArg Outcome.normal) (congrArg Outcome.normal) h
    | _ => contradiction
  · rintro (rfl|rfl)
    · exact left
    · exact right

#print axioms calculate
#print axioms caller
#print axioms left
#print axioms right
#print axioms reject
#print axioms exactSet
end Orders
""" + """
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let excluded := [`Theseus.Library,`Theseus.Trial,`Theseus.Applications,`Theseus.Fixture,
    `Theseus.Examples,`Theseus.Logic.Programs,`Theseus.Logic.Witnesses]
  let banned := excluded ++ [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.Steps,
    `Theseus.RollbackTrace.record,`Theseus.AllocationTrace.record,`Theseus.CoreLife.ground,
    `Theseus.CoreLife.Accepted,`Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.RollbackTrace.Walk,
    `Theseus.Logic.adequacy,`Orders.left,`Orders.right,`Orders.reject,`Orders.exactSet]
  for mod in h.moduleNames, data in h.moduleData do
    if [`Body,`Program,`Evidence].contains mod then
      audit s!"all declarations of {mod}" (data.constants.toList.map (·.name))
        (if mod == `Evidence then excluded else banned) []
  importBarrier [`Body] (`Evidence :: h.moduleNames.toList.filter fun m =>
    excluded.any (·.isPrefixOf m))
  importBarrier [`Evidence] [`Body,`Theseus.Framework.Order]
  audit "open callee" [``Orders.calculate] (``VerifiedMain :: banned)
    [``Orders.program,``Calculate.prove,``Theseus.Framework.Order.invoke,``endCall]
  audit "all choices" [``Orders.caller] (``Orders.calculate :: banned)
    [``Orders.program,``Theseus.Framework.Order.main,``wp_owned,``wp_args,``wp_call,
      ``Calculate.prove,``Arg.postInc,``write_point,``agreement,``wp,``wp_call_orders]
  audit "reachable orders" [``Orders.left,``Orders.right] [``VerifiedMain,``Segment,``wp]
    [``Orders.program,``explore_sound,``OutcomeOf]
  audit "refutation" [``Orders.reject] [``Orders.caller] [``Orders.right,``VerifiedMain.only]
  audit "exact" [``Orders.exactSet] [] [``Orders.caller,``Orders.left,``Orders.right,``VerifiedMain.outcome]
"""


def exercise(folder, case, point):
    start = monotonic()
    folder.mkdir()
    replay = (f"python3 fuzz/argument_orders.py --edge {point[5:]}" if point.startswith("edge-")
              else f"EPHYRA_REPLAY={point} EPHYRA_TESTS=0 python3 fuzz/argument_orders.py")
    if folder.name.startswith("reduction-"):
        replay += " --shrink"
    record = dict(point=point, replay=replay, case=case._asdict(), stage="prediction")
    try:
        spec = case.prediction()
        source = case.source()
        proof = declared(case)
        record.update(spec=spec, digest=digest(source), proof_digest=digest(proof))
        (folder / "case.cpp").write_text(source)
        (folder / "Body.lean").write_text(proof)
        write(folder / "input.json", record)
        for path in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            (folder / path).symlink_to(ROOT / path)
        cli = os.environ["THESEUS"]
        cmd = [cli, "import", "case.cpp", "Program.lean", "--name", "Orders.program"]
        run(folder, record, "write", *cmd, "--write")
        run(folder, record, "read", *cmd)
        generated = (folder / "Program.lean").read_text()
        record["translation"] = digest(generated)
        if record["digest"] not in generated:
            raise ValueError("missing source digest")
        fixed = run(folder, record, "fixed", cli, "case.cpp")
        complete = run(folder, record, "all", cli, "--all", "--fuel", "2000",
                       "--nodes", "500000", "case.cpp")
        left, right = spec["allowed"]
        if fixed != f"ok {left}\n" or sorted(complete.splitlines()) != sorted(
                ["complete", f"ok {left}", f"ok {right}"]):
            raise ValueError("incomplete or unexpected model result")
        record["complete"] = True
        native = run(folder, record, "native", BIN / "proofs", "native", "case.cpp")
        observations = list(map(int, native.splitlines()))
        record["native"] = observations
        if len(observations) != 4:
            raise ValueError("incomplete native observations")
        record["outside"] = [(i, z) for i, z in enumerate(observations) if z not in (left, right)]
        lean(folder, record, "Program")
        lean(folder, record, "Body")
        log = lean(folder, record, "Wrong", declared(case, unique=True), status=1)
        site = f"case.cpp:{len(source.splitlines()) - 1}:10"
        if (log.count("error:") != 1 or "unsolved goals" not in log
                or "case checkRight" not in log or site not in log or "⊢ " not in log):
            raise ValueError(f"unexpected control diagnostic: {log[:600]}")
        record["omitted_order"] = site
        lean(folder, record, "Evidence", evidence(left, right))
        report = audit(left, right)
        output = lean(folder, record, "Audit", report)
        record["axiom_reports"] = check_axioms(report, output, "Orders")
        record["stage"] = "complete"
    except Exception as error:
        record["error"] = str(error)
        raise
    finally:
        record["wall_s"] = monotonic() - start
        write(folder / "manifest.json", record)
    print(folder.name, point, case, "proof passed",
          f"native mismatch {record['outside']}" if record["outside"] else "native matched",
          flush=True)
    return record


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--boundaries", action="store_true")
    mode.add_argument("--edge", type=int, choices=range(len(EDGES)))
    parser.add_argument("--shrink", action="store_true", help="reduce one mismatch or omitted order")
    parser.add_argument("--report-d1", action="store_true",
                        help="allow exact D1 recurrences to exit 0 while recording failed comparisons")
    args = parser.parse_args()
    subprocess.run(["cargo", "build", "--manifest-path", "fuzz/Cargo.toml", "--locked",
                    "--example", "argument_orders", "--example", "proofs"], cwd=ROOT, check=True)
    frozen = check_generator()
    if args.check:
        print("argument_orders generator, diversity, replay and shrinker passed", frozen)
        return
    settings = {k: os.environ["EPHYRA_" + k] for k in ("SEED", "TESTS", "REPLAY")
                if os.environ.get("EPHYRA_" + k)}
    labels = [f'{settings.get("SEED", SEED)}:{n}' for n in range(int(settings.get("TESTS", 4)))]
    if "REPLAY" in settings:
        labels.insert(0, settings["REPLAY"])
    cases = [(f"edge-{args.edge}", EDGES[args.edge])] if args.edge is not None else list(
        zip(labels, stream("draw", **settings), strict=True))
    if args.boundaries:
        cases.extend((f"edge-{i}", c) for i, c in enumerate(EDGES))
    if not cases or (args.shrink and (len(cases) != 1 or (
            args.edge is None and "REPLAY" not in settings))):
        parser.error("need cases, --shrink requires an edge or single replay with EPHYRA_TESTS=0")
    work = Path(mkdtemp(prefix="theseus-argument-orders-")).resolve()
    print(work, flush=True)
    setup(work)
    versions = json.loads((work / "versions.json").read_text())
    compilers = tuple(versions[os.environ[name]] for name in ("CXX", "CLANGXX"))
    summary = dict(planned=cases, input_freeze=frozen, passed=[], proof_passed=[], failures={},
                   report_d1=args.report_d1, native_mismatches={}, recorded_d1=[],
                   generator=digest((ROOT / "fuzz/examples/argument_orders.rs").read_text()),
                   harness=digest(Path(__file__).read_text()),
                   sources=len({c.source() for _, c in cases}), shapes=len({c[:3] for _, c in cases}))
    write(work / "summary.json", summary)

    def report(key, row):
        if row["outside"]:
            summary["native_mismatches"][key] = row["outside"]
            if recorded(compilers, row["digest"], row["spec"]["allowed"], row["native"]):
                summary["recorded_d1"].append(key)
                print(key, "D1 recurrence, outside allowed set", flush=True)

    for i, (point, case) in enumerate(cases):
        key = f"case-{i}"
        try:
            row = exercise(work / key, case, point)
            summary["proof_passed"].append(key)
            report(key, row)
            if not row["outside"]:
                summary["passed"].append(key)
        except Exception as error:
            summary["failures"][key] = str(error)
            print(key, point, error, file=sys.stderr)
        finally:
            summary["peak_child_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            write(work / "summary.json", summary)
    rows = [json.loads(p.read_text()) for p in work.glob("case-*/manifest.json")]
    summary.update(complete_sets=sum(r.get("complete", False) for r in rows),
                   native_runs=sum(len(r.get("native", [])) for r in rows),
                   audits=sum(r.get("axiom_reports", 0) for r in rows))
    write(work / "summary.json", summary)
    print(f'{len(summary["passed"])}/{len(cases)} fully matched, '
          f'{len(summary["proof_passed"])}/{len(cases)} proofs passed, '
          f'{len(summary["native_mismatches"])} native mismatches, '
          f'{summary["sources"]} sources, {summary["shapes"]} shapes')
    if summary["failures"]:
        raise SystemExit(1)
    if args.shrink:
        point, c = cases[0]
        steps = [c]
        original = row["outside"]
        attempts = 0
        while True:
            for smaller in c.smaller():
                attempts += 1
                key = f"reduction-{attempts}"
                candidate = exercise(work / key, smaller, point)
                report(key, candidate)
                if candidate["outside"] == original:
                    steps.append(smaller)
                    c = smaller
                    break
            else:
                break
        write(work / "minimum.json", dict(point=point, kind="native" if original else "synthetic",
                                          stage="native" if original else "Wrong", cases=steps))
        write(work / "summary.json", summary)
    if summary["native_mismatches"] and (not args.report_d1 or
            set(summary["native_mismatches"]) != set(summary["recorded_d1"])):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
