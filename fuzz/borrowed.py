"""Opt-in Ephyra checks for borrowed cells and linked open assignments."""
from argparse import ArgumentParser
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import mkdtemp
from typing import NamedTuple

from effect_clients import stream
from source_views import ROOT, check_axioms, digest, execute, lean, setup, translate, write


class Case(NamedTuple):
    form: int
    length: int
    order: int
    payload: int
    style: int

    def predict(self):
        if not all(lo <= x <= hi for x, lo, hi in zip(
                self, (0, 1, 0, 0, 0), (3, 4, 3, 4, 31), strict=True)):
            raise ValueError("outside eligible domain")
        start = self.order // 2
        target = start + (self.length - 1 if self.order % 2 else 0)
        if not start <= target < start + self.length <= 5:
            raise ValueError("invalid borrow")
        before = [self.payload] * 5 + [17]
        after = before.copy()
        after[target] = before[target] if self.form == 3 else self.payload + 8
        return dict(allowed=[29 + sum(after)], target=target, before=before, after=after, separate=29)

    def source(self):
        base = self.order // 2
        index = (0, self.length - 1)[self.order % 2]
        j = base + index
        arg, val, idx = [f"{x}{self.style}" for x in ("data", "value", "at")]
        lhs = (f"{arg}[{index}]", f"{arg}[{idx}]", arg, arg)[self.form]
        key = "int*" if self.form < 2 else "int&"
        arg2 = "int&" if self.form == 3 else "int"
        last = f", int {idx}" if self.form == 1 else ""
        gap = "\n" * (self.style // 4 + 1)
        pad = " " * (self.style % 4 + 1)
        header = (f"#pragma once{gap}inline void edit({key} {arg}, {arg2} {val}{last}) {{\n"
                  f"{pad}{lhs} = {val};\n}}\n")
        first = f"&a[{base}]" if self.form < 2 else f"a[{j}]"
        second = first if self.form == 3 else str(self.payload + 8)
        extra = f", {index}" if self.form == 1 else ""
        values = ", ".join([str(self.payload)] * 5 + ["17"])
        init = [f"int a[] = {{{values}}};", "int other = 29;"]
        if self.order % 2:
            init.reverse()
        check = "".join(f"  if (a[{i}] != {self.payload}) return {200+i};\n"
                        for i in range(5) if i != j)
        caller = (f'#include "adjust.hpp"\nint main() {{{gap}  {init[0]}\n  {init[1]}\n'
                  f"  edit({first}, {second}{extra});\n{check}"
                  "  if (other != 29 || a[5] != 17) return 206;\n"
                  "  return other + a[0] + a[1] + a[2] + a[3] + a[4] + a[5];\n}\n")
        return header, caller

    def shape(self):
        return self.form, self.order, (self.length == 1)

    def proof(self, duplicate=False):
        sig = ("int *, int", "int *, int, int", "int &, int", "int &, int &")[self.form]
        if self.form < 2:
            index = str(self.length - 1 if self.order % 2 else 0)
            which = ""
            if self.form == 1:
                which = " (k : Nat)\n    (which : LocalValue m fn.fn.params[2]!.id (.num k))"
                index = "k"
            inputs = f"""(xs : List Int){which}
    (extent : Range m a xs.length) (inside : xs[{index}]? = some x)
    (base : LocalValue m fn.fn.params[0]!.id (.ptr a))"""
            pre = "slice γ a g xs"
            post = f"slice γ a g (xs.set {index} y)"
            target = f"(advance a {index})"
        else:
            inputs = "(base : m.lookup fn.fn.params[0]!.id = .ok (.loc a))"
            if self.form == 3:
                inputs += "\n    (_same : m.lookup fn.fn.params[1]!.id = .ok (.loc a))"
            pre, post, target = "integer γ a g x", "integer γ a g y", "a"
        if duplicate:
            post += " ∗ F"
        return f"""import Library
import Theseus.Framework.Store
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
namespace Views
def fn := cpp_select% (select library_declarations (.free "edit") "void ({sig})")
def pos := cpp_select% (fn.position 0)
attribute [local cpp_resource] slice.focus

theorem operation {{p : Program}} (link : Header.Linked library p)
    (γ : GName) (m : Memory) (a : Addr) (g : Nat) (x y : Int) (F : Assertion)
    {inputs}
    (value : LocalValue m fn.fn.params[1]!.id (.num y)) :
    At p fn.key pos.index pos.statement ∧
    Statement γ p pos.statement m iprop(F ∗ {pre})
      (fun e out ev => iprop(⌜e = .fall ∧ m.write (.loc {target}) (.num y) = .ok out ∧ ev = []⌝ ∗
        {post} ∗ F)) := by
  refine ⟨pos.atLink link, ?_⟩
  cpp_step
end Views
"""

    def smaller(self):
        for basic in stream("shrink", *self):
            candidate = Case(*basic)
            if candidate.shape() == self.shape() and sum(candidate) < sum(self):
                yield candidate


EDGES = (Case(0, 4, 3, 4, 5), Case(1, 1, 2, 0, 31),
         Case(2, 1, 0, 0, 0), Case(3, 4, 1, 3, 17))
SEED = 489101


def evidence(n):
    return f"""import Program
import Theseus.Library.Execution
namespace Views
open Theseus
set_option maxRecDepth 16384
theorem witness : OutcomeOf program (.normal {n}) :=
  Library.Execution.witness 2000 (by decide +kernel)
end Views
"""


LINK = """import Body
import Program
open Theseus
namespace Views
theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide
theorem site : Framework.At program fn.key pos.index pos.statement := pos.atLink linked
end Views
"""


def audit(case):
    text = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = text[text.index("private def dependencies"):text.index("/-- A public tactic")]
    rule = ("``Framework.Designates.subscript, ``Indexed.slice.focus, ``Framework.Take.restore"
            if case.form < 2 else "``Framework.Designates.localVar")
    return """import Evidence
import Link
import Lean
open Lean Theseus Theseus.Logic
""" + traversal + """
namespace Views
#print axioms operation
#print axioms linked
#print axioms site
#print axioms witness
end Views
run_cmd Lean.Elab.Command.liftCoreM do
  let h := (← getEnv).header
  let isolated := [`Theseus.Applications,`Theseus.Examples,`Theseus.Trial,`Theseus.Library,
                   `Theseus.Fixture,`Theseus.Logic.Witnesses,`Theseus.Logic.Programs]
  let forbidden := isolated ++ [`Theseus.run,`Theseus.traverse,`Theseus.explore,`Theseus.Steps,
    `Theseus.OutcomeOf,`Theseus.Reaches,`Theseus.Logic.adequacy,`Theseus.CoreLife.Accepted,
    `Theseus.AllocationTrace.record,`Theseus.RollbackTrace.record,`Theseus.CoreLife.ground]
  importBarrier [`Body] ([`Evidence,`Program,`Link] ++
    h.moduleNames.toList.filter fun m => isolated.any (·.isPrefixOf m))
  importBarrier [`Evidence] [`Body,`Library,`Link,`Theseus.Framework.Store]
  for mod in h.moduleNames, data in h.moduleData do
    if [`Library,`Program,`Body,`Link].contains mod then
      audit s!"all declarations in {mod}" (data.constants.toList.map (·.name)) forbidden []
  audit "open write" [``Views.operation] forbidden
    [``Views.library,``Views.pos,``Framework.Position.atLink,``Header.Linked.function,
     ``Framework.Statement.assign,``Framework.Take.rule,``Indexed.write,``Indexed.agreement,
     ``Indexed.eval_assign,``Indexed.Rule.frame,``wp,""" + rule + """]
  audit "site" [``Views.site] forbidden [``Views.program,``Views.linked,``Framework.Position.atLink]
  audit "witness" [``Views.witness] [``wp,``Segment,``Views.operation] [``Views.program,``OutcomeOf]
"""


def exercise(folder, case, point):
    folder.mkdir()
    record = dict(point=point, input=case, shape=case.shape(), stage="eligibility")
    try:
        header, main = case.source()
        record.update(spec=case.predict(), header_sha256=digest(header), caller_sha256=digest(main),
                      proof_digest=digest(case.proof()))
        (folder / "adjust.hpp").write_text(header)
        (folder / "case.cpp").write_text(main)
        write(folder / "input.json", record)
        translate(folder, record, None, declarations=True)
        execute(folder, record, retry_nodes=5000000)
        lean(folder, record, "Library")
        lean(folder, record, "Body", case.proof())
        error = lean(folder, record, "Duplicate", case.proof(True), status=1)
        line, text = next((i, s) for i, s in enumerate(header.splitlines(), 1) if " = " in s)
        site = f"adjust.hpp:{line}:{len(text) - len(text.lstrip()) + 1}"
        if error.count("error:") != 1 or not all(
                s in error for s in ("unsolved goals", "post.", site, "F ∗ F")):
            raise ValueError("duplicate-frame control missed its postcondition")
        record["duplicate_frame"] = site
        lean(folder, record, "Program")
        lean(folder, record, "Link", LINK)
        lean(folder, record, "Evidence", evidence(record["spec"]["allowed"][0]))
        script = audit(case)
        record["axioms"] = check_axioms(script, lean(folder, record, "Audit", script), "Views")
        record["stage"] = "complete"
    except Exception as exc:
        record["error"] = str(exc)
        raise
    finally:
        write(folder / "manifest.json", record)
    print(point, case, "passed", flush=True)
    return record


def draw(**settings):
    return [Case(*c) for c in stream("draw", **settings)]


def check_generator():
    stream("check")
    draws = draw(SEED=SEED, TESTS=512)
    shapes = {case.shape() for case in draws}
    if len(draws) != 512 or len(shapes) != 32 or len({c.source() for c in draws}) < 450:
        raise ValueError("insufficient diversity")
    for case in (*draws, *EDGES):
        case.predict()
    for i in (0, 1, 2, 3, 511):
        case = draws[i]
        if draw(TESTS=0, REPLAY=f"{SEED}:{i}") != [case]:
            raise ValueError("bad replay")
        while child := next(case.smaller(), None):
            child.predict()
            case = child
        if case.style or case.length > 2:
            raise ValueError("incomplete reduction")
    frozen = digest(json.dumps([(c, c.source(), c.predict(), c.proof(), c.proof(True))
                               for c in (*draws[:4], *EDGES)], sort_keys=True))
    if frozen != "d82af37eb76064db6977b9ead6aacef1cb3ef6df613670ea8b0e81b2298578c8":
        raise ValueError(f"changed development inputs {frozen}")
    return frozen


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--edge", type=int, choices=range(len(EDGES)))
    mode.add_argument("--boundaries", action="store_true")
    parser.add_argument("--shrink", action="store_true")
    args = parser.parse_args()
    script = Path(__file__).resolve()
    subprocess.run(["cargo", "build", "--manifest-path", script.with_name("Cargo.toml"),
                    "--locked", "--example", "effect_clients", "--example", "proofs"],
                   cwd=ROOT, check=True)
    frozen = check_generator()
    if args.check:
        print("borrowed generator, replay and shrinker passed", frozen)
        return
    if args.edge is not None:
        cases = [(f"edge-{args.edge}", EDGES[args.edge])]
    else:
        settings = dict(SEED=os.environ.get("EPHYRA_SEED", SEED),
                        TESTS=os.environ.get("EPHYRA_TESTS", 4))
        labels = [f'{settings["SEED"]}:{i}' for i in range(int(settings["TESTS"]))]
        if replay := os.environ.get("EPHYRA_REPLAY"):
            settings["REPLAY"] = replay
            labels.insert(0, replay)
        cases = list(zip(labels, draw(**settings), strict=True))
        if args.boundaries:
            cases.extend((f"edge-{i}", c) for i, c in enumerate(EDGES))
    if not cases or (args.shrink and len(cases) != 1):
        parser.error("need cases, --shrink requires exactly one input")
    if args.shrink:
        while child := next(cases[-1][1].smaller(), None):
            cases.append((f"reduction-{len(cases)}", child))
    work = Path(mkdtemp(prefix="theseus-borrowed-"))
    print(work, flush=True)
    setup(work)
    summary = dict(planned=cases, input_freeze=frozen, passed={}, failures={}, incomplete=[],
                   code={str(path.relative_to(ROOT)): digest(path.read_text()) for path in
                         (script, script.with_name("effect_clients.py"),
                          script.parent / "examples/effect_clients.rs")},
                   sources=len({c.source() for _, c in cases}),
                   shapes=len({c.shape() for _, c in cases}),
                   header_forms=len({c.form for _, c in cases}))
    write(work / "summary.json", summary)
    for i, (point, case) in enumerate(cases):
        key = f"case-{i}"
        try:
            record = exercise(work / key, case, point)
            summary["passed"][key] = {k: record["commands"][k]["wall_s"] for k in
                                      ("Body", "Duplicate", "Link", "Evidence", "Audit")}
        except Exception as error:
            summary["failures"][key] = str(error)
            print(point, case, "failed", str(error)[:500], flush=True)
        finally:
            if "incomplete_nodes" in json.loads((work / key / "manifest.json").read_text()):
                summary["incomplete"].append(key)
            write(work / "summary.json", summary)
    print(len(summary["passed"]), "passed of", len(cases),
          "initial node cutoffs", summary["incomplete"])
    if summary["failures"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
