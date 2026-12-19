"""Replay the reference array observers on a moved template. Optional Ephyra inputs."""
from argparse import ArgumentParser
import os
from pathlib import Path
import re
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fuzz"))
from source_views import Case, check_axioms, digest, run, stream

LIB = Path("Theseus/Library/RefArray/Library")
SELECT = Path("Theseus/Applications/Slots/Selected")
INC = Path("examples/library")
HEADER, DEFS, MINI, CLIENT = [INC / f for f in ("ref_array_instances.hpp", "ref_array.hpp",
                                               "mini_vector.hpp", "ref_a.cpp")]


def render(case):
    gap = "\n" * (2 + case.style // 8)
    spaces = " " * (2 + case.style % 8)
    names = {"data": f"entries_{case.n}", "i": f"which_{case.style}"}
    functions = [f"inline int extra_{i}(int arg) {{ return arg; }}" for i in range(1 + case.scopes)]
    functions.insert(case.order, "inline int unrelated(int x) { int y = x; return y; }")
    source = (ROOT / DEFS).read_text()
    source = re.sub(r"\b(data|i)\b", lambda m: names[m[0]], source)
    source = source.replace("namespace borrowed {", gap.join([*functions, "namespace borrowed {"]))
    source = source.replace("    ", spaces).replace("return ", "/* observer */" + gap + spaces + "return ")
    return source.replace("[which_", (" " * case.call) + "[which_")


def mount(folder, project, docs):
    """Install only the implementation dependencies and the original proof file."""
    def visit(path):
        (folder / path).mkdir()
        for item in (project / path).iterdir():
            child = path / item.name
            if child in LIB.parents or child in SELECT.parents:
                visit(child)
            elif path == LIB.parent and item.stem not in {"Public", "Model", "Syntax", "Layout"}:
                continue
            elif path == SELECT.parent and item.stem != "Body":
                continue
            else:
                (folder / child).symlink_to(item)

    visit(Path("Theseus"))
    src = SELECT.with_suffix(".lean")
    (folder / src).write_bytes((docs / src).read_bytes())
    (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")


def generated():
    audit = (ROOT / "tests/LogicDependencies.lean").read_text()
    decls = audit[audit.index("private def dependencies"):audit.index("/-- A public tactic")]
    return """import Program
import Theseus.Applications.Slots.Selected
import Lean
open Lean Theseus Theseus.Logic
""" + decls + """
namespace Probe
open Library.RefArray Applications.Slots
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem linked : Header.Linked library numbers := by
  constructor <;> first | rfl | decide

theorem allMethods (c : Selection) : Methods numbers (bindingFor c).template :=
  implementation linked c

#print axioms linked
#print axioms allMethods
end Probe

set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let mods := [`Theseus.Applications.Slots.Body,`Theseus.Applications.Slots.Selected]
  importBarrier mods [`Program,`Theseus.Library.RefArray.Methods,`Theseus.Library.RefArray.Translation,
    `Theseus.Library.RefArray.Implementation,`Theseus.Library.RefArray.Client]
  importBarrier [`Theseus.Applications.Slots.Body] [`Theseus.Library.RefArray.Library]
  let ban := [`Theseus.run,`Theseus.Steps,`Theseus.explore,`Theseus.Reaches,`Theseus.OutcomeOf,
    `Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,`Theseus.Library.RefArray.operations]
  for mod in header.moduleNames, data in header.moduleData do
    if (mods ++ [`Program,`Theseus.Library.RefArray.Library]).contains mod then
      audit s!"all {mod}" (data.constants.toList.map (·.name)) ban []
  audit "linked observer methods" [``Probe.allMethods] ban
    [``Header.Linked,``Probe.linked,``Library.RefArray.library,``Library.RefArray.numbers,
     ``Applications.Slots.selected,``Applications.Slots.args,``Framework.layout,``Framework.Layout.member,
     ``Framework.definition,``Framework.Part.formal,``Framework.Sites.function,``Applications.Slots.size,
     ``Applications.Slots.slot,``Applications.Slots.access,``Iter.Live.index,``Step]
"""


def verify(folder, case, project, docs):
    mount(folder, project, docs)
    base = check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), base)), LEAN_NUM_THREADS="1")
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve()
    record = {}

    def check(stage, *cmd, error=False):
        return run(folder, record, stage, *cmd, env=env, status=int(error))

    def build(module, error=False):
        return check(str(module), "lean", "-j1", "-R", ".", "-o", f"{module}.olean",
                     f"{module}.lean", error=error)

    def refresh(src, target, name, *flags):
        cmd = (cli, "import", src, target, "--name", f"Theseus.Library.RefArray.{name}",
               *flags, "--include", INC)
        path = folder / target
        earlier = path.read_bytes()
        stale = check(f"stale-{name}", *cmd, error=True)
        if not stale.startswith("Missing or stale translation ") or path.read_bytes() != earlier:
            raise ValueError(f"missing stale control for {target}")
        check(f"write-{name}", *cmd, "--write")
        text = path.read_text()
        check(f"fresh-{name}", *cmd)
        if text != path.read_text() or not all(digest((folder / p).read_text()) in text
                                                for p in (HEADER, DEFS, MINI, src)):
            raise ValueError(f"missing source identity for {target}")
        return text

    (folder / INC).mkdir(parents=True)
    for p in (HEADER, MINI, CLIENT):
        (folder / p).write_bytes((ROOT / p).read_bytes())
    moved = render(case)
    (folder / DEFS).write_text(moved)
    lib = LIB.with_suffix(".lean")
    old = (ROOT / lib).read_text()
    (folder / lib).write_text(old)
    (folder / "Program.lean").write_bytes((ROOT / LIB.with_name("Numbers.lean")).read_bytes())
    new = refresh(HEADER, lib, "library", "--library")
    refresh(CLIENT, "Program.lean", "numbers", "--link", HEADER)
    for pattern in [r'name := "borrowed::RefArray<int, 2>",\s+fields := \[\{ id := "(d\d+)"',
                    r'atLoc := "examples/library/ref_array.hpp:(\d+:\d+)"']:
        before, after = [re.findall(pattern, text) for text in (old, new)]
        if not before or len(before) > len(after) or before == after[-len(before):]:
            raise ValueError(f"ineffective edit for {pattern}")

    for mod in (LIB, SELECT, "Program"):
        build(mod)
    proof = generated()
    (folder / "Inspect.lean").write_text(proof)
    check_axioms(proof, build("Inspect"), "Probe")
    mods = ["Theseus.Library.RefArray.Library", "Theseus.Applications.Slots.Selected", "Program", "Inspect"]
    output = check("kernel", "leanchecker", "-v", *mods)
    if sorted(output.splitlines()) != sorted("replaying " + name for name in mods):
        raise ValueError(f"incomplete replay {output[:400]}")

    # Equal site count, same signature, different constant.
    (folder / DEFS).write_text(moved.replace("return N;", "return 0;"))
    refresh(HEADER, lib, "library", "--library")
    build(LIB)
    error = build(SELECT, error=True)
    line = moved[:moved.index("return N;")].count("\n") + 1
    if f"starting at {DEFS}:{line}:" not in error or "Source.size" not in error or "timeout" in error:
        raise ValueError(f"missing size equality\n{error[:900]}")

    # The replacement eliminates an index load, so matching sites must fail.
    replaced = re.sub(r"(return entries_\d+\s*\[)which_\d+\];", r"\g<1>0];", moved)
    if replaced == moved:
        raise ValueError("ineffective slot change")
    (folder / DEFS).write_text(replaced)
    refresh(HEADER, lib, "library", "--library")
    build(LIB)
    error = build(SELECT, error=True)
    if "C++ site mismatch" not in error or "missing expression" not in error or "timeout" in error:
        raise ValueError(f"missing slot shape rejection\n{error[:900]}")
    print(f"Checked {case}, moved RefArray {digest(moved)}, 3 methods x 4 selections, 2 controls")


def sample(replay):
    if replay is None:
        return Case(1, 2, 2, 19, 35)
    if not re.fullmatch(r"[0-9]+:[0-9]+", replay):
        raise ValueError("expected a seed and a draw index")
    args = dict(REPLAY=replay, TESTS=0)
    one, = stream("draw", **args)
    if [one] != stream("draw", **args):
        raise ValueError("unstable replay")
    return one


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--point", help="opt into a source_views Ephyra replay (seed:index)")
    with TemporaryDirectory() as tmp:
        verify(Path(tmp), sample(parser.parse_args().point), ROOT / ".lake/build/lib/lean", ROOT)
