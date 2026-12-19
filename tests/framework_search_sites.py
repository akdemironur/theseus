"""Replay an unchanged open proof against a freshly moved search header."""
import os
from pathlib import Path
import re
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "fuzz"))
from search_clients import caller, link
from search_launch import witness
from source_views import run, digest, check_axioms

LIB = Path("Theseus/Library/Search/Library")
SELECT = Path("Theseus/Applications/Seek/SelectedAt")
PROVIDER = SELECT.with_name("ImplementationAt")
HEADER = Path("examples/library/search.hpp")
SELECTION = HEADER.with_name("search_selection.cpp")
INCLUDED = HEADER.with_name("noise.hpp")
SOURCE = HEADER.with_name("search_cursor.cpp")


def moved(header):
    header = header.replace("#pragma once", '#pragma once\n#include "noise.hpp"\n')
    header = header.replace('namespace search {', '''namespace search {
inline int untouched(int extra) { return extra; }

''')
    edits = dict(values="entries", r="subrange", it="current_element", end="fence",
                 other="another_iterator")
    header = re.sub(r"\b(values|r|it|end|other)\b", lambda m: edits[m[0]], header)
    return (header.replace("    ", "      ").replace("while (", "\n   // scan the range\n  while (\n        ")
            .replace(" && ", " &&\n         ")
            .replace("return *pos;", "\n        return *pos;\n    ")
            .replace("++pos; return", "\n     ++pos;\n   return")
            .replace("another_iterator.pos;", "\n       another_iterator.pos;"))


def overlay(folder, project, docs):
    """Shadow only the selected library and its proof modules. Omit prior proofs."""
    allowed = set(("Model Public RangeLayout Syntax Layout Cost Window CursorState Contract "
                   "Cleanup Aggregate RangeInit RangeOwnership RangeStorage RangeExit ClientSyntax").split())

    def mount(stem):
        for old in (project / stem).iterdir():
            name = stem / old.name
            if any(name in x.parents for x in (LIB, SELECT)):
                (folder / name).mkdir()
                mount(name)
            elif name.parent == LIB.parent and name.stem not in allowed:
                continue
            elif name.parent == SELECT.parent and name.stem in {"SelectedAt", "Selected", "ImplementationAt", "Implementation"}:
                continue
            else:
                (folder / name).symlink_to(old)
    (folder / "Theseus").mkdir()
    mount(Path("Theseus"))
    for proof in (SELECT, PROVIDER):
        path = proof.with_suffix(".lean")
        (folder / path).write_bytes((docs / path).read_bytes())


def audit():
    source = (ROOT / "tests/LogicDependencies.lean").read_text()
    checks = source[source.index("private def dependencies"):source.index("/-- A public tactic")]
    return """import Link
import Witness
import Lean
open Lean Theseus Theseus.Logic
""" + checks + """
set_option maxHeartbeats 25000000
run_cmd Lean.Elab.Command.liftCoreM do
  let header := (← getEnv).header
  let modules := header.moduleNames.toList.filter ((`Theseus.Applications.Seek).isPrefixOf ·)
  let forbidden := [`Theseus.run,`Theseus.explore,`Theseus.Steps,`Theseus.OutcomeOf,`Theseus.Reaches,
    `Theseus.Logic.Witnesses,`Theseus.Logic.adequacy,`Theseus.Library.Search.implementation,
    `Theseus.Library.Search.generic]
  let callers := header.moduleNames.toList.filter ((`Theseus.Applications.SeekClient).isPrefixOf ·)
  importBarrier [`Caller] (modules ++ [`Theseus.Library.Search.Library,`Link,`Witness])
  importBarrier modules (callers ++ [`Program,`Caller,`Link,`Witness,`Theseus.Applications.Seek.Selected,
    `Theseus.Applications.Seek.Implementation,
    `Theseus.Library.Search.Translation,`Theseus.Library.Search.Implementation,`Theseus.Library.Search.Operators,
    `Theseus.Library.Search.Raw,`Theseus.Library.Search.Objects,`Theseus.Library.Search.Client])
  importBarrier [`Theseus.Applications.Seek.Body] [`Theseus.Applications.Seek.SelectedAt,`Theseus.Library.Search.Library]
  importBarrier [`Link] [`Witness]
  importBarrier [`Witness] (modules ++ [`Caller,`Link])
  for mod in header.moduleNames, data in header.moduleData do
    if modules.contains mod || [`Caller,`Program,`Theseus.Library.Search.Library].contains mod then
      audit s!"all {mod}" (data.constants.toList.map (·.name)) forbidden []
  audit "implementation" [``Applications.Seek.implementationAt] forbidden
    [``Header.Linked,``Applications.Seek.selectedAt,``Applications.Seek.instantiatedAt,
     ``Applications.Seek.locations,``Applications.Seek.genericAt,``Framework.definition,
     ``Framework.Part.binding,``Framework.Part.formal,``Framework.Sites.function,
     ``Applications.Seek.Operators.increment,``Applications.Seek.Operators.unequal,
     ``Applications.Seek.Operators.equal,``Applications.Seek.Operators.dereference,
     ``Applications.Seek.Operations.traverse,``Step]
  audit "client" [``Probe.verified] forbidden
    [``Applications.Seek.implementationAt,``Framework.Aggregate.close,``Probe.linked,``Probe.caller,``Probe.program]
  audit "adequacy" [``Probe.safe] [``Probe.witness,``Theseus.run] [``Probe.verified,``adequacy]
  audit "witness" [``Probe.witness] [``Probe.verified,``Probe.caller,``VerifiedMain] [``Probe.program,``initial_sound]

namespace Theseus.Applications.Seek
#print axioms selectedAt
#print axioms instantiatedAt
#print axioms genericAt
#print axioms implementationAt
end Theseus.Applications.Seek
"""


def verify(folder, project, docs):
    overlay(folder, project, docs)
    (folder / "lean-toolchain").symlink_to(ROOT / "lean-toolchain")
    base = check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(folder), base)), LEAN_NUM_THREADS="1")
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve()
    record = {}

    def build(module, text=None, error=False, namespace=None):
        path = Path(module).with_suffix(".lean")
        if text:
            (folder / path).write_text(text)
        out = run(folder, record, str(module), "lean", "-j1", "-R", ".", "-o",
                  path.with_suffix(".olean"), path, env=env, status=int(error))
        if namespace:
            check_axioms(text, out, namespace)
        return out

    def native(name, cmd, *args, status=0):
        return run(folder, record, name, cli, "import", *cmd, *args, env=env, status=status)

    flags = ["--include", HEADER.parent, "--instantiate", SELECTION]
    items = [
        [HEADER, LIB.with_suffix(".lean"), "--name", "Theseus.Library.Search.library", "--library", *flags],
        [SOURCE, "Program.lean", "--name", "Probe.program", "--link", HEADER, *flags],
    ]

    def stale(cmd):
        path = folder / cmd[1]
        old = path.read_bytes()
        log = native("stale-" + path.name, cmd, status=1)
        if not log.startswith("Missing or stale translation ") or path.read_bytes() != old:
            raise ValueError(f"wrong stale rejection for {path}")

    def refresh(cmd):
        path = folder / cmd[1]
        native("write-" + path.name, cmd, "--write")
        fresh = path.read_text()
        native("read-" + path.name, cmd)
        required = {HEADER, SELECTION, cmd[0]}
        if (folder / INCLUDED).exists():
            required.add(INCLUDED)
        if fresh != path.read_text() or not all(digest((folder / p).read_text()) in fresh for p in required):
            raise ValueError(f"missing native identity or changed read for {path}")
        return fresh

    (folder / HEADER.parent).mkdir(parents=True)
    for file in (SOURCE, HEADER, SELECTION):
        (folder / file).write_bytes((ROOT / file).read_bytes())
    old = refresh(items[0])
    refresh(items[1])
    if old != (ROOT / LIB.with_suffix(".lean")).read_text():
        raise ValueError("unexpected starting translation")

    header = moved((ROOT / HEADER).read_text())
    (folder / HEADER).write_text(header)
    unrelated = "inline int unrelated(int x) { int y = x; return y; }\n"
    extra = "inline int extra(int z) { return z; }\n"
    (folder / INCLUDED).write_text(unrelated + extra)
    for cmd in items:
        stale(cmd)
        refresh(cmd)
    # Reorder unrelated declarations and change only the nested header.
    (folder / INCLUDED).write_text(extra + unrelated)
    for cmd in items:
        stale(cmd)
        refresh(cmd)
    src = (ROOT / SOURCE).read_text()
    (folder / SOURCE).write_text(re.sub(r"\b(a|r)\b", r"edited_\1", src.replace("    ", "\n   ")))
    stale(items[1])
    refresh(items[1])
    fresh = (folder / LIB.with_suffix(".lean")).read_text()
    params = r'id := "(d\d+)",\s+ty := Theseus.Ty.record "search::Cursor<int, 2>"'
    sites = r'atLoc := "examples/library/search.hpp:(\d+:\d+)"'
    for pattern in (params, sites):
        before, after = [re.findall(pattern, text) for text in (old, fresh)]
        if not before or len(before) > len(after) or before == after[-len(before):]:
            raise ValueError(f"ineffective variation for {pattern}")
    build(LIB)
    build(SELECT)
    build(PROVIDER)
    build("Program")
    build("Caller", caller("uint2", 2))
    build("Link", link("uint2", 2).replace("Seek.Implementation", "Seek.ImplementationAt")
          .replace("Seek.implementation", "Seek.implementationAt"), namespace="Probe")
    build("Witness", witness(2), namespace="Probe")
    build("Inspect", audit(), namespace="Theseus.Applications.Seek")
    wrong = build("Wrong", caller("uint4", 2), error=True)
    if "no compatible dictionary" not in wrong or "unsolved goals" not in wrong:
        raise ValueError("wrong specialization was not rejected at the contract")

    # A type-preserving operator change must reach the exact source equality.
    changed = header.replace("++pos;", "--pos;")
    if changed == header:
        raise ValueError("ineffective operator edit")
    (folder / HEADER).write_text(changed)
    for cmd in items:
        stale(cmd)
        refresh(cmd)
    build(LIB)
    out = build(SELECT, error=True)
    line = changed[:changed.index("--pos;")].count("\n") + 1
    marker = f"starting at {HEADER}:{line}:"
    if marker not in out or "Source.increment" not in out or "timeout" in out:
        raise ValueError(f"missing exact operator obligation\n{out[:900]}")
    print("Search moved header, transitive freshness, caller, link, witness, specialization and operator checked")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        verify(Path(tmp), ROOT / ".lake/build/lib/lean", ROOT)
