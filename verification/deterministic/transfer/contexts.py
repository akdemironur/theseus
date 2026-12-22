"""Compare direct module occurrences at a fixed, independently inspected Lean search path.

Only a readback. This cannot establish that the compiler or the capture was trusted.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

BASE = Path.cwd()
LIB = Path(".lake/build/lib/lean")
LEAN = Path(os.getenv("ELAN_HOME", Path.home()/".elan")) / "toolchains/leanprover--lean4---v4.37.1/lib/lean"
PACKAGES = tuple(BASE/".lake/packages"/name/LIB for name in ("Qq", "batteries", "iris/Iris"))
COMMON = ("PublicCalls PublicEntry PublicTrace BindCalls Charge JoinedHeader ScalarProvider "
          "NormalWalk tests.framework.AuditModules tests.framework.KernelDeps").split()
IMPORTED = "RecurrenceCases RecurrenceSeries RecurrenceActivation RecurrenceSeriesCall Install".split()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def key(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def file_digest(f):
    require(f.is_file() and f.resolve() == f, f"noncanonical module {f}")
    with f.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def rows(data, arity):
    table = {}
    for line in data.splitlines():
        parts = line.split("\t")
        name = parts[0]
        require(len(parts) == arity and re.fullmatch(r"[\w']+(?:\.[\w']+)*", name)
                and name not in table, "invalid inventory line or duplicate module")
        table[name] = parts[1:]
    return table


def read(tag, local, direct, closure, roots):
    require(local.is_absolute() and local.resolve() == local, "local path")
    expected = set(COMMON + IMPORTED + ["RecurrenceSource"] +
                   [tag + role for role in ("Query", "Run", "Link", "Audit")])
    imports, graph = rows(direct, 4), rows(closure, 2)
    require(set(imports) == expected, "local roster")
    external, objects = {}, {}
    for name, (path,) in graph.items():
        rel = Path(name.replace(".", "/") + ".olean")
        f = Path(path)
        if name in expected:
            require(f == local/rel and imports[name][0] == path, "wrong local object " + name)
            objects[name] = file_digest(f)
        else:
            require(any(f == root/rel for root in roots), "unexpected external module " + name)
            external[name] = path
    require(set(objects) == expected, "missing local dependency")
    require({f for f in local.rglob("*.olean")} ==
            {Path(rec[0]) for rec in imports.values()}, "extra local object")
    edges = {}
    for name, (_, count, deps) in imports.items():
        require(re.fullmatch("[1-9][0-9]*", count), "empty payload")
        deps = deps.split()
        require(deps and set(deps) <= graph.keys(), "unknown direct import")
        edges[name] = deps
    return dict(objects=objects, edges=edges, root=tag+"Audit"), external


def identify(record, external):
    """Preserve import order and multiplicity. Include the common installed universe once per identity."""
    keys, active = {}, set()

    def visit(name):
        if name in keys:
            return keys[name]
        require(name not in active, "import cycle")
        active.add(name)
        deps = []
        for child in record["edges"][name]:
            deps.append([child, visit(child) if child in record["objects"] else external[child]])
        active.remove(name)
        keys[name] = key([name, record["objects"][name], deps])
        return keys[name]

    visit(record["root"])
    require(keys.keys() == record["objects"].keys(), "unreachable local object")
    scope = key(external)
    return {name: key([scope, k]) for name, k in sorted(keys.items())}


def require_scope(issued, current):
    require(issued == current, "different dependency context")


def compare(left, right):
    (a, installed), (b, other) = left, right
    require(installed == other, "different external paths")
    outside = {name: file_digest(Path(path)) for name, path in installed.items()}
    ka, kb = identify(a, outside), identify(b, outside)
    common = ka.keys() & kb.keys()
    equal = sorted(n for n in common if ka[n] == kb[n])
    same_bytes = sorted(n for n in common if a["objects"][n] == b["objects"][n])
    require(equal == sorted(COMMON), "shared proof scope drift")
    require(ka["RecurrenceSource"] != kb["RecurrenceSource"], "same executable")
    rejected = []
    for n in IMPORTED:
        try:
            require_scope(ka[n], kb[n])
        except ValueError:
            rejected.append(n)
    require(rejected == IMPORTED, "unrejected dependency change")
    for n in COMMON:
        require_scope(ka[n], kb[n])
    return dict(schema="theseus.composed-context/1", acceptance=False, reuseCredit=0,
                externalModules=len(outside), external=key(outside), sameScope=equal,
                sameBytes=same_bytes, differentDespiteEqualBytes=sorted(set(same_bytes)-set(equal)),
                rejected=rejected, left=ka, right=kb, inputs=[a,b])


def capture(out, tag):
    def readback(name):
        return (out/"logs"/(tag+"."+name)/"stdout").read_text()
    return tag, out/"replay"/tag, readback("imports"), readback("closure"), (BASE/LIB, *PACKAGES, LEAN)


def report(out):
    return compare(*(read(*capture(out, tag)) for tag in ("Credit", "Empty")))


if __name__ == "__main__":
    out, = sys.argv[1:]
    print(json.dumps(report(Path(out)), sort_keys=True, indent=2))
