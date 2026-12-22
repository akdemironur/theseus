"""Optional public source sensitivity. Run from project root with PLAN GENERATED_DIR."""
from collections import defaultdict
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

def require(ok, why):
    if not ok:
        raise ValueError(why)

def digest(p):
    return sha256(Path(p).read_bytes()).hexdigest()

plan, generated = map(Path, sys.argv[1:])
meter = Path("scripts/framework_measure.py")
require(digest(meter) == "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33", "lexer changed")
lexer = runpy.run_path(str(meter))
tc = Path("tests/framework/transfer/composed")
ts = Path("tests/framework/synthesis")
clients = ("Credit", "Empty")
modules = {}
roles = defaultdict(set)
files = {}
external = set()
scope = defaultdict(list)
cpp = {tc/"Both.hpp", tc/"Toll.hpp", ts/"Recurrence.hpp", Path("examples/library/int_list.hpp")}
cpp_by = {c: cpp | {tc / (c + ".cpp")} for c in clients}
for f in set.union(*cpp_by.values()):
    actual = re.findall('^#include (.*)$', f.read_text(), re.M)
    want = {"Both.hpp": ['"Recurrence.hpp"', '"Toll.hpp"'], "Recurrence.hpp": ['"int_list.hpp"'],
            "Credit.cpp": ['"Both.hpp"'], "Empty.cpp": ['"Both.hpp"']}.get(f.name, [])
    require(actual == want, "unexpected includes " + str(f))

@cache
def source(name):
    p = Path(name)
    if name.startswith("generated/"):
        p = generated / p.relative_to("generated")
    text = p.read_text()
    clean = lexer["strip_comments"](text, p.suffix)
    files[name] = dict(sha256=digest(p), lines=len(text.splitlines()), tokens=len(lexer["WORD"].findall(clean)))
    return clean

def imports(name):
    for line in source(name).splitlines():
        if not re.match(r"^\s*(?:(?:public|meta|private)\s+)*import\b", line):
            continue
        m = re.fullmatch(r"\s*import\s+([A-Za-z0-9_'.]+)\s*", line)
        require(m, "unsupported import in " + name)
        yield m[1]

@cache
def project(mod):
    if mod.split(".")[0] in {"Lean", "Init", "Std", "Qq", "Batteries", "Iris"}:
        external.add(mod)
        return set()
    require(mod.startswith("Theseus."), "unknown import " + mod)
    p = mod.replace(".", "/") + ".lean"
    return {p}.union(*(project(x) for x in imports(p)))

def role(mod):
    if mod in ("PublicCalls", "PublicEntry", "PublicTrace", "BindCalls"):
        return "public"
    if mod in ("ScalarProvider", "Charge"):
        return "headerProvider"
    if mod in ("JoinedHeader", "RecurrenceSource"):
        return "generated"
    if mod.startswith("Recurrence"):
        return "programProvider"
    if mod == "Install":
        return "install"
    if mod.startswith("tests.framework."):
        return "auditSupport"
    if mod == "NormalWalk":
        return "witness"
    for suffix in ("Link", "Run", "Query", "Audit"):
        if mod in [c + suffix for c in clients]:
            return "witness" if suffix == "Run" else suffix.lower()
    raise ValueError(mod)

for row in plan.read_text().splitlines():
    if not row.startswith("source\t"):
        continue
    _, key, path, edge = row.split("\t")
    tag, mod = key.split("/")
    group = role(mod)
    if group == "generated":
        case = "Both" if tag == "shared" else tag
        expected = cpp if case == "Both" else cpp_by[case]
        rel = f"{case}/{mod}.lean"
        require(path.endswith("/generated/" + rel), path)
        text = (generated / rel).read_text()
        origins = re.findall(r"^-- (\S+\.(?:cpp|hpp)) SHA256 ([a-f0-9]{64})$", text, re.M)
        require(sorted(origins) == sorted((str(f),digest(f)) for f in expected), rel)
        require(f"def Theseus.Tests.{mod}.program_declarations :" in text, rel)
        name = "generated/" + rel
    else:
        name = str(Path(path))
        require(name.startswith("tests/framework/") and name.endswith(mod.replace(".", "/") + ".lean"), name)
    require(tag in ("shared", *clients) and key not in modules, key)
    local, deps = set(), set()
    for imp in imports(name):
        found = [q for q in modules if q.split("/")[0] in {tag, "shared"} and q.split("/")[1] == imp]
        if not found:
            deps.update(project(imp))
            continue
        require(len(found) == 1, imp)
        local.update({found[0]}, modules[found[0]]["imports"])
    require(set(edge.split()) == local and len(edge.split()) == len(local), "incorrect graph " + key)
    modules[key] = dict(path=name, imports=sorted(local), role=group)
    roles[group].add(name)
    for t in clients if tag == "shared" else [tag]:
        scope[t].append((name, deps, group == "generated"))

require(len(modules) == 30, "local roster")
def charge(names):
    names = list(names)
    for f in names:
        source(f)
    return dict(files=len(names), **{k: sum(files[f][k] for f in names) for k in ("lines", "tokens")})

def groups(rows):
    return dict(authored={p for p, _, g in rows if not g}, generated={p for p, _, g in rows if g},
                support=set().union(*(ds for _, ds, _ in rows)))

for imp in imports("scripts/ReplayInventory.lean"):
    require(not project(imp), "review observer project support")
a,b = map(lambda x: groups(scope[x]), clients)
for tag, vals in zip(clients, (a,b)):
    require(len(scope[tag]) == 20 and len(modules[tag+"/"+tag+"Audit"]["imports"]) == 19, tag)
    vals["native"] = set(map(str, cpp_by[tag]))
    vals["observer"] = {"scripts/ReplayInventory.lean"}
by_scope = {"Credit": a, "Empty": b,
            "overlap": {k:a[k]&b[k] for k in a}, "union": {k:a[k]|b[k] for k in a},
            "extraCredit": {k:a[k]-b[k] for k in a}, "extraEmpty": {k:b[k]-a[k] for k in a}}
totals = {tag:{k:charge(v) for k,v in vals.items()} for tag,vals in by_scope.items()}
gen_support = {f for f in by_scope["union"]["support"]
               if any(line.startswith(("-- Generated by", "/- Generated by")) for line in Path(f).read_text().splitlines()[:5])}
print(json.dumps(dict(lexer=digest(meter), totals=totals, roles={k:charge(v) for k,v in roles.items()},
    authoredWithRepeatedCompilations=charge(r["path"] for r in modules.values() if r["role"] != "generated"),
    generatedInSupport=sorted(gen_support), external=sorted(external), modules=modules, files=files),
    indent=2, sort_keys=True))
