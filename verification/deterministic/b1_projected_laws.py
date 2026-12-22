"""Shared projection checks for loop records and materialized algorithms."""
from pathlib import Path
import re

import b1_projection as b
from b1_projection import ROOT, digest, same, need


SELF = b.BASE + "b1_projected_laws.py"
TEST = "tests/framework/"
FW = "Theseus/Framework/"
LIB = "Theseus/Library/"
PARTS = "tests.framework.AuditParts"


def unique(text, old, new):
    same(text.count(old),1,"unique proof splice "+old)
    return text.replace(old,new)


def chunk(text, start, end):
    same(text.count(start),1,"opening "+start)
    tail = text[text.index(start):]
    need(end in tail,"closing "+end)
    return tail[:tail.index(end)]


def read(pins, path):
    same(digest(ROOT/path),pins[path],"source "+path)
    return (ROOT/path).read_text()


def add(graph, name, compile=False):
    if name in graph or name.partition(".")[0] in b.catalog.EXTERNAL:
        return
    base,path = b.catalog.source(name)
    imports = b.catalog.imports(name,path)
    for child in imports:
        add(graph, child)
    local = compile or name in b.catalog.SUPPORT or any(graph.get(m,{}).get("compile") for m in imports)
    graph[name] = dict(base=base,path=path,compile=local,imports=imports)


def flatten(mapping):
    return list(dict.fromkeys(x for group in mapping.values() for x in group))


def prints(names):
    return "\n"+"".join("#print axioms "+n+"\n" for n in names)


def refs(names, quote="``"):
    return "["+",".join(quote+n for n in names)+"]"


def expectations(site,arm,checks,types):
    return [*(f"same statement {x} and {y}" for x,y in types),
            "forbidden dependency "+checks[0][2][0],
            "reviewed "+site+" "+arm]


def audit(site, arm, modules, checks, types, groups):
    """Read actual theorem types and opaque proofs after the positive and control modules."""
    text = "".join("import "+x+"\n" for x in [*modules,PARTS])+"""
namespace ReviewedLaws
open Lean Meta Theseus.Tests
set_option maxHeartbeats 48000000

private def compareType (a b : Name) : MetaM Unit := do
  let x ← getConstInfo a
  let y ← getConstInfo b
  unless x.levelParams == y.levelParams && x.type == y.type && (← isDefEq x.type y.type) do
    throwError "different statement {a} and {b}"
  logInfo m!"same statement {a} and {b}"

private def forbid (env : Environment) (root n : Name) : CoreM Unit := do
  try
    checkPass env [root] [n] []
  catch ex =>
    unless (← ex.toMessageData.toString).endsWith s!"depends on forbidden {n}" do throw ex
    logInfo m!"forbidden dependency {n}"
    return
  throwError "dependency control accepted"

run_meta do
  let env ← getEnv
"""
    for a,c in types:
        text+=f"  compareType ``{a} ``{c}\n"
    for root,blocked,required in checks:
        need(root not in required and not any(x==y or x.startswith(y+".") for x in required for y in blocked),
             "contradictory dependency request")
        text+=f'  checkPass env [``{root}] {refs(blocked,"`")} {refs(required)}\n'
    for names,blocked,required in groups:
        text+=f'  checkParts env {refs(names,"`")} {refs(blocked,"`")} {refs(required)}\n'
    text+=f"  forbid env ``{checks[0][0]} ``{checks[0][2][0]}\n"
    return text+f'  logInfo "reviewed {site} {arm}"\nend ReviewedLaws\n'


def read_reports(texts, logs, label, marks):
    """Do not interpret a printed name alone as evidence of a particular dependency."""
    reports = {}
    for m,source in texts.items():
        if m==label:
            continue
        expected = re.findall(r"^#print axioms (\S+)$",source,re.M)
        actual = []
        for line in logs[m].splitlines():
            hit = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
            need(hit,"unexpected proof diagnostic "+m)
            axioms = hit[2].split(", ") if hit[2] else []
            need(set(axioms)<={"propext","Classical.choice","Quot.sound"} and
                 len(set(axioms))==len(axioms),"unreviewed assumption")
            actual.append([hit[1],axioms])
        same([x[0] for x in actual],expected,"ordered reports "+m)
        reports[m] = actual
    same(logs[label].splitlines(),marks,"audit disposition")
    return reports


class Reviewed(b.Adapter):
    def design(self,folder,slot,deps):
        site,arm = slot["case"],slot["arm"]
        texts = self.body(site,arm)
        checks,types,groups = self.evidence(site,arm)
        texts[self.AUDIT]=audit(site,arm,list(texts),checks,types,groups)
        case = b.graph(folder,texts,deps,self.AUDIT)
        self.boundary(case,site,arm)
        return texts,case

    def inputs(self,case,slot,texts):
        same(str(Path(__file__).resolve()),str(ROOT/SELF),"shared law reader")
        files = set(self.archives(slot["case"]))
        for name,spec in case["graph"].items():
            path=spec["path"]
            if path in self.PINS:
                files.add(path)
            if name in self.EMBEDDED:
                src = read(self.PINS,path)
                stamps = re.findall(r"^-- (\S+) SHA256 ([0-9a-f]{64})$",src,re.M)
                same([x for x in stamps if x[0]!="Declarations"],
                     [(f,self.PINS[f]) for f in self.EMBEDDED[name]],"native source "+name)
                files.update(self.EMBEDDED[name])
        for spec in case["native"].values():
            files.update(spec["files"])
        for path in files:
            same(digest(ROOT/path),self.PINS[path],"law input "+path)
        return files|{SELF}

    def reports(self,case,slot,texts,logs):
        same(list(logs),case["order"],"proof report inventory")
        return self.projected(slot,texts,{m:logs[m] for m in texts})

    def projected(self,slot,texts,logs):
        same(list(logs),list(texts),"projection scope")
        site,arm = slot["case"],slot["arm"]
        checks,types,groups = self.evidence(site,arm)
        marks = expectations(site,arm,checks,types)
        declarations = read_reports(texts,logs,self.AUDIT,marks)
        return dict(declarations=declarations,typePairs=types,dependencies=checks,
                    modules=groups,review=logs[self.AUDIT].splitlines())

    def prices(self,case,slot,texts,raw):
        embedded = {f for m,fs in self.EMBEDDED.items() if m in case["graph"] for f in fs}
        out = b.partition(case,texts,self.MEASURED,raw,self.archives(slot["case"]),embedded)
        # Classify actual generated boundaries, keeping these diagnostic details
        # nested inside the existing whole-file denominator.
        groups=self.sections(slot["case"],slot["arm"])
        same("".join(groups.values()),texts[self.MEASURED],"measured section coverage")
        prices={k:b.n.lex(src,".lean") for k,src in groups.items()}
        same(sum(prices.values()),raw["generated"][self.MEASURED],"section tokens")
        out["withinApplication"]=prices
        return out
