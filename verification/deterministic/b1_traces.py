"""Projection support for comparisons whose proofs are independent of the search or witness."""
from pathlib import Path
import re

import b1_projection as p
from b1_projection import same,need,ROOT

SELF=p.BASE+"b1_traces.py"
CONCURRENT="Theseus.Library.Concurrent."
PROTOCOL="tests/framework/protocol/Protocol"
HEADER="examples/library/"
ORIGINS={
    "Theseus.Library.Queue.Library":["queue.hpp"],
    "Theseus.Library.IntList.Library":["int_list.hpp"],
    "Theseus.Library.Integral.Increment":["conversion.hpp"],
    "Theseus.Library.Integral.IncrementProgram":["conversion.cpp","conversion.hpp"],
    "Theseus.Library.Integral.Adjustment":["conversion_method.hpp"],
    "Theseus.Library.Integral.AdjustmentProgram":["conversion_method.cpp","conversion_method.hpp"],
    CONCURRENT+"CellProgram":["cell.cpp","cell.hpp"],
    CONCURRENT+"CellLibrary":["cell.hpp"],
    CONCURRENT+"Program":["parallel.cpp","queue.hpp"],
    "Theseus.Applications.StrideProgram":["tests/framework/stride.cpp","tests/framework/stride.hpp"],
}


def origins(case):
    files=set()
    for name,rec in case["graph"].items():
        if rec["compile"]:
            continue
        path=ROOT/rec["path"]
        raw=path.read_text()
        headers=[s for s in raw.splitlines() if s.startswith("-- ") and " SHA256 " in s
                 and not s.startswith("-- Declarations ")]
        if headers or name in ORIGINS:
            need(name in ORIGINS,"unreviewed header "+name)
            paths=[f if "/" in f else HEADER+f for f in ORIGINS[name]]
            same(headers,["-- "+f+" SHA256 "+p.digest(ROOT/f) for f in paths],"translated program "+name)
            files.update(paths)
    return files


def read(path,*spans):
    lines=(ROOT/path).read_text().splitlines(True)
    return "".join("".join(lines[a-1:b]) for a,b in spans)


def once(text,old,new):
    same(text.count(old),1,"unique projection boundary "+old)
    return text.replace(old,new)


def imported(mods):
    return "".join("import "+m+"\n" for m in mods)+"\n"


def assumptions(names):
    return "".join("#print axioms "+name+"\n" for name in names)


def quoted(names):
    return "["+", ".join("``"+x for x in names)+"]"


def report(mods,s):
    title=" ".join(s[k] for k in ("row","case","arm"))
    return f"""
  for mod in [{",".join("`"+m for m in mods)}] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "missing {{mod}}"
    let data := env.header.moduleData[idx]!
    let mut bodies : Nat := 0
    let mut expanded : Nat := 0
    for info in data.constants do
      if let some body := info.value? (allowOpaque:=true) then
        bodies := bodies + 1
        expanded := expanded + ((occurrences body).run {{}}).1
    logInfo m!"projected {{mod}} declarations={{data.constants.size}} imports={{data.imports.size}} bodies={{bodies}} occurrences={{expanded}}"
  logInfo "checked {title}"
"""


def compare_type(target,expected):
    return """/-- Count expanded expression occurrences using cached subtotals for shared nodes. -/
private def occurrences (e : Lean.Expr) : StateM (Std.HashMap Lean.Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => do return 1 + (← occurrences f) + (← occurrences a)
    | .lam _ t b _ | .forallE _ t b _ => do return 1 + (← occurrences t) + (← occurrences b)
    | .letE _ t v b _ => do return 1 + (← occurrences t) + (← occurrences v) + (← occurrences b)
    | .mdata _ t | .proj _ _ t => do return 1 + (← occurrences t)
    | _ => pure 1
  modify (·.insert e n)
  return n

"""+f"""run_meta do
  unless ← Meta.isDefEq (← getConstInfo ``{target}).type (mkConst ``{expected}) do
    throwError "changed goal"
  logInfo "matched {target}"

"""


class Review(p.Adapter):
    def location(self,root,src):
        super().location(root,src)
        same(Path(__file__).resolve()==ROOT/SELF,True,"shared audit reader")
        same(p.digest(ROOT/SELF),src["files"][SELF]["sha256"],"shared reader source")

    def support(self):
        for path,h in self.PINS.items():
            same(p.digest(ROOT/path),h,"proof source "+path)
        return p.support(self.JOB)

    def inputs(self,case,s,texts):
        return {SELF,*self.PINS,*origins(case)}

    def design(self,folder,s,deps):
        texts=self.lean(s)
        case=p.graph(folder,texts,deps,self.AUDIT)
        active=p.links.restrict(self.MEASURED,case["graph"],case["native"])
        same(active["order"],case["order"][:len(active["order"])],"control loaded before proof")
        same(case["native"],{},"unexpected new importer")
        same(list(texts)[-1],self.AUDIT,"audit after all evidence")
        self.scope(s,case,active)
        return texts,case

    def reports(self,case,s,texts,logs):
        need(all(not logs.get(m) for m in texts if m!=self.AUDIT),"unexpected projection output")
        report=logs[self.AUDIT]
        axioms,mods,ok,matched={}, {}, [], []
        for line in report.splitlines():
            need(line.startswith(("'", "projected ", "checked ", "matched ")), "unexpected audit output")
            if line.startswith("'"):
                m=re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
                need(m and m[1] not in axioms,"missing or duplicate assumption report")
                vals=m[2].split(", ") if m[2] else []
                need(len(vals)==len(set(vals)) and set(vals)<={"Classical.choice","Quot.sound","propext"},
                     "unapproved assumption")
                axioms[m[1]]=vals
            if line.startswith("projected "):
                m=re.fullmatch(r"projected (\w+) declarations=([1-9]\d*) imports=([1-9]\d*) bodies=([1-9]\d*) occurrences=([1-9]\d*)",line)
                need(m and m[1] not in mods,"invalid module census")
                need(int(m[4])<=min(int(m[5]),int(m[2])),"impossible occurrence census")
                mods[m[1]]=dict(declarations=int(m[2]),imports=int(m[3]),bodies=int(m[4]),occurrences=int(m[5]))
            if line.startswith("checked "):
                ok.append(line)
            if line.startswith("matched "):
                matched.append(line[8:])
        same(ok,["checked "+" ".join(s[k] for k in ("row","case","arm"))],"selected arm")
        same(matched,[self.target(s)],"exact type")
        same(list(mods),list(texts)[:-1],"projected modules")
        same(list(axioms),self.roots(s),"root assumptions")
        positive=p.links.restrict(self.MEASURED,case["graph"],case["native"])
        return dict(modules=mods,assumptions=axioms,target=matched[0],positive=sorted(positive["graph"]),
                    downstream=sorted(set(case["graph"])-set(positive["graph"])),
                    evidence=self.evidence(s,texts))

    def prices(self,case,s,texts,raw):
        bill=p.partition(case,texts,self.MEASURED,raw,self.PINS,origins(case))
        # Non-additive whole-file views. A module can contribute to several concepts.
        links=self.charges(s)
        same(list(links),self.CHARGES,"charge order")
        views={}
        for name,modules in links.items():
            need((modules or (name=="e-classes" and s["arm"]=="directed")) and len(modules)==len(set(modules)),"empty or repeated module charge")
            views[name]={m:(raw["generated"][m] if m in texts else
                            raw["wholeFiles"][case["graph"][m]["path"]]) for m in modules}
        bill["matrixViews"]=views
        bill["throughInput"]=case["order"][:case["order"].index(self.MEASURED)+1]
        return bill
