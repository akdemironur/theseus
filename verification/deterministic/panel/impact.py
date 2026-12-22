"""Development-only query and lexical recount of the 21 public tasks and the 16-task panel."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import b1_impact as impact
from b1_impact import c, v, same, need

HISTORICAL="8772193d19f1f150ca49e62bc7a63001c370762a"
SOURCE="509b0b64bfcbb5d89ede1c4fb648d653248736f8"
PANEL_SOURCE="2340ec346b87c879bb8b8e635107e545394e567b"


def git(*args):
    return subprocess.check_output(["git","--no-replace-objects",*args],cwd=v.ROOT)


class Source:
    """Provide only historical tree membership and digest-checked frozen specification text."""
    def __init__(self,inventory):
        same(inventory["baseline"], HISTORICAL, "inventory reference")
        self.files=inventory["files"]
        self.paths=set(git("ls-tree","-r","--name-only",SOURCE).decode().splitlines())

    def __truediv__(self,path):
        return Blob(self,path)


class Blob:
    def __init__(self,tree,path):
        self.path,self.tree=path,tree

    def exists(self):
        return self.path in self.tree.paths

    def read_bytes(self):
        data=git("cat-file","blob",SOURCE+":"+self.path)
        same(c.digest(data),self.tree.files[self.path],"frozen specification")
        return data

    def read_text(self):
        return self.read_bytes().decode()


def imports(parents,modules):
    """Check direct project edges against the current text, including modules without charged terms."""
    reached=set()
    todo=[m.replace(".","/")+".lean" for m in modules]
    while todo:
        rel=todo.pop()
        if rel in reached:
            continue
        reached.add(rel)
        lines=(v.ROOT/rel).read_text()
        found=re.findall(r"^(?:public +)?import +((?:Theseus\.)[\w.']+)",lines,re.M)
        same(parents[rel],[m.replace(".","/")+".lean" for m in found],"stale import "+rel)
        todo.extend(parents[rel])
    same(sorted(reached),sorted(parents),"loaded project modules")


def reach(plan,parents):
    tasks={}
    for case in plan["cases"]:
        seen=tasks.setdefault(case["id"],set())
        modules=[a[k] for a in case["attempts"] for k in ("module","adapter_module") if k in a]
        todo=[n.replace(".","/")+".lean" for n in [case["link_module"],*modules]]
        while todo:
            path=todo.pop()
            if path not in seen:
                seen.add(path)
                todo.extend(parents[path])
    return tasks


def role_review(old,parents,bills,reader,plan):
    """Price every changed loaded file as handwritten work, including moved shared logic."""
    original={line.split("\t",1)[1]:line.split()[2] for line in
              git("ls-tree","-r",old,"--","Theseus").decode().splitlines()}
    tasks=reach(v.read(v.ROOT/v.PLAN),parents)
    used=set(parents)
    for bill in bills.values():
        used.update(bill["files"])
    changed={}
    for rel in sorted(used):
        text=(v.ROOT/rel).read_bytes()
        if original.get(rel)==hashlib.sha1(b"blob "+str(len(text)).encode()+b"\0"+text).hexdigest():
            continue
        prior=git("cat-file","blob",original[rel]) if rel in original else b""
        def count(data):
            clean=reader.strip_comments(data.decode(),Path(rel).suffix)
            return [len(data.splitlines()),len(reader.WORD.findall(clean))]
        charged={scope:sorted({e["category"] for k in plan["selection"]["tasks"]
                  for e in bill["costs"][k] if e["path"]==rel}) for scope,bill in bills.items()}
        a,b=count(prior),count(text)
        changed[rel]=dict(before=a,after=b,saved=a[1]-b[1],categories=charged,
                          original=c.digest(prior),current=c.digest(text),
                          tasks=sorted(k for k,files in tasks.items() if rel in files))
    return dict(changes=changed,allChangedSaved=sum(v["saved"] for v in changed.values()),
                filesWithoutMatchedCharge=[k for k,v in changed.items() if not any(v["categories"].values())])


def roots(plan,policy):
    names,modules=set(),set()
    for case in plan["cases"]:
        names.add(case["link"])
        modules.add(case["link_module"])
        for a in case["attempts"]:
            names.add(a["claim"])
            modules.add(a["module"])
            if "adapter" in a:
                names.add(a["adapter"])
                modules.add(a["adapter_module"])
    for mod,link,claim in policy.get("callers",{}).values():
        modules.add(mod)
        names.update([claim,link])
    return names,modules


def analyze(folder=None):
    panel=c.policies()[2]
    for rel in (v.PLAN,v.INV,v.POLICY,v.METER):
        same(v.digest(v.ROOT/rel),panel["inputs"][rel],"frozen recipe "+rel)
    plan,policy,inv=[v.read(v.ROOT/p) for p in (v.PLAN,v.POLICY,v.INV)]
    meter=v.meter({})
    names,modules=roots(plan,policy)
    loaded={}
    counts={}
    products={}

    def consume(out,selected,text):
        same(sorted(selected),sorted(names),"query roots")
        same(c.digest(text.encode()),panel["charges"]["Query.lean"],"query text")
        if folder is None:
            return text
        graph,parents=v.term_data(out,selected,text)
        imports(parents,modules)
        loaded.update(parents)
        counts.update(modules=len(parents),declarations=len(graph),roots=len(names),
                      terms=v.digest(out/"terms.jsonl"))
        return graph,parents

    scope=v.local(v.SCOPE)
    cost=v.local(v.COST,meter=meter,launch=scope,consume=consume)
    if folder is None:
        return cost.query(names,modules,None)
    old=Source(inv)
    effort=meter.effort
    def read_only(tasks,root,overlay=None):
        if root is old:
            need(overlay is None,"historical overlay")
            prior=v.read(v.ROOT/v.BEFORE)
            same(sorted(prior["tasks"]),sorted(meter.comparison(tasks)),"historical inventory")
            return prior
        return effort(tasks,root,overlay)
    meter.effort=read_only
    def keep(path,data):
        need(path.parent==folder and path.name not in products,"unrecognized output")
        products[path.name]=data
    meter.write=keep
    full=cost.compute(plan,old,policy,folder)
    bills={k:products[k+".json"] for k in impact.SCOPES}
    summary=impact.evaluate(bills,full,panel,inv)
    summary["graph"]=counts
    same(panel["revision"],"3ad4f147fc360b54f6ecb357b85a3d14c4752df7","recorded panel revision")
    summary["review"]=role_review(PANEL_SOURCE,loaded,bills,meter,panel)
    summary["extra"]={k:full[k] for k in ("links","callers","callers_by_span")}
    return summary


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    source=parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--query",action="store_true")
    source.add_argument("--read",type=Path,metavar="DIRECTORY")
    options=parser.parse_args()
    need(Path.cwd()==v.ROOT,"run from project root")
    if options.query:
        sys.stdout.write(analyze())
    else:
        print(v.pretty(analyze(options.read.resolve(strict=True))),end="")
