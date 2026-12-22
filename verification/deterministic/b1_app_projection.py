"""Offline compatibility checks. Run from the source root with Python -IB only."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

ROOT=Path.cwd()
V=ROOT/"verification/deterministic"


def need(cond,msg):
    if not cond:
        raise ValueError(msg)


def no_launch(event,args):
    if event.startswith(("subprocess.","socket.","os.exec","os.spawn","os.posix_spawn","os.fork","os.system",
                         "os.mkdir","os.remove","os.rename","os.symlink","os.link","os.chmod","shutil.")):
        raise RuntimeError("read-only inspection: "+event)
    if event=="open" and (args[2] or 0)&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):
        raise RuntimeError("write attempt: "+str(args[0]))


def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    sys.modules[name]=m
    spec.loader.exec_module(m)
    return m


def observe():
    need(sys.flags.isolated and sys.dont_write_bytecode,"python3 -IB")
    sys.addaudithook(no_launch)
    cov=module("b1_coverage",V/"b1_coverage.py")
    _,matrix,panel=cov.policies()
    slots,_=cov.inventory(matrix,panel,[])
    path=V/"b1_apps.py"
    b=module("b1_apps",path)
    class Local(dict):
        def __missing__(self,rel):
            p=ROOT/rel
            need(p==path or (p.resolve()==p and p.is_relative_to(ROOT) and
                 rel.startswith(("Theseus/","tests/framework/","tests/fixtures/logic/","examples/","verification/deterministic/",
                                 "scripts/","lean-toolchain"))),"outside source policy "+rel)
            item={"sha256":cov.digest(p.read_bytes())}
            self[rel]=item
            return item
    src=dict(commit="0"*40,files=Local())
    root=Path('/tmp')
    jobs=b.jobs(root,src,slots)
    rows=b.rows(slots)
    a=b.readers(src)
    return b,src,root,slots,rows,jobs,a


from collections import Counter
from copy import deepcopy
from functools import lru_cache


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rel(m,ext=".lean"):
    return m.replace(".","/")+ext


def imports(data):
    return re.findall(r"^import ([A-Za-z0-9_.]+)\s*$",data.decode(),re.M)


def identity(slots,rows,jobs,root):
    fixed=[(row,case,arm)
        for row,arms in (("public",["explicit","opt-in"]),("diagnostic-test",["blinded","repair"]))
        for case in "award erase reverse queue growth unique tree failed-body search fifo combined".split()
        for arm in arms]
    need(len({j["output"] for j in jobs})==44,"duplicate slot")
    for (row,case,arm),s,j in zip(fixed,rows,jobs,strict=True):
        k="slot/"+s["slot"]
        need(slots[k]==s and j["keys"]==[k] and (s["row"],s["case"],s["arm"])==(row,case,arm),"matrix alignment")
        work=root/j["output"]/"work"
        need(j["output"]=="apps-"+s["slot"] and j["env"]["TMPDIR"]==str(work) and
             j["env"]["LEAN_PATH"].split(os.pathsep)[0]==str(work) and
             j["env"]["LEAN_NUM_THREADS"]=="1" and j["lane"]==s["lane"] and
             j["condition"] is None,"isolation")


def diagnosis(a,p):
    blind=p.s["arm"]=="blinded"
    mods=[n for n,c in a.diagnoses.items() if c["task"]==p.s["case"]]
    need(len(mods)==1,"unknown site")
    if p.s["case"]=="award":
        mods.append("MovedSite")
    need(p.targets==mods+([] if blind else ["DiagnosticAudit"]),"diagnostic targets")
    need(not set(p.order).intersection(set(a.diagnoses)-set(mods)),"cross-site module")
    need(("DiagnosticAudit" in p.order)==(not blind),"parent in blind")
    lines=(Path("tests/framework/diagnostics")/"DiagnosticAudit.lean").read_bytes().splitlines(True)
    if not blind:
        filtered=p.inputs["DiagnosticAudit.lean"].splitlines(True)
        for before,after in zip(lines,filtered,strict=True):
            sel=re.match(rb"(?:import |  audit `)([\w.]+)",before)
            keep=not sel or sel[1].decode() in mods+["tests.framework.KernelDeps"]
            need((before==after if keep else len(before)==len(after) and not after.strip()),"observer drift")
    details={}
    for m in mods:
        source=Path("tests/framework/diagnostics")/rel(m)
        original=source.read_bytes()
        projected=p.inputs[rel(m)]
        need(len(original)==len(projected),"source offsets")
        for whole,part in zip(original.splitlines(True),projected.splitlines(True),strict=True):
            need(whole==part or (len(whole)==len(part) and not part.strip()),"diagnostic line")
        def probes(bs):
            return [x.start() for x in re.finditer(b"^#cpp_probe_vc site :",bs,re.M)]
        at=probes(original)
        need(len(at)==3 and probes(projected)==(at[:2] if blind else at[2:]),"probe cut")
        if blind:
            need(b"theorem repaired" not in projected and b"cpp_apply_vc" not in projected and
                 b"#print axioms" not in projected,"leaked repair")
        else:
            need(b"theorem repaired" in projected and b"by cpp_apply_vc" in projected,"no repaired proof")
        observer=[(i,x.decode().split()) for i,x in enumerate(lines,1) if x.startswith(b"  audit `"+m.encode()+b" ")]
        need(len(observer)==1,"observer cardinality")
        line,(_,_,rule,path,pos,missing)=observer[0]
        q=projected.decode()
        need("DiagnosticSite.atExpr root "+path in q and
             "DiagnosticSite.Bound root ``root "+path+" "+pos+" site" in q,"binding")
        c=a.diagnoses[m]
        need(c["rule"].endswith(rule[2:]),"observer lemma")
        f,i,j=c["site"].rsplit(":",2)
        need(Path(f).read_text().splitlines()[int(i)-1][int(j)-1:].startswith(c["starts"]),"C++ reference")
        diff=a.parents.difference(original.decode(),[kind for kind,_ in c["first"]])
        need(bool(diff),"missing premise")
        details[m]=dict(site=c["site"],argument=int(missing),parentLine=line,
                        probes=[original.count(b"\n",0,v)+1 for v in probes(projected)])
    return details


@lru_cache(None)
def sdk_header(m):
    path=Path(rel(m))
    need(path.is_relative_to("Theseus") and path.resolve()==ROOT/path,"project header")
    with path.open() as stream:
        lines=[]
        for line in stream:
            if line.strip() and not line.startswith(("import ","prelude","module","public import ")):
                break
            lines.append(line)
    return set(re.findall(r"^(?:public )?import (Theseus\.[\w.]+)\s*$","".join(lines),re.M))


def project(p):
    # Discover imported project sources, with the local roster taking precedence.
    pending=list(p.targets)
    seen=set()
    while pending:
        m=pending.pop()
        if m in seen:
            continue
        seen.add(m)
        if m in p.order:
            nexts=["Theseus.Syntax"] if m in p.trans else imports(p.inputs[rel(m)])
            pending.extend(n for n in nexts if n.startswith("Theseus.") or n in p.order)
        elif m.startswith("Theseus."):
            pending.extend(sdk_header(m))
    # A local build consumes an installed module. Its transitive Theseus
    # dependencies must not force an earlier load of a later local duplicate.
    todo=[]
    sdk=seen-set(p.order)
    positions={m:i for i,m in enumerate(p.order)}
    for m in p.order:
        todo.extend((m,n) for n in p.imports[m] if n in sdk)
    handled=set()
    while todo:
        owner,n=todo.pop()
        if (owner,n) in handled:
            continue
        handled.add((owner,n))
        for x in sdk_header(n):
            if x in sdk:
                todo.append((owner,x))
            elif x in positions and positions[x]>=positions[owner]:
                raise ValueError("early SDK import "+owner+" via "+n+" -> "+x)
    need(set(p.order)<=seen,"unreachable scheduled module")
    return seen-set(p.order)


def endpoint(b,idx,a,p,sdk,book):
    need(p.targets==["AppProof"],"public root")
    r=b.route(p.s["case"],p.s["arm"])
    expected={
        "award":("Theseus.Library.Tutorial.program",42,39),
        "erase":("InvokeCases.erase",17,18),
        "reverse":("Theseus.Library.IntList.program",42,41),
        "queue":("Theseus.Library.Queue.clientA",0,1),
        "growth":("Theseus.Library.Mini.program",42,1),
        "unique":("Theseus.Library.Unique.programB",20,10),
        "tree":("Theseus.Tests.TreeInput.program",3,4),
        "failed-body":("Theseus.Library.Recovery.body",24,25),
        "search":("Theseus.Library.Search.pointer",1,2),
        "fifo":("Theseus.Library.Concurrent.program",[0,1],2),
        "combined":("Pair.clientAB",7,8),
    }
    need((r.program,r.result,r.bad)==expected[p.s["case"]],"public endpoint")
    text=p.inputs["AppProof.lean"].decode()
    need(set(imports(text.encode()))==set([*r.imports,"tests.framework.KernelDeps","Theseus.Logic.Normal"]),
         "endpoint header")
    names={}
    for f,data in p.inputs.items():
        if f!="AppProof.lean":
            names.update({n:f for n in idx.declarations(data.decode())})
    for m in ("Theseus.Framework.FailedScope","Theseus.Library.Concurrent.FifoWitness"):
        if m in sdk:
            names.update({n:rel(m) for n in idx.declarations(Path(rel(m)).read_text())})
    for f,n,_,_,_ in a.native["existing"]:
        if f[:-5].replace("/",".") in sdk:
            need(re.search("^def "+re.escape(n)+" : Theseus.Program :=",Path(f).read_text(),re.M),"program name")
            names[n]=f
    names.update({u[1]:rel(m) for m,u in p.trans.items()})
    if r.caller.startswith("InvokeCases.") and r.caller!="InvokeCases.Public.erased":
        case=r.caller.split(".")[1]
        code="\n".join(data.decode() for data in p.inputs.values())
        prog=r.program if r.program.startswith("Pair.") else r.program.split(".")[-1]
        row=next(y for y in book if y["id"]==p.s["case"])
        evidence={e.partition("#")[2] for items in row["evidence"].values() for e in items}
        need(row["job"]["name"]==case and {r.proof,r.witness,r.caller}<=evidence,"publication roles")
        if case=="CombinedAB":
            need("``Install.specAB" in code and
                 "``InvokeCases.CombinedAB.installed,``Combined.Install.specAB]" in text and
                 "`Combined.Native.clientAB" in text and "`Combined.Install.verifiedAB" in text and
                 not re.search(r"(?<!`)`Combined\.Install\.specAB",text),"shared provider")
            # The application manifest omits this intermediate. Bind its actual installation.
            need(r.provider=="InvokeCases.CombinedAB.installed" and
                 "cpp_install CombinedAB consumer (Pair.clientAB, 7)" in code,"installed provider")
        else:
            need(r.provider in evidence,"body position")
        need(len(re.findall("^cpp_invoke "+case+" ",code,re.M))==1 and
             len(re.findall(r"^#cpp_result "+case+r" \([^,]+,"+re.escape(prog)+","+str(r.result)+",",code,re.M))==1,
             "missing invocation audit "+case)
        for n in (r.caller,r.provider):
            need("#cpp_expect "+n.split(".",1)[1]+" :" in code,"generated role")
            names[n]="cpp_invoke"
        for n in (r.witness,r.proof):
            need("#cpp_expect $"+n.split(".")[-1]+" :" in code,"generated result")
            names[n]="#cpp_result"
    needed=[r.program,r.provider,r.caller]
    if r.proof!="Theseus.Applications.Recovery.bodyFailure.main":
        needed.append(r.proof.split()[0])
    if r.witness:
        needed.append(r.witness.split()[0])
        need(r.program+" (· = "+str(r.result)+")" in text and
             r.program+" (· = "+str(r.bad)+")" in text and r.witness in text,"endpoint judgment")
    else:
        needed+=["Theseus.Library.Concurrent.FIFO.Witness."+x for x in ("zero","one")]
        need("observed (.normal 0) ∧ observed (.normal 1)" in text and "¬ observed (.normal 2)" in text,
             "FIFO outcomes")
    for n in needed:
        need(n in names,"unresolved declaration "+n)
    for n in (r.caller,r.provider):
        need(not names[n].startswith("Theseus/") or names[n] in p.inputs or
             n=="Theseus.Framework.Failure.Verified.main","unpriced primary "+n)
    need(r.proof in text and "[``"+r.caller+",``"+r.provider in text and
         "env [``"+r.caller+"] [``"+r.provider+"," in text,"missing edge")
    need(re.findall(r"^#print axioms (\w+)$",text,re.M)==["proved","safe","reach","result","wrong"],
         "missing audit")
    return {n:names[n] for n in needed}

def schedule(b,a,p,folder,j,commands):
    work=folder/"work"
    need(len(p.order)==len(set(p.order)) and set(p.prices)==set(p.order)-set(p.trans),"module roster")
    expected=[]
    def stage(name,argv,product=None):
        expected.append(dict(name=name,argv=list(map(str,["/usr/bin/time","-f","%M","-o",
             folder/"logs"/(name+".rss"),*argv])),env=j["env"],cwd=str(ROOT),seconds=240,artifact=product))
    for i,m in enumerate(p.order):
        if m in p.trans:
            u=p.trans[m]
            if m=="Moved":
                need(u==["Moved.lean","Theseus.Tests.Diagnostics.shifted",
                    ["tests/framework/diagnostics/moved.hpp"],["--library","--declarations"],None],"moved label")
            else:
                need(u in a.native["units"] and Path(u[0]).stem==m and not u[0].startswith("propagation/"),
                     "native label")
            cli=[ROOT/".lake/build/bin/theseus","import",u[2][0],work/rel(m),"--name",u[1],*u[3]]
            stage("write-"+m,cli+["--write"],rel(m))
            stage("read-"+m,cli,rel(m))
        else:
            deps=imports(p.inputs[rel(m)])
            need(deps==p.imports[m] and not set(deps).intersection(p.order[i:]),"dependency order")
            need(all(n in p.order or n.split(".")[0] in ("Theseus","Lean","Std","Init","Iris","Batteries","Qq")
                     for n in deps),"unpriced test import")
        obj=rel(m,".olean")
        stage("compile-"+m,[b.LEAN,"-j1","-R",work,"-o",work/obj,work/rel(m)],obj)
    for m in p.targets:
        stage("closure-"+m,[b.LEAN,"-j1","--run",ROOT/"scripts/ReplayInventory.lean","--closure",m])
    support=[m for m in p.order if m not in p.targets]
    if support:
        stage("support",[b.KERNEL,"-v",*support])
    need(j["argv"]==[str(b.KERNEL),"-v",*p.targets],"anchor")
    stage("kernel",j["argv"])
    need(commands==expected,"schedule")


def charges(b,a,p,steps):
    tokens=Counter()
    classes={}
    for m,t in p.prices.items():
        data=p.inputs[rel(m)]
        source=t["path"]
        if not source.startswith("derived/"):
            need(data==Path(source).read_bytes(),"changed module")
        need(t["sha256"]==sha(data) and t["bytes"]==len(data),"source digest")
        lines=a.meter.strip_comments(data.decode(),".lean").split("\n")
        costs=[len(a.meter.WORD.findall(x)) for x in lines]
        amounts=Counter()
        if source in a.spans:
            for lo,hi,category,owners,_ in a.spans[source]["rows"]:
                amounts[category if p.s["case"] in owners else "other-task"]+=sum(costs[lo-1:hi])
        else:
            amounts["unassigned"]=sum(costs)
        need(t["tokens"]==sum(costs) and dict(amounts)==t["byCategory"],"token ledger")
        tokens.update(amounts)
        classes[m]=t["role"]
    # Distinct sentinel values for omitted or repeated stages. No assumed translation prices.
    prices=deepcopy(p.prices)
    for m in p.trans:
        prices[m]=dict(byCategory={},role="translated")
        classes[m]="translated"
    synthetic={}
    expected=Counter()
    for i,step in enumerate(steps):
        name=step["name"]
        part,_,m=name.partition("-")
        synthetic[name]=dict(elapsedNs=1<<i,peakKiB=i+1)
        expected[classes[m] if part=="compile" else part]+=1<<i
    sentinel=sum(expected.values())+31
    total=b.price(prices,synthetic,sentinel)
    need(total["tokens"]==sum(tokens.values()) and total["byCategory"]==dict(tokens) and
         total["stageNs"]==dict(expected) and total["outsideStagesNs"]==31 and
         total["peakKiB"]==len(steps) and total["chargedNs"]==sentinel,"charge reconciliation")
    return dict(tokens)


def inspect(controls, targets=False):
    b,src,root,slots,rows,jobs,a=observe()
    idx=module("public_index",V/"applications/check.py")
    book=json.loads((V/"applications/applications.json").read_text())["rows"]
    identity(slots,rows,jobs,root)
    cov=sys.modules["b1_coverage"]
    need(len({cov.key([j["revision"],j["argv"],j["env"]]) for j in jobs})==44,"aliased command")
    for s,j in zip(rows,jobs,strict=True):
        need(j["policy"]==cov.key([dict(lane=s["lane"],revision=src["commit"],policy=cov.key(s))])
              and cov.label(j["output"]) and all(map(cov.command_arg,j["argv"])),"job policy")
    projected={j["keys"][0]:dict(kind="driver",ordinal=0,wave=i+1,command=cov.key(j),output=j["output"])
               for i,j in enumerate(jobs)}
    b.routes(slots,jobs,projected)
    distinct={}
    results=[]
    rejected=[]
    all_sdk=set()
    def deny(msg,f):
        if not controls:
            return
        try:
            f()
        except ValueError as e:
            need(str(e)==msg,"unexpected rejection "+str(e))
            rejected.append(msg)
        else:
            raise AssertionError("accepted "+msg)
    deny("matrix alignment",lambda:identity(slots,rows,list(reversed(jobs)),root))
    bad=deepcopy(projected)
    bad[jobs[23]["keys"][0]]["wave"]=23
    deny("diagnostic ordering",lambda:b.routes(slots,jobs,bad))
    for j,s in zip(jobs,rows,strict=True):
        p=b.build_plan(src,s,a)
        folder=root/j["output"]
        commands=list(b.specs(folder,j,p))
        sdk=project(p)
        all_sdk.update(sdk)
        checks=endpoint(b,idx,a,p,sdk,book) if s["row"]=="public" else diagnosis(a,p)
        schedule(b,a,p,folder,j,commands)
        known=charges(b,a,p,commands)
        distinct.update({(c["path"],c["sha256"]):c["tokens"] for c in p.prices.values()})
        results.append(dict(case=s["case"],arm=s["arm"],modules=len(p.order),
                    commands=len(commands),native=list(p.trans),sdkImports=len(sdk),
                    knownTokens=sum(known.values()),categories=known,checks=checks))
        if targets:
            results[-1]["targets"]=[dict(module=m,text=p.inputs[rel(m)].decode(),
                                        sha256=b.digest(p.inputs[rel(m)])) for m in p.targets]
        if s["case"]=="award" and s["arm"]=="explicit":
            q=deepcopy(p)
            q.inputs["AppProof.lean"]=q.inputs["AppProof.lean"].replace(b"awardCaller",b"bad")
            deny("missing edge",lambda:endpoint(b,idx,a,q,sdk,book))
            deny("schedule",lambda:schedule(b,a,p,folder,j,commands[:-2]+commands[-1:]))
            q=deepcopy(p)
            q.prices["AppProof"]["tokens"]-=1
            deny("token ledger",lambda:charges(b,a,q,commands))
        if s["case"]=="combined" and s["arm"]=="opt-in":
            q=deepcopy(p)
            f="AppProof.lean"
            q.inputs[f]=q.inputs[f].replace(b"`Combined.Native.clientAB",b"`Combined.Install.specAB")
            deny("shared provider",lambda:endpoint(b,idx,a,q,sdk,book))
        if s["case"]=="award" and s["arm"]=="repair":
            q=deepcopy(p)
            f="DiagnosticAudit.lean"
            q.inputs[f]=q.inputs[f].replace(b"\n",b"",1)
            deny("observer drift",lambda:diagnosis(a,q))
            q=deepcopy(p)
            f="AwardSite.lean"
            q.inputs[f]=q.inputs[f].replace(b"cpp_apply_vc",b" "*12)
            deny("diagnostic line",lambda:diagnosis(a,q))
            q=deepcopy(p)
            q.trans["Moved"][1]="Other.program"
            deny("moved label",lambda:schedule(b,a,q,folder,j,commands))
        if s["case"]=="award" and s["arm"]=="blinded":
            q=deepcopy(p)
            q.order.append("DiagnosticAudit")
            deny("parent in blind",lambda:diagnosis(a,q))
    return dict(mode="source projection only",controls=rejected,slots=len(results),
        sdk=sorted(all_sdk),distinctKnownTokens=sum(distinct.values()),totals={k:sum(x[k] for x in results)
         for k in ["modules","commands","knownTokens"]},translations=sum(len(x["native"]) for x in results),
         jobs=results)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls",action="store_true",help="also check negative mutations in memory")
    parser.add_argument("--targets",action="store_true",help="include the projected Lean source for each target")
    args=parser.parse_args()
    print(json.dumps(inspect(args.controls,args.targets),indent=2))
