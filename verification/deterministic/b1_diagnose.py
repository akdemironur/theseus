"""Four indivisible Phase 1 inspector traces. No launch or acceptance authority."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import os
import re
import sys
from time import monotonic_ns
from types import SimpleNamespace as NS

import b1_apps as base
import b1_coverage as coverage
from b1_apps import ROOT, V, T, KERNEL, get, same, need, encode, digest, key, file, direct, parse

SELF = V/"b1_diagnose.py"
SCHEMA = "theseus.b1-diagnose/1"
CASES = ("award", "erase", "owner-gate", "list-gate")
ARMS = ("report", "replay", "continue")
CONTROLS = ["selection:ambiguous-site", "proof:missing-fact", "search:exhausted",
            "search:unsupported", "replay:stale-label", "replay:sibling-assignment",
            "replay:dropped-choice"]
GUARDS = dict(zip(CASES[2:], ("Move", "Pop")))
AWARD = "tests.framework.Inspect"
SUITE = "Theseus.Tests.Inspect."
ERASE = "Theseus.Tests.InspectErase."
KDEPS = "tests.framework.KernelDeps"
SUPPORT = ["tests.framework.diagnostics.Probe", "tests.framework.diagnostics.Site"]
NATIVE = {
    "erase": ("Program", "Erase.program", "tests/framework/erase.cpp", None),
    "owner-gate": ("Program", "Campaign.program", "tests/framework/guarded_move.cpp",
                   "examples/library/unique_int.hpp"),
    "list-gate": ("GuardPopInput", "GuardPop.program", "tests/framework/guarded_pop.cpp",
                  "examples/library/int_list.hpp"),
}
LAKE = (".lake","lean-toolchain","lakefile.toml","lake-manifest.json")
METER = "scripts/framework_measure.py"
SOURCE = {
    **{m:Path(file(m)) for m in (AWARD,KDEPS,*SUPPORT)},
    **{m:T/"planner"/file(m) for m in ("InspectErase","InspectEraseCaller","InspectEraseAudit",
                                       "GuardMove","GuardPop","GuardLink")},
    **{m:T/"plan"/file(m) for m in ("InspectGuard","InspectGuardMove","InspectGuardPop","InspectGuardAudit")},
    "ConditionsLoop": T/"ConditionsLoop.lean",
}
PIN = "b6c4d541059028129cef0336999a65db4c1fb4f203ae616bf146bfa370c69982"


def identity(src):
    # Pin every cut, controls, and printed diagnostic format independently of the output.
    paths = [*SOURCE.values(), METER, "Theseus/Framework/Inspect.lean", "Theseus/Framework/Occurrence.lean",
             "Theseus/Framework/Obligations.lean", "examples/library/award.hpp", "Theseus/Library/Tutorial/Library.lean",
             "Theseus/Frontend/Import.lean", "Theseus/Framework/SpatialPlan.lean", "Theseus/Framework/VCMode.lean",
             "Theseus/Framework/RangeClientMode.lean","Theseus/Framework/Automatic/Mode.lean",
             *[p for _,_,f,h in NATIVE.values() for p in (f,h) if p]]
    return key({str(p):digest(get(src,p)) for p in paths})


def roster(src):
    same(identity(src),PIN,"inspector source policy")
    for f in (SELF,base.SELF,V/"b1_coverage.py",V/"b1_order.py",V/"matrix/plan.json",base.INSPECT,*LAKE[1:]):
        get(src,f)
    same(get(src,"lean-toolchain").decode().strip(),base.TOOL,"toolchain")
    need(Path(base.__file__).resolve()==ROOT/base.SELF and Path(__file__).resolve()==ROOT/SELF and
         Path(coverage.__file__).resolve()==ROOT/V/"b1_coverage.py",
         "adapter origin")


def rows(slots):
    cut={k:s for k,s in slots.items() if s["row"]=="diagnose"}
    keys=[]
    for case in CASES:
        for i,arm in enumerate(ARMS):
            ident=dict(row="diagnose",case=case,arm=arm,order=i,trial=1,size=None,history=None,
                       edit=None,protocol="single",output="first")
            h=key(ident)
            keys.append("slot/"+h)
            s=cut[keys[-1]]
            same({k:s[k] for k in ident},ident,"diagnose identity")
            same([s["slot"],s["input"],s["lane"],s["condition"],s["controls"],s["replay"]],
                 [h,"interactive","independent",None,CONTROLS,["residual","parent"]],"diagnose policy")
    same(list(cut),keys,"diagnose order")
    return [keys[i:i+3] for i in range(0,len(keys),3)]


def names(case):
    if case=="award":
        return [AWARD]
    if case=="erase":
        return ["InspectErase","InspectEraseCaller","InspectEraseAudit"]
    return ["InspectGuard"+GUARDS[case],"InspectGuardAudit"]


def jobs(root,src,slots):
    need(sys.flags.isolated and sys.dont_write_bytecode and root.is_absolute() and root.is_dir()
         and root.resolve(strict=True)==root and not root.is_relative_to(ROOT)
         and not re.search(r"[\s:\\{}]",str(root)), "source root and python3 -IB")
    roster(src)
    out=[]
    for case,keys in zip(CASES,rows(slots),strict=True):
        policy=key([dict(revision=src["commit"],lane="independent",policy=key(slots[k])) for k in keys])
        output="diagnose-"+case
        out.append(dict(output=output,keys=keys,revision=src["commit"],lane="independent",
            condition=None,policy=policy,env=base.env(root/output/"work"),
            argv=[str(KERNEL),"-v",*names(case)]))
    return out


def routes(commands,reviewed):
    last=0
    for job in commands:
        wave=reviewed[job["keys"][0]]["wave"]
        need(type(wave) is int and wave>last,"diagnostic barrier")
        for i,k in enumerate(job["keys"]):
            r=reviewed[k]
            same([r[t] for t in ("kind","ordinal","wave","output","command")],
                 ["driver",i,wave,job["output"],key(job)],"trace owner")
        last=wave


def approved(release,snapshot,plan,review,pin,root):
    final=dict(coverage.check(release,snapshot,plan,review,pin)["final"])
    lock=coverage.read(review,pin)
    src=coverage.read(snapshot,lock["snapshot"])["source"]
    _,matrix,panel=coverage.policies()
    slots,_=coverage.inventory(matrix,panel,lock["decisions"])
    commands=jobs(root,src,slots)
    routes(commands,final)
    return src,slots,commands


def projection(src,role):
    """Keep the pinned audit's direct counts, reference types and closure checks for one role."""
    move=role=="Move"
    tag="Guard"+role
    ref=get(src,SOURCE["GuardLink"]).decode().splitlines(True)
    link="import "+tag+"\n"+ref[1 if move else 2]+ref[5]+''.join(ref[7:15] if move else ref[27:34])
    link+="end "+tag+"\n"
    lines=get(src,SOURCE["InspectGuardAudit"]).decode().splitlines(True)
    skip=({2,14,15,20,21,24,26,78,86,87,88} if move else {1,11,12,17,18,23,25,77,83,84,85})
    parts=lines[79].removeprefix("      ").removesuffix("] do\n").split("),(")
    lines[79]="      "+(parts[0]+")" if move else "("+parts[1])+"] do\n"
    # Removed sibling names still belong to the exclusion set. Quote as literal names.
    lines[58]=("    ``Move.omitReceiver,`InspectGuard.Pop.omitCell,``Applications.Owning.get,"
               "`Theseus.Applications.Lists.pop,\n" if move else
               "    `InspectGuard.Move.omitReceiver,``Pop.omitCell,`Theseus.Applications.Owning.get,"
               "``Applications.Lists.pop,\n")
    audit="".join(line if n not in skip else "\n" for n,line in enumerate(lines,1))
    return {"GuardLink":link.encode(), "InspectGuardAudit":audit.encode()}


def plan(src,case):
    spec=spec_from_file_location("_diagnose_meter",ROOT/METER)
    meter=module_from_spec(spec)
    spec.loader.exec_module(meter)
    a=NS(meter=meter,spans={})
    targets=names(case)
    cuts={}
    order=[]
    trans={}
    inputs={}
    prices={}
    if case in NATIVE:
        module,decl,path,header=NATIVE[case]
        flags=["--link",header,"--declarations"] if header else []
        files=["case.cpp",header] if header else [path]
        trans[module]=[file(module),decl,files,flags,None]
        if header:
            inputs["fixture/case.cpp"]=get(src,path)
            inputs["fixture/"+header]=get(src,header)
        order.append(module)
    if case in GUARDS:
        role=GUARDS[case]
        cuts=projection(src,role)
        order.extend([KDEPS,*SUPPORT,"Guard"+role,"InspectGuard",targets[0],"GuardLink",targets[1]])
    elif case=="erase":
        order.extend([KDEPS,"InspectErase","InspectEraseCaller","ConditionsLoop","InspectEraseAudit"])
    else:
        order.extend(targets)
    for i,m in enumerate(order):
        if m in trans:
            continue
        data=cuts[m] if m in cuts else get(src,SOURCE[m])
        deps=re.findall(r"^import ([\w.]+)\s*$",data.decode(),re.M)
        need(deps and all(n in order[:i] or n.split(".")[0] in ("Theseus","Lean","Std","Init","Iris")
                          for n in deps),"open module order "+m)
        inputs[file(m)]=data
        path="derived/"+file(m) if m in cuts else str(SOURCE[m])
        role="audit" if m.endswith("Audit") else "parent" if m in targets else "support"
        prices[m]=base.priced(a,path,data,role,case)
    return NS(case=case,order=order,targets=targets,trans=trans,inputs=inputs,prices=prices,a=a)


def steps(folder,job,p):
    for st in base.specs(folder,job,p):
        if st["name"].startswith(("write-","read-")) and p.case in GUARDS:
            st["cwd"]=str(folder/"work/fixture")
        if st["name"].startswith("compile-"):
            st["argv"].insert(st["argv"].index("-R"),"-DElab.async=false")
        yield st

# A path here is a tuple of one-digit child indices. A failed trial has a
# diagnostic instead of a proof. Successful probes leave the frontier intact.
SUB="assigned another metavariable"
DROP="missing or foreign child"
FUEL="resource alternative limit 0"
NEED="cannot extract"
RULE="no matching operation rule"
STORE="expected Effects.statement"
ASSUME="assumption"
MISMATCH=("mismatch","failed","not definitionally equal")
AWARD_STEPS={
    "award":[("",ASSUME),("",1)],
    "both":[("",2),("0",0),("1",0)],
    "branch":[("",3),("1","mismatch"),("2",0),("0",0)],
    "dropped":[("",DROP)], "sibling":[("0",SUB)],
    "short":[("",MISMATCH),("",0)], "taken":[("","mismatch"),("",1),("0",0)],
    "unsupported":[("",STORE)],
}


def expected(case):
    if case=="award":
        return [(SUITE+n,s) for n,s in AWARD_STEPS.items()]
    if case=="erase":
        return [(ERASE+"clearAll",[
              ("",STORE),("",1),("0",1),("00",MISMATCH),("00",DROP),("00",7),
              ("000",SUB),("000","mismatch"),("002",0),("002",0),("000",0),("001",0),
              ("003",0),("004",None),("005",2),("0050",ASSUME),("0050",0),("0051",5),("00514",0)]),
            (ERASE+"caller",[("","missing range contract"),("","ambiguous range contract"),("",11)]),
            (ERASE+"middle",[("",FUEL),("",0)])]
    pop=case=="list-gate"
    script=[("",3 if pop else 2),("0",MISMATCH),("0",1),("1",1)]
    if pop:
        script.append(("2",1))
    script.extend([("10",SUB),("10","mismatch"),("10",1),("100",RULE),("100",1),
                   ("1000",DROP),("1000",2),("10000",NEED)])
    if pop:
        script.append(("10000",FUEL))
    script.extend([("10001",0),("10000",0),("20" if pop else "00",0),("00","expected an operation")])
    return [("InspectGuard."+GUARDS[case]+".client",script)]


def source_actions(data):
    # Only these frozen tactic blocks. Ignore the intentionally stale block
    # under fail_if_success, which aborts before its logInfo is reached.
    blocks=re.findall(r"^  (?:· )?cpp_inspect\n((?:^    .+\n)+)",data.decode(),re.M)
    return [[(path.replace(",",""),kind=="probe") for kind,path in
             re.findall(r"^ +\| cpp_(probe|replay)_at \[([0-9,]*)\] =>",b,re.M)] for b in blocks]


def actions(p):
    actual=[x for m in p.targets if not m.endswith("Audit")
            for x in source_actions(p.inputs[file(m)])]
    scripts=expected(p.case)
    for (name,order),observed in zip(scripts,actual,strict=True):
        same([path for path,_ in observed],[path for path,_ in order],"actions "+name)
    return scripts,actual


def render(name,path):
    return "v1/"+"".join("s"+str(len(n.encode()))+":"+n for n in name.split("."))+"/"+'.'.join(map(str,path))


def fields(obj,names):
    need(type(obj) is dict and sorted(obj)==sorted(names.split()),"schema fields")


def frontier(root,script,actions,event):
    fields(event,"schema trials remaining firstFailure")
    need(type(event["schema"]) is int and event["schema"]==2 and
         type(event["trials"]) is list and type(event["remaining"]) is list,"trace schema")
    initial=[(0,),(1,)] if root==SUITE+"sibling" else [()]
    pending=initial[:]
    frozen={}
    failures=[]
    def visit(g,path):
        fields(g,"parent declaration details occurrence path label phase rule resources first last locals target expanded")
        need(path in pending and g["occurrence"]==render(root,path),"unbound occurrence")
        same(g["path"],list(path),"path identity")
        same(g["parent"],None if path in initial else render(root,path[:-1]),"parent edge")
        need(all(isinstance(g[k],str) for k in "label phase rule resources first last target expanded".split())
             and g["target"] and g["expanded"] and g["phase"] and isinstance(g["details"],dict)
             and g["details"].get("role"),"empty obligation")
        if g["declaration"] is not None:
            fields(g["declaration"],"program key evidence")
            need(all(g["declaration"].values()),"empty selection")
        i=-1
        need(type(g["locals"]) is list and g["locals"],"telescope")
        for d in g["locals"]:
            fields(d,"name index type binder kind value")
            need(type(d["index"]) is int and i<d["index"] and d["binder"] and d["type"] and d["kind"],
                 "local context")
            i=d["index"]
        same(g,frozen.setdefault(path,g),"changed unresolved goal")
    for i,((raw,outcome),(at,probe),t) in enumerate(zip(script,actions,event["trials"],strict=True)):
        fields(t,"before alternative committed proof failure")
        path=tuple(map(int,raw))
        visit(t["before"],path)
        need(at==raw and t["alternative"] is probe,"tactic selection")
        if type(outcome) in (str,tuple):
            allowed=(outcome,) if type(outcome) is str else outcome
            need(t["proof"] is None and t["committed"] is False and type(t["failure"]) is str and
                 any(s.lower() in t["failure"].lower() for s in allowed),"failure class")
            failures.append(i)
            continue
        need(t["failure"] is None and t["committed"] is (not probe),"unexpected commit")
        z=t["proof"]
        fields(z,"head constants requiredChildren")
        need(isinstance(z["constants"],list) and all(type(n) is str and n for n in z["constants"])
             and not {"sorryAx","Lean.ofReduceBool"}.intersection(z["constants"]),"proof constants")
        need(len(z["constants"])==len(set(z["constants"])) and
             (z["head"] is None or z["head"] in z["constants"]),"unaccounted proof head")
        # cpp_vc_run in the guard may leave arithmetic goals. Every one must
        # occur in the final residual list under this path.
        count=len(z["requiredChildren"]) if outcome is None else outcome
        need(0<=count<=32,"arity")
        children=[path+(j,) for j in range(count)]
        same(z["requiredChildren"],[render(root,c) for c in children],"required children")
        if not probe:
            k=pending.index(path)
            pending[k:k+1]=children
    same(event["firstFailure"],failures[0] if failures else None,"first failure")
    for path,g in zip(pending,event["remaining"],strict=True):
        visit(g,path)
    return dict(root=root,events=len(script),failures=failures,pending=[list(t) for t in pending],
                sha256=key(event))


def anchors(case,events):
    primary=events[0]
    trials=primary["trials"]
    if case=="award":
        body,=primary["remaining"]
        need(trials[1]["proof"]["head"]=="Theseus.Framework.Definition.refSpec" and
             body["declaration"]["key"]=='"_Z5awardRi"' and "Definition.link" in body["declaration"]["evidence"]
             and body["details"]["role"]=="reference body","award binding")
        same([body["first"],body["last"]],["examples/library/award.hpp:4:3","examples/library/award.hpp:4:19"],
             "award source")
        left,right=events[4]["remaining"]
        need(left["target"]==right["target"] and left["label"]==right["label"]=="equal","equal siblings")
        need(events[2]["remaining"][0]["label"]=="branch.positive","positive branch")
        for e,n in zip(events[5:7],("short","more"),strict=True):
            t=e["trials"][1]
            info=t["before"]["details"]
            need(t["proof"]["head"]=="Theseus.Framework.Automatic.Right."+n and
                 info["role"]=="short circuit" and ("nat_lit 0" in info["charge"] if n=="short" else
                 info["charge"]=="d"),"guard rule or charge")
        return 0,1,body["first"]
    if case=="erase":
        bound=trials[15]["before"]
        same([bound["first"],bound["last"]],["tests/framework/erase.cpp:4:9","tests/framework/erase.cpp:4:23"],
             "store span")
        need(bound["declaration"]["key"]=='"_Z9clear_allPii"' and
             any(d["name"]=="bound" for d in bound["locals"]),"bound evidence")
        x,y=trials[6]["before"],trials[8]["before"]
        need(x["label"]==y["label"]=="loop.check" and x["target"]!=y["target"] and x["phase"]!=y["phase"],
             "two distinct same-label goals")
        for t in events[1]["trials"][:2]:
            need("tests/framework/erase.cpp:10:5" in t["failure"],"erase contract location")
        return 15,16,bound["first"]
    pop=case=="list-gate"
    locations=[("8:20","atFirst"),("9:22","atInner"),("9:47","atOuter")] if pop else [
               ("5:29","atFirst"),("6:29","atSecond")]
    for i,(site,binder) in enumerate(locations):
        seen=[t["before"] for t in trials if t["before"]["path"]==[i,0]]
        seen.extend(g for g in primary["remaining"] if g["path"]==[i,0])
        need(seen and all(g["label"]=="guard.right" and g["first"]=="case.cpp:"+site and
            g["details"]["role"]=="short circuit" and all(g["details"].get(v) for v in
            ("charge","before","after","program")) and any(d["name"]==binder for d in g["locals"])
            for g in seen),"guarded site")
    return (12,15,"case.cpp:9:22") if pop else (11,13,"case.cpp:6:29")


def controls(case):
    # Per-case evidence is narrower than the union of the row controls.
    # A guarded label alone does not witness ambiguous resource lookup.
    common={1,3,5,6}
    extra={"award":{4}, "erase":{0,2,4}, "owner-gate":set(), "list-gate":{0,2,4}}[case]
    return [CONTROLS[i] for i in sorted(common|extra)]


def claims(p,events):
    scripts,observed=actions(p)
    tracks=[frontier(name,steps,acts,e) for (name,steps),acts,e in zip(scripts,observed,events,strict=True)]
    f,r,site=anchors(p.case,events)
    trials=events[0]["trials"]
    old,new=trials[f],trials[r]
    same(old["before"],new["before"],"crossed telescope")
    need(old["failure"] and not old["committed"] and new["committed"],"failed replay")
    return dict(tracks=tracks,report=dict(trial=f,site=site,before=key(old["before"]),reason=old["failure"]),
         replay=dict(trial=r,before=key(new["before"]),proof=new["proof"]),
         continuation=dict(frontier=tracks[0]["pending"],root=tracks[0]["root"],replay=p.targets))


def transcript(p,outputs):
    events=[]
    reports={}
    for m in p.targets:
        ns=("Theseus.Tests.InspectErase." if p.case=="erase" else
            "InspectGuard." if m=="InspectGuardAudit" else
            "InspectGuard."+GUARDS[p.case]+"." if p.case in GUARDS else "")
        expected=[ns+n for n in re.findall(r"^#print axioms (\S+)",p.inputs[file(m)].decode(),re.M)]
        before=len(events)
        lines=iter(outputs[m].decode().splitlines())
        details=[]
        names=[]
        for line in lines:
            if line.startswith("{"):
                need(not m.endswith("Audit"),"event outside proof")
                events.append(parse(line))
            elif line.startswith("'"):
                name,sep,body=line[1:].partition("' ")
                need(sep and name not in reports,"duplicate axiom report")
                used=[]
                if body!="does not depend on any axioms":
                    while not body.endswith("]"):
                        rest=next(lines,"")
                        need(rest.startswith(" "),"incomplete axioms")
                        body+=rest
                    need(re.fullmatch(r"depends on axioms: \[[\w., ]+\]",body),"axiom syntax")
                    used=[x.strip() for x in body.split("[")[1][:-1].split(",")]
                    need(len(set(used))==len(used) and set(used)<=base.AXIOMS,"axiom list")
                reports[name]=used
                names.append(name)
            elif line.strip():
                details.append(line)
        amount={AWARD:8,"InspectErase":1,"InspectEraseCaller":2,"InspectGuardMove":1,"InspectGuardPop":1}
        same(len(events)-before,amount.get(m,0),"event origin "+m)
        same(names,expected,"missing axiom report "+m)
        if m=="InspectEraseAudit":
            same(details,["Erase.clearAll, inspected clearAll and caller contract match",
                          "checked producer, open consumer, framed application and installed proof dependencies"],
                 "erase audit")
        elif m=="InspectGuardAudit":
            role=GUARDS[p.case]
            prefix="InspectGuard."+role
            counts=[1,1,2,2,3,1] if role=="Move" else [2,1,3,3,1,2]
            operation="GuardMove.observeGet" if role=="Move" else "GuardPop.consume"
            heads=["Theseus.Framework.Automatic.Right.short","Theseus.Framework.Automatic.Right.more",
                   "InspectGuard.selected","InspectGuard.resolve",operation,"Theseus.Framework.Take.restore"]
            checks=[f"{prefix}.client uses {h} {n} times" for h,n in zip(heads,counts,strict=True)]
            checks.extend(f"matched {prefix}.{s} with Guard{role}.{s}" for s in ("client","complete","verified"))
            same(details,checks,"guard audit")
        else:
            need(not details,"unexpected trace output "+m)
    return dict(axioms=reports,**claims(p,events))


def native(src,p,folder,step,record,prev,hi):
    name=step["name"]
    m=name.split("-",1)[1]
    start,end=record["startNs"],record["endNs"]
    need(type(start) is type(end) is int and prev<=start<end<=hi and end-start<=240*10**9,
         "native clock")
    same(record,base.capture(folder,step,start,end,0),"native capture")
    out,err,rss=[direct(folder/"logs"/(name+"."+s)).read_bytes() for s in ("stdout","stderr","rss")]
    need(not err and re.fullmatch(rb"[1-9][0-9]*\n",rss),"native status")
    _,decl,path,header=NATIVE[p.case]
    dest=folder/"work"/file(m)
    label="case.cpp" if header else path
    same(out.decode(),f"Checked {label} as {decl} in {dest}\n","native acknowledgment")
    data=direct(dest).read_bytes()
    labels=re.findall(rb"^-- (\S+) SHA256 ([a-f0-9]{64})$",data[:4096],re.M)
    if header:
        need(labels and labels.pop(0)[0]==b"Declarations","missing declaration digest")
        wanted=[(label,digest(get(src,path))),(header,digest(get(src,header)))]
    else:
        wanted=[("Source",digest(get(src,path)))]
        # These are the public propagation/Program.lean bytes, distinct from
        # the two other translations of this same C++ file.
        same(digest(data),"2f75cd0745583178615206c0bfbfe7df55fb24baabe67417f37f605e838c0886","erase module")
    same([(f.decode(),h.decode()) for f,h in labels],wanted,"native labels")
    decls=re.findall(r"^def (\S+) :",data.decode(),re.M)
    same(decls,[decl]+([decl+"_declarations"] if header else []),"generated names")
    return dict(elapsedNs=end-start,peakKiB=int(rss),
                generated=base.priced(p.a,"native/"+p.case+"/"+file(m),data,"generated",p.case))


def links(folder,p):
    if p.case not in GUARDS:
        return {}
    # As in guarded.md, the importer checks the fresh term via lake env lean.
    # Only these project references are allowed. All observed proofs are fresh local files.
    return {folder/"work/fixture"/name:ROOT/name for name in LAKE}


def inventory(folder,p,expected):
    need(folder.resolve(strict=True)==folder,"indirect directory")
    pending=links(folder,p)
    seen=set()
    for f in folder.rglob("*"):
        if f in pending:
            dst=pending.pop(f)
            need(f.is_symlink() and f.readlink()==dst and f.resolve(strict=True)==dst,"project reference")
        else:
            need(not f.is_symlink(),"unapproved link")
            if not f.is_dir():
                direct(f)
                seen.add(str(f.relative_to(folder)))
    need(not pending and seen==expected,"product inventory")


def review(src,prepared,folder,job,p,records,lo,hi):
    need(type(lo) is type(hi) is int and 0<lo<hi,"trace clock")
    files={"work/"+f for f in p.inputs}
    for f,data in p.inputs.items():
        need(direct(folder/"work"/f).read_bytes()==data,"changed fixture "+f)
    previous=lo
    prices=dict(p.prices)
    metrics={}
    outputs={}
    # The application reader's compile branch has extra endpoint reporters.
    # Reuse only the generic compilation and object check. Parse this row separately.
    plain=NS(order=p.order,targets=[])
    for step,raw in zip(steps(folder,job,p),records,strict=True):
        name=step["name"]
        need(name not in metrics,"duplicate step")
        if name.startswith(("write-","read-")):
            cost=native(src,p,folder,step,raw,previous,hi)
            if name.startswith("read-"):
                m=name[5:]
                prices[m]=cost["generated"]
                same(prices[m],metrics["write-"+m]["generated"],"changed readback")
        else:
            compile_step=name.startswith("compile-")
            cost=base.gate(src,prepared,folder,plain if compile_step else p,p.a,step,raw,previous,hi)
            if compile_step and name[8:] in p.targets:
                outputs[name[8:]]=direct(folder/"logs"/(name+".stdout")).read_bytes()
        metrics[name]=cost
        files.update(raw["files"])
        previous=raw["endNs"]
    same(sorted({m for g in metrics.values() for m in g.get("local",[])}),sorted(p.order),"closure")
    same(sorted([m for g in metrics.values() for m in g.get("replayed",[])]),sorted(p.order),"replay")
    same(sorted(prices),sorted(p.order),"module prices")
    trace=transcript(p,outputs)
    # Ordinal 0 identifies a failed action and a typed goal. Ordinal 1
    # requires successful application at that exact occurrence. Ordinal 2
    # requires continuation plus replay of the original parent and audits.
    roles=[dict(key=k,arm=arm,evidence=trace[label]) for k,arm,label in
           zip(job["keys"],ARMS,("report","replay","continuation"),strict=True)]
    return dict(case=p.case,sources=prices,steps=metrics,roles=roles,events=trace["tracks"],
                observedControls=controls(p.case),otherCases=sorted(set(CONTROLS)-set(controls(p.case))),
                axioms=trace["axioms"],cost=base.price(prices,metrics,hi-lo)),files


def receipt(job,pin,prepared,lo,hi,records,data):
    return encode(dict(schema=SCHEMA,review=pin,command=key(job),keys=job["keys"],setup=key(prepared),
                       startNs=lo,endNs=hi,records=records,observations=data,acceptance=False))+b"\n"


def produce(root,src,slots,commands,pin,prepared,index,invoke,clock=monotonic_ns):
    """One externally authorized job. No shell. The supervisor retains and signs the stamp."""
    need(base.valid(pin) and type(index) is int and 0<=index<4,"binding")
    same(jobs(root,src,slots),commands,"owner table")
    job=commands[index]
    folder=root/job["output"]
    work,logs=folder/"work",folder/"logs"
    folder.mkdir(mode=0o700)
    lo=clock()
    records=[]
    pending=None
    try:
        base.setup(src,prepared)
        p=plan(src,CASES[index])
        base.isolated(p)
        logs.mkdir()
        for f,raw in p.inputs.items():
            base.put(work/f,raw)
        for link,dst in links(folder,p).items():
            need(dst.resolve(strict=True)==dst,"indirect project")
            link.symlink_to(dst)
        for step in steps(folder,job,p):
            name=step["name"]
            if step["artifact"]:
                need(os.path.lexists(work/step["artifact"])==name.startswith("read-"),"prior product")
            start=clock()
            pending=dict(step=step,startNs=start)
            status=invoke(parse(encode(step)),logs/(name+".stdout"),logs/(name+".stderr"))
            raw=base.capture(folder,step,start,clock(),status)
            records.append(raw)
            pending=None
            same(status,0,"command "+name)
            if name.startswith(("read-","write-")):
                native(src,p,folder,step,raw,start,raw["endNs"])
        data,files=review(src,prepared,folder,job,p,records,lo,clock())
        inventory(folder,p,files)
        base.validate_tools(prepared)
        hi=clock()
        data["cost"]=base.price(data["sources"],data["steps"],hi-lo)
        path=folder/"receipt.json"
        base.put(path,receipt(job,pin,prepared,lo,hi,records,data))
        return dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(direct(path).read_bytes()))
    except Exception as exc:
        base.put(folder/"failed.json",encode(dict(command=key(job),review=pin,setup=key(prepared),
            startNs=lo,endNs=clock(),steps=records,pending=pending,error=type(exc).__name__))+b"\n")
        raise


def check(root,src,slots,commands,pin,prepared,stamps):
    """Reconstruct all cuts from sources, raw steps, approved command table and outside clocks."""
    need(base.valid(pin),"review pin")
    same(jobs(root,src,slots),commands,"owner table")
    base.setup(src,prepared)
    previous=0
    costs=0
    outputs=[]
    distinct={}
    for case,job,stamp in zip(CASES,commands,stamps,strict=True):
        p=plan(src,case)
        base.isolated(p)
        folder=root/job["output"]
        path=folder/"receipt.json"
        raw=direct(path).read_bytes()
        lo,hi=stamp["startNs"],stamp["endNs"]
        need(type(lo) is int and previous<=lo,"overlapping cases")
        previous=hi
        same(stamp,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(raw)),"external stamp")
        records=parse(raw)["records"]
        data,files=review(src,prepared,folder,job,p,records,lo,hi)
        need(raw==receipt(job,pin,prepared,lo,hi,records,data),"altered receipt")
        inventory(folder,p,files|{"receipt.json"})
        need(raw==direct(path).read_bytes(),"receipt drift")
        outputs.append(data)
        costs+=data["cost"]["chargedNs"]
        distinct.update({(u["path"],u["sha256"]):u["tokens"] for u in data["sources"].values()})
    base.validate_tools(prepared)
    need({c for row in outputs for c in row["observedControls"]}==set(CONTROLS),"suite control coverage")
    return dict(schema=SCHEMA,cases=outputs,ownerNs=costs,distinctTokens=sum(distinct.values()),
                setup=key(prepared),setupNs=prepared["elapsedNs"],chargedNs=costs+prepared["elapsedNs"],
                acceptance=False)
