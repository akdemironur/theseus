"""Public series calibration. Derive command scopes and validate supervised records. No launcher."""
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys

ROOT=Path.cwd()
V="verification/deterministic/"
sys.path[:0]=[str(ROOT/V),str(ROOT/"scripts")]
import b1_apps as apps
import b1_first as first
import framework_measure as meter
from b1_barrier import integer,sha,same
from b1_coverage import key,need,fields,digest

PINS={
    "lean-toolchain":"8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "tests/framework/transfer/SeriesClient.cpp":"b82ebed4134773faa6425ca7c3d1fa3489389b4a6a1fefb43c29b1c6be2537d1",
    "tests/framework/synthesis/Recurrence.hpp":"e12715718d1ffa94657764ba712793901f6fe343b27d4e5e51f508c30d8f397a",
    "examples/library/int_list.hpp":"8212f0bde2481578f62c717128abb847d759441b0be8ac204c83f10e4a271cca",
    "scripts/ReplayInventory.lean":"ed73482d98c5c8fd37c9a88922eb03d739d953f24e5968b7cb726ac28fb3c875",
    "scripts/framework_measure.py":"bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    "tests/framework/transfer/PublicCalls.lean":"8863b6b7ba10609b1492b4015f50391e5445ef4494d7346815d963f8d26d3f9b",
    "tests/framework/transfer/PublicEntry.lean":"7a30e11661d8b6d133c7a461073317e7a8d4f37c5ef1eff66841558b184d698d",
    "tests/framework/transfer/PublicTrace.lean":"a391fff5b3eb70a06ea9ed74011afcd77586da8d301a5b25abb5e82ca782fe14",
    "tests/framework/transfer/SeriesQuery.lean":"5bc69dd59d24471b47b09ff50d5e4fe0c41918aac995c21929c01ac1c13ba205",
    "tests/framework/transfer/SeriesInstalled.lean":"aebe6d6d2f4e73b80685a324a33622dfb962d79d5aaf81f25e9754b489a426c3",
    "tests/framework/transfer/SeriesRun.lean":"9d5082f216df8fdb89d4cad58a6ef05f04c0f572a0ac7ffcbf1870c87ba53689",
    "tests/framework/transfer/SeriesAudit.lean":"a8b4aa9224de56aa60ea46342eae05c14220a1e53e24b0a3e474fe1d0aaa071a",
    "tests/framework/synthesis/RecurrenceCases.lean":"7691a62b25fcafe6e7f65f6ef67162948da8ffd53b1468f205b9425beef45a25",
    "tests/framework/synthesis/RecurrenceSeries.lean":"437f794c4a8f8d19277452403eeb654d570cba7bee0b3466766f6c1383002cc2",
    "tests/framework/synthesis/RecurrenceActivation.lean":"84138274807c243fe5463a6a6297693237191b5336bfeab9b8dbb5034f19aa8f",
    "tests/framework/synthesis/RecurrenceSeriesCall.lean":"d52dd69da9b98b50c5f5e3e1e26280abab72d8438143024ef623f58340e2bea8",
    "tests/framework/KernelDeps.lean":"2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/AuditModules.lean":"2c5c977158c99b78c82f1d2cc48ad0e83f35af8a19ecd3a6b7b01e4fd7edfb95",
}
T="tests/framework/transfer/"
S="tests/framework/synthesis/"
CPP=[T+"SeriesClient.cpp",S+"Recurrence.hpp","examples/library/int_list.hpp"]
GENERATED="RecurrenceSource"
PROGRAM="Theseus.Tests.RecurrenceSource.program"
READER="scripts/ReplayInventory.lean"
KERNEL="tests.framework.KernelDeps"
HELPER="tests.framework.AuditModules"
SCRIPT=["PublicCalls","PublicEntry","PublicTrace"]
PROVIDER=["RecurrenceCases","RecurrenceSeries","RecurrenceActivation","RecurrenceSeriesCall"]
QUERY=SCRIPT+[GENERATED,"SeriesQuery"]
ALL=QUERY+PROVIDER+["SeriesInstalled","SeriesRun",KERNEL,HELPER,"SeriesAudit"]
ROLES={m:"script" for m in SCRIPT}|{m:"provider" for m in PROVIDER}|{
    GENERATED:"import","SeriesQuery":"client","SeriesInstalled":"link","SeriesRun":"witness",
    KERNEL:"support",HELPER:"support","SeriesAudit":"audit"}
AX={"PublicCalls":"nested", "PublicEntry":"client Complete.verified", "PublicTrace":"Complete.observes",
    "SeriesQuery":"shape pending wrong","RecurrenceSeries":"traverse","RecurrenceSeriesCall":"invocation",
    "SeriesInstalled":"provide complete safe bill","SeriesRun":"walk","SeriesAudit":"characterized reject"}
TOOLS=[str(t) for t in (apps.CLI,apps.LEAN,apps.KERNEL,apps.PREFIX/"bin/lake","/usr/bin/clang++-22","/usr/bin/sha256sum")]
EXTERNAL=list(map(str,apps.CHAIN[1:]))
HEAD=b"olean\x04\x014.37.1\0"
CXXFLAGS=("-x c++ --target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors -ffp-contract=off "
          "-fno-color-diagnostics -Itests/framework/synthesis -Iexamples/library")
SCHEMA="theseus.public-component/1"


def path(m):
    return (apps.file(m) if m.startswith(("Theseus.","tests.")) else
            (S if m in PROVIDER else T)+m+".lean")


def amount(rel,data):
    lines=meter.strip_comments(data.decode(),Path(rel).suffix).splitlines()
    return dict(sha256=digest(data),bytes=len(data),lines=len(lines),
                tokens=sum(len(meter.WORD.findall(line)) for line in lines))


def catalog(mode):
    """Small target-specific source graph, derived from public, reviewed headers only."""
    need(mode in ("query","full"),"choose a reviewed scope")
    modules=QUERY if mode=="query" else ALL
    inputs,prices,edges={}, {}, {}
    def read(file,category):
        data=apps.direct(ROOT/file).read_bytes()
        if not file.startswith("Theseus/"):
            same(digest(data),PINS[file],"source drift "+file)
        inputs[file]=digest(data)
        prices[file]=dict(role=category,**amount(file,data))
        return data
    for file in (READER,"scripts/framework_measure.py","lean-toolchain"):
        read(file,"infrastructure")
    for file in CPP:
        read(file,"cpp")
    same(Path(meter.__file__).resolve().as_posix(),str(ROOT/"scripts/framework_measure.py"),"source meter")
    visiting=set()
    def add(m):
        if m in edges:
            return
        need(m not in visiting,"cyclic module")
        visiting.add(m)
        if m==GENERATED:
            deps=["Theseus.Declarations"]
        else:
            need(m in modules or m.startswith("Theseus.") and not m.startswith("Theseus.Applications."),
                 "unapproved source "+m)
            text=read(path(m),ROLES.get(m,"sdk")).decode()
            deps=re.findall(r"^import ([\w.]+)$",text,re.M)
            same(text.splitlines()[:len(deps)],["import "+n for n in deps],"headers "+m)
            need((deps or m.startswith("Theseus.")) and len(deps)==len(re.findall(r"^(?:public )?import\s",text,re.M)),"simple imports "+m)
        for dep in deps:
            if dep.partition(".")[0] not in ("Lean","Init","Iris","Std","Qq","Batteries"):
                add(dep)
        edges[m]=deps
        visiting.remove(m)
    for m in modules:
        add(m)
    same(digest("".join(inputs[path(m)]+"  "+path(m)+"\n" for m in SCRIPT).encode()),first.s.SCRIPT,"script seal")
    visible={}
    for m in edges:
        used={n for n in edges[m] if n in edges}
        visible[m]=sorted(used.union(*(visible[n] for n in used)))
    for m in modules:
        need(all(n not in modules or modules.index(n)<modules.index(m) for n in visible[m]),"unbuilt dependency")
    same([n for n in visible["SeriesQuery"] if n in modules],sorted(["PublicCalls","PublicEntry",GENERATED]),
         "public caller boundary")
    if mode=="full":
        same([n for n in visible["SeriesRun"] if n in modules],[GENERATED],"witness isolation")
        same(set_to_list(visible["SeriesAudit"],modules),sorted(modules[:-1]),"audit scope")
        for m in PROVIDER:
            need(set_to_list(visible[m],modules)==sorted(set(visible[m])&set([GENERATED,*PROVIDER])),
                 "provider cannot use the theorem under test")
    return dict(mode=mode,order=modules,inputs=inputs,edges=edges,visible=visible,prices=prices,
                sdk=sorted(set(edges)-set(modules)))


def set_to_list(names,subset):
    return sorted(set(names).intersection(subset))


def commands(work,m):
    """One fresh private object tree per target. No project binary root in its search path."""
    objects=work/m/"objects"
    env=apps.env(work/m/"tmp")
    env["LEAN_PATH"]=":".join([str(objects),*EXTERNAL])
    native=work/m/(m+".lean")
    def emit(kind,argv,artifact=None):
        return dict(kind=kind,argv=list(map(str,argv)),env=dict(env),cwd=str(ROOT),seconds=240,
                    artifact=str(artifact) if artifact is not None else None)
    lean=[apps.LEAN,"-j1"]
    if m==GENERATED:
        cli=[apps.CLI,"import",CPP[0],native,"--name",PROGRAM,"--include",S[:-1],
             "--include","examples/library","--declarations","--link",CPP[1]]
        yield emit("write",[*cli,"--write"],native)
        yield emit("read",cli,native)
        base,source=work/m,native
    else:
        base="." if m in (KERNEL,HELPER) else (S if m in PROVIDER else T)[:-1]
        source=path(m)
    target=objects/apps.file(m,".olean")
    yield emit("compile",[*lean,"-DElab.async=false","-R",base,"-o",target,source],target)
    yield emit("imports",[*lean,"--run",READER,m])
    yield emit("closure",[*lean,"--run",READER,"--closure",m])
    yield emit("replay",[apps.KERNEL,"-v",m])


def plan(src,out,sdk,review,startNs,utcStartNs,mode="query"):
    """Use a supervisor-authenticated revision, source manifest, tool and SDK inventory."""
    cat=catalog(mode)
    need(out.is_absolute() and not out.is_relative_to(ROOT) and ".." not in out.parts
         and not any(c.isspace() or c in ":\\" for c in str(out)),"canonical private root")
    need(re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}",src["commit"]) and
         re.fullmatch("[0-9a-f]{"+str(len(src["commit"]))+"}",src["tree"]),"source revision")
    for file,pin in cat["inputs"].items():
        same(src["files"][file]["sha256"],pin,"authorization "+file)
    fields(sdk,"commit elapsedNs tools roots modules authority")
    sha(sdk["authority"])
    integer(sdk["elapsedNs"],1)
    same(src["commit"],sdk["commit"],"SDK source")
    for table,keys in (("tools",TOOLS),("roots",EXTERNAL),("modules",cat["sdk"])):
        first.s.hashes(sdk[table],keys)
    code=apps.direct(Path(__file__).resolve()).read_bytes()
    auth=dict(schema=SCHEMA,sources=cat["inputs"],commit=src["commit"],tree=src["tree"],code=digest(code),
              first=digest(Path(first.__file__).read_bytes()),apps=digest(Path(apps.__file__).read_bytes()),
              sdk=key(sdk),mode=mode,out=str(out))
    tasks={}
    for m in cat["order"]:
        local=set_to_list(cat["visible"][m],cat["order"])
        sdk_modules={n:sdk["modules"][n] for n in cat["visible"][m] if n not in local}
        visible=[["sdk",key(sdk_modules)],["packages",key(sdk["roots"])]]
        origin=key([cat["inputs"][p] for p in CPP]) if m==GENERATED else cat["inputs"][path(m)]
        recipe=list(commands(out,m))
        targets=AX.get(m,"").split()
        tasks[m]=dict(kind=ROLES[m],needs=local,visible=visible,actualClass="legacy",
                      source=origin,claim=key([m,targets,origin]),recipe=key(recipe),commands=recipe,
                      rules=key(auth),reader=auth["code"],sdk=sdk_modules)
    header=dict(startNs=integer(startNs,1),utcStartNs=integer(utcStartNs,1),
                command=key(tasks),review=sha(review))
    ctx=dict(header=header,role="public-series",tasks=tasks,slot=key(auth),imports={},plan=key([auth,tasks]))
    return dict(ctx=ctx,catalog=cat,auth=auth,sdk=sdk)


def request(p,index,available):
    """Only listed object pins are admitted. A blocked request dispatches no command."""
    order=p["catalog"]["order"]
    need(integer(index)<len(order) and set(available)==set(order[:index]),"exact prefix")
    q=first.next_target(p["ctx"],index,available)
    out=Path(p["auth"]["out"])
    objects={}
    if not q["blocked"]:
        for n,h in [*q["imports"],*q["spec"]["sdk"].items()]:
            rel=apps.file(n,".olean")
            base=apps.CHAIN[0] if n in q["spec"]["sdk"] else out/n/"objects"
            objects[rel]=dict(path=str(base/rel),sha256=sha(h))
    return dict(request=q,objects=objects,commands=[] if q["blocked"] else q["spec"]["commands"])


def generated(text):
    need(text.startswith("import Theseus.Declarations\n\n-- Generated by theseus import\n-- Clang "),"decl importer")
    same(text.splitlines()[4],"-- Flags "+CXXFLAGS,"native options")
    files=re.findall(r"^-- (\S+) SHA256 ([0-9a-f]{64})$",text,re.M)
    need(files and files[0][0]=="Declarations","missing linked declarations")
    same(files[1:],[(p,PINS[p]) for p in CPP],"ordered native source digests")
    main="def "+PROGRAM+" : Theseus.Program :=\n"
    decl="\ndef "+PROGRAM+"_declarations : Theseus.Declarations "+PROGRAM+" :=\n  ⟨"
    need(text.count(main)==text.count(decl)==1 and text.endswith("⟩\n"),"translation definitions")
    body,signatures=text.split(decl)
    same(digest(signatures[:-2].encode()),files[0][1],"declaration payload")
    for token in ('"_Z6seriesi"','"main"','"tests/framework/transfer/SeriesClient.cpp:4:17"'):
        need(token in body.split(main)[1],"missing main/call "+token)
    return files[0][1]


def recurrence(lines):
    """Cross-check both concrete update orders. The original picks proof checks the rank descriptors."""
    need(len(lines)==2,"two recurrence observations")
    # Bound.trace prints Pair.intercept. Updated reads add a*d to the raw constant.
    for line,(kind,pos,occ,init,x,y,d,a,b,tag,rank,variable) in zip(lines,[
            ("series",8,2,0,12,13,2,3,1,"old","interval","d11"),
            ("checksum",9,3,4,16,17,1,1,0,"updated","suffix","d14")],strict=True):
        if line.startswith('"'):
            line=json.loads(line)
        parts=("Theseus.Tests.RecurrenceCases."+kind+"Decl").split(".")
        loc="v1/"+"".join("s"+str(len(k))+":"+k for k in parts)+"/"+str(occ)
        method="_Z6seriesi" if kind=="series" else "_Z16reverse_checksumRP11IntListNode"
        prefix=f"{method} [{pos}] {loc}, updates {loc}.1.{init}, {loc}.1.{init+1}, "
        need(line.startswith(prefix) and line.endswith(f", earlier={init}"),"selected recurrence sites")
        intercept=b+(a*d if tag=="updated" else 0)
        tail=' "IntListNode"' if rank=='suffix' else ''
        expected=(f'x=d{x} y=d{y} read=Theseus.Framework.Recurrence.Timing.{tag} d={d} a={a} b={intercept}, '
                  f'rank=Except.ok (Theseus.Framework.Recurrence.RankSource.{rank} "{variable}"{tail}), earlier={init}')
        same(line[len(prefix):],expected,"recurrence relation")


def compile_log(m,raw):
    lines=raw.decode().splitlines()
    if m=="RecurrenceCases":
        recurrence(lines)
        return dict(traces=lines)
    prefix="PublicCalls." if m in SCRIPT else "Theseus.Tests.RecurrenceSeries." if m in PROVIDER else "PublicCalls.Example."
    expected=[prefix+n for n in AX.get(m,"").split()]
    need(len(lines)==len(expected),"unexpected diagnostics "+m)
    axioms={}
    for name,line in zip(expected,lines,strict=True):
        if line=="'"+name+"' does not depend on any axioms":
            used=[]
        else:
            match=re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([\w., ]+)\]",line)
            need(match,"missing target "+name)
            used=match[1].split(", ")
            need(len(used)==len(set(used)) and set(used)<=apps.AXIOMS,"unapproved axiom")
        axioms[name]=used
    return dict(axioms=axioms)


def inspect(p,m,stage,stdout):
    base=Path(p["auth"]["out"])/m/"objects"
    lines=stdout.decode().splitlines()
    if stage=="imports":
        need(len(lines)==1,"one inspected object")
        n,origin,count,imports=lines[0].split("\t")
        same([n,origin],[m,str(base/apps.file(m,".olean"))],"direct object")
        need(re.fullmatch(r"[1-9][0-9]*",count),"empty payload")
        same([x for x in imports.split() if x!="Init"],p["catalog"]["edges"][m],"actual direct imports")
        return dict(constants=int(count))
    expected=set([m,*p["catalog"]["visible"][m]])
    seen=set()
    for line in lines:
        name,origin=line.split("\t")
        need(re.fullmatch(r"[\w']+(?:\.[\w']+)*",name) and name not in seen,"duplicate or invalid module")
        seen.add(name)
        file=apps.file(name,".olean")
        if name in expected:
            same(origin,str(base/file),"import shadowing")
        else:
            need(name.split(".")[0] in ("Init","Lean","Std","Lake","Iris","Qq","Batteries") and
                 origin in {str(Path(root)/file) for root in EXTERNAL},"unapproved dependency "+name)
    need("Init" in seen and expected<=seen,"incomplete closure")
    return dict(closure=key(lines),modules=len(seen))


@dataclass(frozen=True)
class Child:
    """Supervisor-captured raw outputs, command, clocks, resources and optional artifact bytes."""
    header:dict
    stdout:bytes
    stderr:bytes
    artifact:bytes|None


@dataclass(frozen=True)
class Capture:
    """Independent process and directory monitor. The worker cannot supply this instance."""
    statement:dict
    children:list
    authority:str


def identity(child):
    return dict(**child.header,stdout=digest(child.stdout),stderr=digest(child.stderr),
                artifact=digest(child.artifact) if child.artifact is not None else None)


def statement(p,req,before,after,children,vault,sealedNs,utcSealedNs):
    """Format an authenticated monitor's observations without manufacturing the external stamp."""
    return dict(request=key(req),opening=key(p["auth"]),before=before,after=after,
                sealedNs=sealedNs,utcSealedNs=utcSealedNs,vault=sha(vault),
                diagnostics=key([vault,[identity(r) for r in children]]))


def observe(p,req,record):
    """Derive a single first.ledger event. A missed prerequisite never fabricates an execution."""
    need(isinstance(record,Capture),"supervisor capture")
    q=req["request"]
    m=q["target"]
    t=q["spec"]
    receipt=record.statement
    fields(receipt,"request opening before after sealedNs utcSealedNs diagnostics vault")
    same([receipt["request"],receipt["opening"]],[key(req),key(p["auth"])],"frozen work")
    children=record.children
    need(all(isinstance(r,Child) for r in children),"non-child record")
    raws=[identity(r) for r in children]
    same(sha(record.authority),key([receipt,raws]),"external receipt")
    same(receipt["diagnostics"],key([sha(receipt["vault"]),raws]),"logs and custody")
    expected={k:v["sha256"] for k,v in req["objects"].items()}
    same(receipt["before"],expected,"complete visible object tree")
    need((not children)==bool(q["blocked"]),"abort or false attempt")
    need(len(children)<=len(req["commands"]),"retried command")
    state="blocked" if q["blocked"] else "proved"
    clock=p["ctx"]["header"]
    tail=(clock["startNs"],clock["utcStartNs"])
    facts={}
    obj=native=None
    lines=[]
    for i,child in enumerate(children):
        h=child.header
        fields(h,first.CLOCK+" "+first.METER+" command exit")
        spec=req["commands"][i]
        k=spec["kind"]
        same(h["command"],spec,"supervised argv, environment and output")
        tail=first.draw.timing(h,tail)
        need(h["endNs"]-h["startNs"]<=spec["seconds"]*10**9 and type(h["exit"]) is int,"clock or status")
        raw=raws[i]
        lines.append(dict(stage=k,elapsedNs=h["endNs"]-h["startNs"],status=h["exit"],pin=key(raw),
                          stdout=raw["stdout"],stderr=raw["stderr"],artifact=raw["artifact"],
                          userUs=h["userUs"],systemUs=h["systemUs"],peakKiB=h["peakKiB"]))
        if k=="compile" and child.artifact is not None:
            expected[apps.file(m,".olean")]=raw["artifact"]
        if h["exit"]!=0:
            need(i==len(children)-1,"continued after failure")
            facts["failure"]=dict(target=m,role=t["kind"],command=k,evidence=key(raw),vault=receipt["vault"])
            if child.artifact is not None:
                need(spec["artifact"] is not None,"unregistered failure output")
                facts["retainedBytes"]=len(child.artifact)
            state="miss"
            break
        need(not child.stderr and (spec["artifact"] is not None)==(child.artifact is not None),"untrusted output")
        if k in ("write","read"):
            same(child.stdout.decode(),"Checked "+CPP[0]+" as "+PROGRAM+" in "+spec["artifact"]+"\n","native echo")
            if k=="write":
                native=child.artifact
                facts["declarations"]=generated(native.decode())
                facts["generated"]=amount("RecurrenceSource.lean",native)
            else:
                need(native==child.artifact,"write/readback mismatch")
        elif k=="compile":
            need(child.artifact.startswith(HEAD),"missing pinned object")
            obj=raw["artifact"]
            facts.update(compile_log(m,child.stdout),objectBytes=len(child.artifact))
        elif k in ("imports","closure"):
            facts.update(inspect(p,m,k,child.stdout))
        else:
            same(child.stdout.decode().splitlines(),["replaying "+m],"named replay")
    same(receipt["after"],expected,"final inventory or mutation")
    if state=="proved":
        need(len(children)==len(req["commands"]),"truncated component")
    step=None
    if children:
        first_child,last=children[0].header,children[-1].header
        ok=state=="proved"
        failed={"read":"import","write":"import","compile":"link" if m=="SeriesInstalled" else "proof",
                "imports":"audit","closure":"audit","replay":"replay"}
        step=dict(startNs=first_child["startNs"],utcStartNs=first_child["utcStartNs"],
                  endNs=last["endNs"],utcEndNs=last["utcEndNs"],
                  userUs=sum(c.header["userUs"] for c in children),systemUs=sum(c.header["systemUs"] for c in children),
                  peakKiB=max(c.header["peakKiB"] for c in children),command=t["recipe"],visibility=key(t["visible"]),
                  ruleTable=t["rules"],classUsed=t["actualClass"],repairs=0,attempts=1,exit=last["exit"],
                  stage="closed" if ok else failed[k],object=obj if ok else None,
                  replay=key(raws[-1]) if ok else None,audit=key(facts) if ok else None,
                  proofFiles=key([t["source"],raws]),actualInputs=key(q["imports"]),charge=key(lines))
    failure=key(["blocked",q["blocked"],record.authority]) if not children else (
        None if state=="proved" else key(["failure",lines[-1],record.authority]))
    event=dict(request=key(q),authority=record.authority,validator=t["reader"],state=state,
               sealedNs=receipt["sealedNs"],utcSealedNs=receipt["utcSealedNs"],
               diagnostics=receipt["diagnostics"],failure=failure,execution=step)
    return first.Validated(event,key(event)),dict(facts=facts,steps=lines)


def check(p,captures,approval):
    """Read the original authenticated plan, authenticated raw custody and the entire sequence."""
    same(sha(approval),key(p),"authorized calibration")
    ctx=p["ctx"]
    need(len(captures)==len(ctx["tasks"]),"missing owner")
    need(len({sha(r.statement["vault"]) for r in captures})==len(captures),"aliased diagnostics")
    available,events,details={},[],{}
    for i,record in enumerate(captures):
        req=request(p,i,available)
        value,result=observe(p,req,record)
        name=req["request"]["target"]
        events.append(value)
        first.ledger(dict(ctx,tasks=dict(list(ctx["tasks"].items())[:i+1])),events)
        details[name]=result
        available[name]=(value.event["execution"] or {}).get("object")
    observations,_,tail=first.ledger(ctx,events)
    ticks=[step for x in details.values() for step in x["steps"]]
    charges=[e["execution"] for e in observations if e["execution"] is not None]
    prices=p["catalog"]["prices"].copy()
    for tag,file in (("code",__file__),("first",first.__file__),("apps",apps.__file__)):
        data=Path(file).read_bytes()
        same(digest(data),p["auth"][tag],"reader drift")
        prices["controller/"+Path(file).name]=dict(role="controller",**amount(file,data))
    if "generated" in details[GENERATED]["facts"]:
        prices["native/RecurrenceSource.lean"]=dict(role="generated",**details[GENERATED]["facts"]["generated"])
    groups=sorted({v["role"] for v in prices.values()})
    totals={role:sum(x["tokens"] for x in prices.values() if x["role"]==role) for role in groups}
    elapsed=tail[0]-ctx["header"]["startNs"]
    running=sum(row["elapsedNs"] for row in ticks)
    stages={}
    for name,info in details.items():
        bucket=stages.setdefault(ROLES[name],dict(children=0,elapsedNs=0,userUs=0,systemUs=0))
        for step in info["steps"]:
            bucket["children"]+=1
            for label in ("elapsedNs","userUs","systemUs"):
                bucket[label]+=step[label]
    costs=dict(chargedSources=prices,byRole=totals,processByRole=stages,preparationNs=p["sdk"]["elapsedNs"],
               envelopeNs=elapsed,processNs=running,otherNs=elapsed-running,
               userUs=sum(row["userUs"] for row in charges),systemUs=sum(row["systemUs"] for row in charges),
               peakChildKiB=max(row["peakKiB"] for row in charges),children=len(ticks))
    return dict(schema=SCHEMA,status="public-calibration",approval=approval,mode=p["catalog"]["mode"],
                observations=observations,details=details,misses=[e["id"] for e in observations if e["state"]!="proved"],
                costs=costs,afterNs=tail[0],utcAfterNs=tail[1],acceptance=False,transferCredit=0,blindCredit=0)


def audit(src,out,sdk,review,startNs,utcStartNs,mode,captures,approval):
    """Regenerate the plan from the approved public source, independently of the saved command log."""
    return check(plan(src,out,sdk,review,startNs,utcStartNs,mode),captures,approval)
