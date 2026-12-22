"""Read-only proposals and receipts for the three final B1 mode barriers."""
from pathlib import Path
import os
import re

import b1_current_build as b
import b1_publicroots as p
import b1_coverage as c
from b1_coverage import key, need, fields, read
from b1_current_build import digest, same

ROOT = p.ROOT
SELF = c.BASE+"b1_modeclose.py"
SCHEMA = "theseus.b1-modeclose/1"
KEYS = ["fresh-open","fresh-aggregate","root-replays"]
OPEN,AGGREGATE,ROOTS = KEYS
INSPECT = "scripts/ReplayInventory.lean"
PROBE = c.BASE+"ModeInventory.lean"


def public(root,src):
    import b1_modegate as gate
    m,matrix = gate.public(root,src)
    same(str(Path(__file__).resolve()),str(ROOT/SELF),"reader")
    same(str(Path(gate.__file__).resolve()),str(ROOT/gate.SELF),"gate")
    for f in (SELF,gate.SELF,INSPECT,PROBE):
        same(digest(ROOT/f),src["files"][f]["sha256"],"source "+f)
    return m,matrix,gate


def reservation(src,matrix,name):
    need(name in KEYS,"closer")
    policy = key([name,key(matrix),src["commit"]])
    owner = dict(policy=policy,lane="serial",revision=src["commit"])
    return dict(keys=[name],condition=None,policy=key([owner]),lane="serial",revision=src["commit"])


def bind(m,root,src,matrix,name):
    return dict(**reservation(src,matrix,name),argv=[str(m.LAKE),"env","printenv","LEAN_PATH"],
                env=m.environment(root/name),output=name)


def jobs(root,src,reserved):
    m,matrix,gate = public(root,src)
    table = m.catalog(matrix)
    same(reserved[gate.FREEZE],gate.reservation(src,matrix,gate.FREEZE),"mode-freeze")
    for mode,row in table.items():
        for i,k in enumerate(m.keys(mode)):
            rule = dict(policy=row["reservations"][m.PARTS[i]],lane="serial",revision=src["commit"])
            same(reserved[k],dict(keys=[k],policy=key([rule]),lane="serial",condition=None,
                                  revision=src["commit"]),"mode reservation")
    for name in KEYS:
        same(reserved[name],reservation(src,matrix,name),"closing policy")
    return [bind(m,root,src,matrix,k) for k in KEYS]


def observe(root,src,review,until,item,job,schema):
    """The supervisor provides a checked verdict for the exact run, never a directory of self-claims."""
    path=root/job["output"]/"receipt.json"
    same([item[k] for k in ("schema","review","revision","tree","stage","command","exit")],
         [schema,review,src["commit"],src["tree"],job["output"],key(job),0],"owner")
    need(type(item["startNs"]) is type(item["endNs"]) is int and 0<item["startNs"]<item["endNs"]<=until,
         "owner overlaps gate")
    body=read(path,item["observation"])
    need(path.stat().st_nlink==1,"aliased receipt")
    same(item,dict(**body,status="checked-observations",acceptance=False,newBodyCredits=0,
                   observation=item["observation"]),"authenticated verdict")
    return item["result"]


def prefix(m,root,src,review,catalog,freeze,opened,stamps,lo):
    """Replay *readers* over authenticated stage records only. No evaluator or kernel launch."""
    bound = m.jobs(root,src)
    same(sorted(stamps),sorted(catalog),"campaign membership")
    n = 3 if opened is None else 5
    fixed,ids,isolated,cases,intervals = {},[],[],[],[]
    for name in catalog:
        batch = stamps[name]
        need(type(batch) is list and len(batch)==n,"all owners")
        for stamp in batch:
            need(type(stamp["startNs"]) is type(stamp["endNs"]) is int and
                 freeze["endNs"]<=stamp["startNs"]<stamp["endNs"]<=lo,"owner clock")
            ids.append(stamp["sha256"])
            intervals.append((stamp["startNs"],stamp["endNs"]))
        rows=m.validate(root,src,bound,review,name,freeze,opened,batch,n-1)
        m.stable(root,src,bound,review,name,freeze,batch,rows)
        same([r["part"] for r in rows],list(m.PARTS[:n]),"mode progression")
        fixed[name]=dict(receipt=batch[2]["sha256"],endNs=batch[2]["endNs"])
        for index in range(0,n,2):
            source = max(0,index-1)
            part = m.PARTS[source]
            row = rows[index]
            checked = row["checked"]
            total = len(m.PROFILES[name].EDGES) if index==0 else 6
            report = m.work(root,name,m.PARTS[index])/"replay/summary.json"
            same([checked["path"],checked["cases"],len(row["samples"])],
                 [str(report.parent),total,total],"replay scope")
            summary = read(report,checked["summary"])
            same(row["samples"],rows[source]["samples"],"same cases")
            same([summary["module_count"],summary["case_imports"]],[checked["arguments"],checked["imports"]],
                 "isolated counts")
            isolated.append(dict(mode=name,part=part,receipt=batch[index]["sha256"],**checked))
            for i,(entry,sample) in enumerate(zip(summary["rows"],row["samples"],strict=True)):
                folder = m.work(root,name,part)/"cases"/f"{i:03d}"
                cases.append(case(name,part,i,folder,entry,sample))
    clocks=sorted(intervals)
    need(len(ids)==len(set(ids)) and all(a[1]<=b[0] for a,b in zip(clocks,clocks[1:])),"duplicate or concurrent stages")
    return fixed,isolated,cases


def module_file(module):
    need(isinstance(module,str) and re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*",module),
         "Lean module identity")
    return module.replace(".","/")+".olean"


def case(name,part,i,folder,entry,sample):
    need(entry["directory"]==f"{i:03d}","case ordinal")
    same([entry["point"],entry["case"],entry["source_sha256"]],[sample["point"],sample["case"],sample["source"]],
         "same physical case")
    units = {}
    for mod,data in entry["graph"].items():
        need("." not in mod and data["imports"]==sample["imports"][mod],"generated namespace")
        file = folder/module_file(mod)
        lean = file.with_suffix(".lean")
        same([digest(file),digest(lean)],[sample["artifacts"][file.name],sample["artifacts"][lean.name]],
             "original roles")
        units[mod]=dict(path=str(file),sha256=digest(file),source=digest(lean),imports=data["imports"],
                        constants=data["constants"])
    outside=sorted({n for d in units.values() for n in d["imports"]}-set(units))
    same(sorted(units),entry["modules"],"role set")
    same(outside,entry["external"],"external imports")
    return dict(name=name,part=part,index=i,point=entry["point"],family=entry["family"],cpp=sample["source"],
                units=units,outside=outside,claims={mod:[re.match(r"^'([^']+)'",a)[1] for a in lines]
                                                           for mod,lines in sample["reports"].items()})


def target(name,units):
    """Require exactly the reachable local imports and reject circular or unreviewed input."""
    todo,have=[name],set()
    while todo:
        mod=todo.pop()
        if mod in have:
            continue
        need(mod in units,"root unavailable")
        have.add(mod)
        todo.extend(n for n in units[mod]["imports"] if n in units)
    chosen={n:units[n] for n in sorted(have)}
    pending=set(have)
    while pending:
        leaves={n for n in pending if not pending.intersection(units[n]["imports"])}
        need(leaves,"circular imports")
        pending-=leaves
    return chosen


def representative(cases,kind):
    """Two reports, one complete family member per union. No mixing shadowed program identities."""
    need(kind in ("fixed","additional"),"union name")
    selected=[a for a in cases if (a["part"]=="fresh")== (kind=="additional")]
    need(selected,"empty aggregation")
    imports={mod for a in selected for mod in a["outside"]}
    candidates=[a for a in selected if not imports.intersection(a["units"])]
    need(candidates,"colliding representative")
    sample=min(candidates,key=lambda a:(a["family"]!="reference",a["family"],a["name"],a["part"],a["index"]))
    targets=sorted(imports|set(sample["units"]))
    for mod in targets:
        module_file(mod)
    name="B1Generated"+kind.capitalize()
    need(name not in targets,"aggregate collision")
    source="".join("import "+mod+"\n" for mod in targets)
    claims=sorted({n for labels in sample["claims"].values() for n in labels})
    return dict(root=name,source=source,units=sample["units"],targets=targets,representative=key(sample),claims=claims,
                union=sorted(imports),members=[key(r) for r in selected],cases=len(selected))


def canonical(root,rel):
    f=root/rel
    need(type(rel) is str and f.is_relative_to(root) and f.relative_to(root).as_posix()==rel and
         f.resolve(strict=True)==f and f.is_file() and f.stat().st_nlink==1,"relative direct file")
    return f


def gate_case(root,src,review,lo,approval,item):
    """An independent source/owner reviewer supplies the actual non-mode proof graph and claim identities."""
    fields(approval,"id output command root declarations")
    fields(item,"id output stamp objects")
    same([item["id"],item["output"]],[approval["id"],approval["output"]],"root identity")
    owner = item["output"]
    need(c.label(owner) and owner not in KEYS and not owner.startswith("mode-"),"non-mode owner")
    base = root/owner
    stamp = item["stamp"]
    fields(stamp,"command startNs endNs exit sha256")
    same([stamp["command"],stamp["exit"]],[approval["command"],0],"reviewed producer")
    need(type(stamp["startNs"]) is type(stamp["endNs"]) is int and 0<stamp["startNs"]<stamp["endNs"]<=lo,
         "late object")
    receipt = read(canonical(base,"receipt.json"),stamp["sha256"])
    for k,expected in dict(command=approval["command"],revision=src["commit"],review=review,exit=0).items():
        if k in receipt:
            same(receipt[k],expected,"producer "+k)
    units = {}
    for mod,row in item["objects"].items():
        fields(row,"path sha256 project source sourceSha256 imports constants")
        need(type(row["project"]) is bool and type(row["constants"]) is int and row["constants"]>=0,
             "object summary")
        obj=canonical(base,row["path"])
        lean=canonical(ROOT if row["project"] else base,row["source"])
        need(obj.suffix==".olean" and lean.suffix==".lean" and obj.stem==lean.stem==mod.split(".")[-1],"module stems")
        same([digest(obj),digest(lean)],[row["sha256"],row["sourceSha256"]],"reviewed graph")
        if row["project"]:
            same(row["sourceSha256"],src["files"][row["source"]]["sha256"],"project source")
        units[mod]=dict(path=str(obj),sha256=row["sha256"],source=row["sourceSha256"],
                        imports=row["imports"],constants=row["constants"])
    same(units,target(approval["root"],units),"unused extra objects")
    return dict(root=approval["root"],units=units,origin=approval["id"])



def distinct(root,src,review,lo,catalog,cases,roster,owners):
    """Preserve all origins, even if a reviewed identical root can be checked once."""
    fields(roster,"schema review revision tree modes required")
    same([roster[k] for k in ("schema","review","revision","tree")],
         [SCHEMA+"/scope",review,src["commit"],src["tree"]],"independent scope")
    extras,required = roster["modes"],roster["required"]
    same(sorted(extras),sorted(catalog),"all root families")
    need(type(required) is list and required and len({x["id"] for x in required})==len(required),
         "empty or duplicate public names")
    roots = {}
    def include(name,units,claims,origin):
        # Include object and source bytes, direct imports and local constant counts in equivalence.
        ident=key([name,{k:{f:v for f,v in u.items() if f!="path"} for k,u in units.items()}])
        task=roots.setdefault(ident,dict(root=name,units=units,claims=[],origins=[]))
        task["origins"].append(origin)
        task["claims"]=sorted(set(task["claims"]).union(claims))
    for case_ in cases:
        mode,units = case_["name"],case_["units"]
        reviewed = extras[mode]
        need(type(reviewed) is list and len(reviewed)==len(set(reviewed)) and set(reviewed)<=units.keys(),
             "named generated roots")
        sinks=set(units)-{d for u in units.values() for d in u["imports"]}
        visited=set()
        for name in sorted(sinks.union(reviewed)):
            closure=target(name,units)
            visited.update(closure)
            claims=[n for mod in closure for n in case_["claims"].get(mod,[])]
            include(name,closure,claims,dict(case=key(case_),mode=mode,part=case_["part"],index=case_["index"]))
        same(sorted(visited),sorted(units),"generated graph coverage")
    for req,item in zip(required,owners,strict=True):
        extra=gate_case(root,src,review,lo,req,item)
        declarations=req["declarations"]
        need(type(declarations) is list and declarations and len(set(declarations))==len(declarations)
             and all(isinstance(x,str) and x for x in declarations),"public claim names")
        include(extra["root"],extra["units"],declarations,dict(id=req["id"],binding=key(item)))
    return [dict(**t,identity=k,source=None) for k,t in roots.items()]


def scope(root,src,job,review,ctx,lo):
    m,matrix,g=public(root,src)
    name, = job["keys"]
    same(job,bind(m,root,src,matrix,name),"proposed phase")
    fields(ctx,"freeze stages"+(" opened sdk" if name!=OPEN else "")+
           (" aggregate roster owners" if name==ROOTS else ""))
    catalog=g.complete(m,matrix)
    freeze=observe(root,src,review,lo,ctx["freeze"],g.bind(m,root,src,matrix,g.FREEZE),g.SCHEMA)["frozen"]
    same(m.seal(src,review,freeze),ctx["freeze"]["endNs"],"freeze time")
    opened=None
    links=dict(freeze=ctx["freeze"]["observation"])
    if name!=OPEN:
        seen=observe(root,src,review,lo,ctx["opened"],bind(m,root,src,matrix,OPEN),SCHEMA)
        sdk=compiler_inputs(m)
        same(key(sdk),ctx["sdk"],"authenticated SDK")
        links.update(opened=ctx["opened"]["observation"],sdk=ctx["sdk"])
        opened=seen["opened"]
        same(opened["endNs"],ctx["opened"]["endNs"],"opening time")
        prior={n:batch[:3] for n,batch in ctx["stages"].items()}
        same(ctx["opened"]["stages"],key(prior),"standing fixed observations")
    fixed,isolated,cases=prefix(m,root,src,review,catalog,freeze,opened,ctx["stages"],lo)
    actions=[]
    if name==AGGREGATE:
        actions = [representative(cases,g) for g in ("fixed","additional")]
    if name==ROOTS:
        earlier=ctx["aggregate"]
        observed=observe(root,src,review,lo,earlier,bind(m,root,src,matrix,AGGREGATE),SCHEMA)
        same([earlier["stages"],earlier["links"]],[key(ctx["stages"]),links],"same aggregate")
        same(observed["groups"],[key(representative(cases,k)) for k in ("fixed","additional")],"replayed groups")
        links.update(aggregate=earlier["observation"],roster=key(ctx["roster"]),owners=key(ctx["owners"]))
        actions=distinct(root,src,review,lo,catalog,cases,ctx["roster"],ctx["owners"])
    provenance=dict(links=links,stages=key(ctx["stages"]),isolated=isolated)
    return m,name,actions,provenance,fixed,freeze,sdk if name!=OPEN else None


def plan(m,out,job,actions):
    """Supervisor materializes these exact source bytes and copies before any compile."""
    steps,material=[],{}
    def step(label,argv,env=job["env"],seconds=m.LIMIT):
        i=len(steps)
        steps.append(dict(label=label,cwd=str(ROOT),argv=list(map(str,argv)),env=env,seconds=seconds,rssMiB=m.RSS,
                          log=f"{i:05}.stdout",stderr=f"{i:05}.stderr"))
    step("search",job["argv"])
    if actions:
        step("observer-sdk",[m.LEAN,"-j1","--run",INSPECT,"--closure","Lean"],
             dict(job["env"],LEAN_PATH=m.SEARCH))
    for i,entry in enumerate(actions):
        work=out/f"unit-{i:04}"
        name=entry["root"]
        local=set(entry["units"])
        for mod,u in entry["units"].items():
            dest=work/module_file(mod)
            material[str(dest.relative_to(out))]=dict(copy=u["path"],sha256=u["sha256"])
        env=dict(job["env"],LEAN_PATH=str(work)+m.SEP+m.SEARCH)
        if entry["source"] is not None:
            need(name not in local,"aggregate root collision")
            local.add(name)
            obj=work/module_file(name)
            source=obj.with_suffix(".lean")
            code=entry["source"]
            material[str(source.relative_to(out))]=dict(text=code,sha256=c.digest(code.encode()))
            step("compile",[m.LEAN,"-j1","-DElab.async=false","-R",work,"-o",obj,source],env)
        for mod in local:
            need(not any(os.path.lexists(base/module_file(mod)) for base in m.CHAIN),"ambiguous local module "+mod)
        step("inspect",[m.LEAN,"-j1","--run",INSPECT,*sorted(local)],env)
        step("closure",[m.LEAN,"-j1","--run",INSPECT,"--closure",name],env)
        step("names",[m.LEAN,"-j1","--run",PROBE,name,*sorted(local)],env)
        step("fresh",[m.PREFIX/"bin/leanchecker","--fresh","-v",name],env,1800)
    return dict(material=material,commands=steps)


def dispatch(root,src,job,review,ctx,lo):
    m,name,actions,*_ = scope(root,src,job,review,ctx,lo)
    return plan(m,root/name,job,actions)


def inspect(out,plan,actions,lo,hi):
    """Retain exact files. No extra local object can be visible to the replay."""
    expected={"commands.json",*plan["material"]}
    for step in plan["commands"]:
        expected.update((step["log"],step["stderr"]))
    for i,u in enumerate(actions):
        if u["source"] is not None:
            expected.add(f"unit-{i:04}/"+module_file(u["root"]))
    dirs={"tmp",*(str(p) for rel in expected for p in Path(rel).parents if p!=Path("."))}
    need(out.resolve(strict=True)==out and out.is_dir(),"output path")
    known={*dirs,*expected}
    same(sorted(str(p.relative_to(out)) for p in out.rglob("*") if p!=out/"receipt.json"),sorted(known),"output tree")
    need(all((out/d).is_dir() and (out/d).resolve(strict=True)==out/d for d in dirs),"indirect stage")
    hashes={n:digest(canonical(out,n)) for n in expected}
    for n,record in plan["material"].items():
        same(hashes[n],record["sha256"],"staged bytes")
        if "copy" in record:
            same(digest(Path(record["copy"])),hashes[n],"compiled input")
    rows=read(out/"commands.json",hashes["commands.json"])
    steps=plan["commands"]
    costs=p.commands(steps,rows,hashes,lo,hi)
    for row in rows:
        need(0<row["peakKiB"]<=row["rssMiB"]*1024 and
             row["endNs"]-row["startNs"]<=row["seconds"]*10**9 and hashes[row["stderr"]]==c.digest(b""),
             "unexpected stage diagnostics or charge")
    return hashes,costs,p.read_logs(out,steps,hashes)



def compiler_inputs(m):
    """The independent build authority pins this once. No paths from the transcript."""
    sdk = {}
    for base in m.CHAIN:
        need(base.is_dir() and base.resolve(strict=True)==base,"SDK root")
        def failed(e):
            raise e
        for root,dirs,files in os.walk(base,onerror=failed):
            need(all(not (Path(root)/x).is_symlink() for x in dirs),"SDK symlink")
            for file in files:
                if re.search(r"\.olean(?:\..*)?$|\.(?:so|ir)$",file):
                    path=Path(root)/file
                    sdk[str(path)]=digest(path)
    need(sdk and str(m.PREFIX/"lib/lean/Lean.olean") in sdk,"Lean SDK")
    return dict(paths=list(map(str,m.CHAIN)),files=sdk,prepared=m.prepared(),
                observers={f:digest(ROOT/f) for f in (INSPECT,PROBE)})


def closure(text,work,local,sdk):
    """Resolve every actual loaded name. The local import list is exact and has no global aliases."""
    paths={}
    for line in text.splitlines():
        mod,path=line.split("\t")
        need(mod not in paths,"duplicate module")
        rel=module_file(mod)
        if mod in local:
            same(path,str(work/rel),"isolated object")
        else:
            candidates=[str(Path(base)/rel) for base in sdk["paths"] if str(Path(base)/rel) in sdk["files"]]
            same(candidates,[path],"SDK resolution")
        paths[mod]=path
    need(paths and set(local)<=paths.keys(),"missing closure members")
    return paths


def inspect_units(lines,work,entry):
    expected = dict(entry["units"])
    if entry["source"] is not None:
        expected[entry["root"]]=dict(constants=0,imports=sorted(set(entry["targets"])|{"Init"}))
    remaining=sorted(expected)
    for mod,line in zip(remaining,lines.splitlines(),strict=True):
        name,path,count,imports=line.split("\t")
        same([name,path,count,sorted(set(imports.split()))],
             [mod,str(work/module_file(mod)),str(expected[mod]["constants"]),expected[mod]["imports"]],
             "local inventory")
    return expected


def named(lines,paths,local,root,claims):
    import json
    graphs,counts,payloads={}, {}, {}
    for line in lines.splitlines():
        row=json.loads(line)
        need(type(row) is list and row and row[0] in ("module","slot"),"unexpected observation")
        if row[0]=="module":
            _,name,direct=row
            need(name in paths and name not in graphs and type(direct) is list
                 and all(x in paths for x in direct),"unknown imports")
            graphs[name]=dict(imports=sorted(set(direct)))
        else:
            _,mod,i,n,owner,kind=row
            need(mod in graphs and owner in paths and type(i) is int and i>=0 and
                 isinstance(n,str) and n and kind in ("theorem","axiom","definition","opaque","structural"),
                 "bad physical occurrence")
            if mod in local:
                same(i,counts.get(mod,0),"local slot coverage")
                counts[mod]=i+1
                need(kind!="axiom","local axiom")
            payloads.setdefault(n,[]).append([mod,i,kind,owner])
    same(sorted(graphs),sorted(paths),"closure")
    same(target(root,graphs),graphs,"unrelated module")
    for mod,u in local.items():
        same([graphs[mod]["imports"],counts.get(mod,0)],[u["imports"],u["constants"]],"module data")
    aliases={}
    for n,rows in payloads.items():
        origins={r[0] for r in rows}
        need(origins.intersection(local) and len(origins)==len(rows),"nonlocal or repeated local slot")
        owners={r[3] for r in rows}
        need(len(owners)==1 and owners<=origins,"resolution mismatch")
        if len(rows)>1:
            aliases[n]=rows
    for n in claims:
        need(n in payloads and n not in aliases and payloads[n][0][0] in local,"absent or aliased claim "+n)
    return dict(claims=claims,slots=sum(counts.values()),aliases=aliases,imports=key(graphs))


def verify(m,out,sdk,entries,logs):
    same(logs[0],m.SEARCH+"\n","Lean path")
    if not entries:
        same(len(logs),1,"one opening acknowledgement")
        return []
    imports=closure(logs[1],None,{},sdk)
    need("Lean" in imports,"observer import")
    done=[]
    i=2
    for j,entry in enumerate(entries):
        work=out/f"unit-{j:04}"
        if entry["source"] is not None:
            same(logs[i],"","aggregate compiler")
            i+=1
        direct,loaded,observer,ack=logs[i:i+4]
        i+=4
        local=inspect_units(direct,work,entry)
        paths=closure(loaded,work,local,sdk)
        claims=entry.get("claims",[])
        result=named(observer,paths,local,entry["root"],claims)
        same(ack,"replaying "+entry["root"]+" with --fresh\n","fresh acknowledgement")
        done.append(dict(root=entry["root"],plan=key(entry),closure=key(paths),**result))
    same(len(logs),i,"fresh event count")
    return done


def request(root,src,job,review,ctx,lo,until):
    """Request prepared only after independently reading all fixed checks. No values as input."""
    m,name,units,origin,fixed,freeze,_=scope(root,src,job,review,ctx,lo)
    need(name==OPEN and not units,"only at opening")
    recipe=plan(m,root/name,job,units)
    hashes,costs,logs=inspect(root/name,recipe,units,lo,until)
    verify(m,root/name,None,units,logs)
    return dict(schema=SCHEMA+"/request",review=review,revision=src["commit"],command=key(job),
                freeze=key(freeze),fixed=fixed,artifacts=key(hashes),after=costs["intervals"][-1]["endNs"],
                closed=key(origin))


def opened(m,freeze,fixed,req,grant,hi):
    """The source of entropy, disclosure time and completeness need external authentication."""
    fields(grant,"schema request issued values")
    same([grant["schema"],grant["request"]],[SCHEMA+"/grant",key(req)],"opening authorization")
    need(type(grant["issued"]) is int and req["after"]<grant["issued"]<hi,"early or late opening")
    result=dict(schema=m.SCHEMA+"/open",freeze=key(freeze),fixed=fixed,seeds=grant["values"],endNs=hi)
    for mode,stamp in fixed.items():
        m.opening(freeze,result,mode,dict(sha256=stamp["receipt"],endNs=stamp["endNs"]))
    return result


def supervisor(root,src,job,review,ctx,lo,hi,grant):
    m,name,actions,origin,fixed,freeze,sdk=scope(root,src,job,review,ctx,lo)
    out=root/name
    recipe=plan(m,out,job,actions)
    hashes,costs,logs=inspect(out,recipe,actions,lo,hi)
    audited=verify(m,out,sdk,actions,logs)
    if name==OPEN:
        req=request(root,src,job,review,ctx,lo,hi)
        result=dict(request=key(req),grant=key(grant),opened=opened(m,freeze,fixed,req,grant,hi))
    else:
        need(grant is None,"unexpected disclosure")
        result=dict(groups=[key(v) for v in actions],audited=audited,
                    aliases=sum(len(v["aliases"]) for v in audited))
        if name==ROOTS:
            result.update(origins=[r["origins"] for r in actions])
        else:
            result.update(aggregates=actions)
    same(key(inspect(out,recipe,actions,lo,hi)[0]),key(hashes),"changed products")
    m.sources(src)
    m.seal(src,review,freeze)
    if sdk:
        same(key(compiler_inputs(m)),ctx["sdk"],"SDK drift")
    return dict(schema=SCHEMA,stage=name,command=key(job),review=review,revision=src["commit"],tree=src["tree"],
                **origin,startNs=lo,endNs=hi,exit=0,artifacts=key(hashes),commands=hashes["commands.json"],
                costs=costs,result=result)


def check(root,src,job,review,before,ctx,grant):
    name,=job["keys"]
    need(name in KEYS,"owner")
    path=canonical(root/name,"receipt.json")
    lo,hi=before["startNs"],before["endNs"]
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"owner stamp")
    receipt=read(path,before["sha256"])
    same(receipt,supervisor(root,src,job,review,ctx,lo,hi,grant),"reconstructed close")
    same(digest(path),before["sha256"],"changed receipt")
    need(receipt["result"].get("aliases",0)==0,"independent duplicate-payload proof required")
    return dict(**receipt,status="checked-observations",acceptance=False,newBodyCredits=0,observation=before["sha256"])
