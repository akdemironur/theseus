"""Evidence gates for current and enclosing workers. No child-process API."""
import json
from pathlib import Path
import re
from collections import Counter

import b1_icontrol as x
from b1_icontrol import apps,c,a,e,key,same,need

COMPANIONS = (".olean.private",".olean.server",".ir",".ir.sig")
EXTERNAL = {"Init","Std","Lean","Lake","Batteries","Qq","Iris"}
def sha(data):
    return c.digest(data)


def envelope(k,run,part,raw):
    """Each local alias has one and only one current or preceding input."""
    item=run["item"]
    loc=part["name"]
    order=part["order"]
    same(sorted(raw),sorted([*part["units"],*part["copies"]]),"native products "+k)
    native={}
    for name,unit in part["units"].items():
        src = run["before"] if loc=="seed" or (loc=="current" and name=="InvPrevious") else item
        text=raw[name]
        if name=="InvPrevious":
            original=src["translations"][0]
            same(unit,dict(original,module=name,program="Pair.previous"),"alias input")
            native[name]=c.translation_envelope(unit,text,src["files"],"Pair.previous")
        else:
            need(unit in src["translations"] and name in order,"unreviewed current module")
            native[name]=c.native_text(unit,text,src["files"])
    return native


def reports(run,part,logs):
    """Observe each named module, including silent policy checks and audits."""
    loc=part["name"]
    same(sorted(logs),sorted(part["order"][:-1]),"module stdout inventory")
    for m in (*part["units"],*part["copies"]):
        same(logs[m],"","unexpected native compile output "+m)
    if loc in ("parent","comparison"):
        return run[loc]["reports"]
    item=run["before"] if loc=="seed" else run["item"]
    claims={}
    for name,text in logs.items():
        if name in part["units"] or name in ("InvArmPolicy","InvArmAudit","InvFreshAudit"):
            same(text,"","unexpected output "+name)
        elif name=="InvArm":
            a.arm_output(run["row"],text)
            claims[name]=run["row"]["reports"]
        elif loc=="seed":
            names=["Version."+n for n in re.findall(r"^#print axioms (\S+)$",part["sources"][name+".lean"],re.M)]
            lines=text.splitlines()
            if name=="InvPolicy":
                need(len(lines)>=2,"missing seed policy")
                same(lines.pop(0),"getter provider fallback with rules []","seed instance")
                c.diagnostic(item,name,lines.pop(0))
            same(lines,[f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names],
                 "seed reports "+name)
            claims[name]=names
        else:
            claims[name]=c.output(item,name,text)["roots"]
    return claims


def reachable(inputs,graph):
    todo=list(inputs)
    seen=set()
    while todo:
        n=todo.pop()
        if n not in seen:
            need(n in graph,"missing declaration "+n)
            seen.add(n)
            todo.extend(graph[n][-1])
    return seen


def inspect(part,claims,text,installed):
    """Read the exact output protocol of the public invocation probe."""
    modules,graph,attrs,aliases,labels={},{},[],[],[]
    count=None
    for line in text.splitlines():
        row=json.loads(line)
        need(type(row) is list and row,"unexpected trace record")
        tag,*fields=row
        if tag=="module":
            name,imports=fields
            need(name not in modules and type(imports) is list and all(type(n) is str for n in imports),"module trace")
            modules[name]=imports
        elif tag=="decl":
            name,owner,kind,private,start,end,types,values=fields
            need(type(name) is str and name and name not in graph and owner in modules and
                 kind in ("theorem","opaque","definition","structural") and type(private) is bool and
                 type(start) is type(end) is int and 0<=start<=end,"declaration trace")
            need(all(type(ns) is list and all(type(n) is str and n for n in ns)
                     for ns in (types,values)),"term edges")
            graph[name]=(owner,kind,private,sorted(types),sorted(values),sorted(set(types+values)))
        elif tag=="register":
            need(len(fields)==3 and all(type(n) is str for n in fields),"registration")
            attrs.append(tuple(fields))
        elif tag=="key":
            label,=fields
            labels.append(label)
        elif tag=="copy":
            mod,n,owner,identical,deps=fields
            need(count is None and mod in modules and mod!=owner and type(identical) is bool and
                 type(deps) is list and all(type(d) is str for d in deps),"invalid theorem copy")
            aliases.append((mod,n,owner,identical,sorted(deps)))
        elif tag=="copies":
            total,=fields
            need(count is None and type(total) is int and total==len(aliases),"theorem copy count")
            count=total
        else:
            raise ValueError("unknown proof query row")
    local=set(part["order"][:-1])
    expected={m for m in installed if m!=x.TRACE and m.split(".")[0] not in EXTERNAL}
    same(sorted(modules),sorted(expected),"queried import closure")
    need(local<=modules.keys() and attrs and len(set(attrs))==len(attrs) and
         all(tag[2] in graph for tag in attrs),"missing registration payload")
    for name in local:
        src=part["sources"].get(name+".lean",x.HEAD)
        imports=re.findall(r"^import (\S+)$",src,re.M)
        same([n for n in modules[name] if n not in ("Init","Init.Prelude")],imports,"module imports "+name)
    need(all(set(deps[-1])<=graph.keys() for deps in graph.values()),"open dependency graph")
    roots={n:m for m,ns in claims.items() for n in ns}
    need(roots and len(roots)==sum(map(len,claims.values())),"missing or duplicate named roots")
    for name,mod in roots.items():
        need(name in graph and graph[name][0]==mod,"unbound named root "+name)
    reachable_roots=reachable(roots,graph)
    need(count==len(aliases)==len({(m,n) for m,n,*_ in aliases}),"theorem copy inventory")
    registrations={d[2] for d in attrs}
    for mod,n,owner,identical,deps in aliases:
        need(n in graph and graph[n][:2]==(owner,"theorem") and owner in modules and
             n not in registrations and n not in roots and set(deps)<=graph.keys(),"unbound theorem copy "+n)
        if identical:
            same(deps,graph[n][4],"copy body dependencies "+n)
        elif n in reachable_roots:
            raise ValueError("different body for reached theorem "+n)
    # Compare explicit current outcomes separately from the possibly different arm proof.
    direct=[n for n,m in roots.items() if m!="InvArm"]
    used=reachable(direct,graph)
    if part["name"]=="current":
        need(all(graph[n][0] not in {"GetterPlan","InvPrevious","InvArm"} for n in used),
             "prior getter dependency in a direct proof")
    if part["name"] in ("seed","current") and "InvPrevious" not in local:
        need("GetterPlan" not in modules, "unexpected prior comparison support")
    return dict(roots=roots, direct=key({n:graph[n] for n in used}),declarations=len(graph),
                dependencies=len(reachable_roots),closure=key(modules),registry=key([attrs,labels]),
                aliases=aliases,raw=sha(text.encode()))


def prior(run):
    role=run["row"]["role"]
    return role["predecessor"] if run["row"]["cacheInput"] else None


def check_parent(plan,k,part,raw,logs,standalone,previous):
    run=plan.runs[k]
    extra=part["name"]=="comparison"
    w=run[part["name"]]
    files=plan.bundle[1]["edit-a","independent"]["files"]
    expected={n:v for n,v in part["sources"].items() if n!=x.TRACE+".lean"}
    native=e.check_native(files,run["item"],plan.consumer,standalone,raw,supplement=extra,
                          earlier=previous if w["priorModules"] else None)
    seal=e.check_projection(files,run["item"],plan.consumer,expected,logs,supplement=extra)
    same(seal,e.descriptor(w)["seal"],"projected source")
    return dict(seal=seal,native=native,claim=w["claim"],reports=w["reports"])


def merge(plan,observed):
    """Join the independently read stamped records. No sibling proof becomes a worker input."""
    same(list(observed),list(plan.jobs),"complete ordered observation scope")
    roles=[]
    current=[]
    seeds={}
    end=0
    for k,r in plan.runs.items():
        value=observed[k]
        need(0<=end<=value["startNs"]<value["endNs"],"overlapping execution")
        end=value["endNs"]
        same([value["key"],value["owner"]],[k,r["owner"]],"worker material")
        same(list(value["layers"]),[l["name"] for l in r["stack"]],"all layers")
        row=r["row"]
        stamp=value["layers"]
        get=stamp["current"]
        main=r["work"]["units"][0]["module"]
        direct=stamp["parent"]
        extra=stamp.get("comparison")
        same([direct["parent"]["seal"],direct["parent"]["claim"],direct["parent"]["reports"]],
             [e.descriptor(r["parent"])["seal"],r["parent"]["claim"],r["parent"]["reports"]],"enclosing outcome")
        same(direct["parent"]["native"]["standalone"],get["native"][main],"parent/current mismatch")
        if extra:
            same([extra["parent"]["seal"],extra["parent"]["claim"],extra["parent"]["native"]["standalone"]],
                 [e.descriptor(r["comparison"])["seal"],r["comparison"]["claim"],get["native"][main]],"replay outcome")
        current.append(dict(key=k,program=row["program"],claim=a.claim(row),native=get["raw"],stdout=get["logs"]))
        same(get["policy"],row["expected"]["currentTable"],"current policy")
        role=row["role"]
        old=None
        if "seed" in stamp:
            old=stamp["seed"]
            seeds[k]=old["raw"][main]
        elif prior(r):
            old=observed[prior(r)]["layers"]["current"]
        if old:
            same(old["policy"],row["expected"]["priorTable"],"adjacent registration order")
            if r["work"]["previous"]:
                same(a.contents(old["native"][main]),a.contents(get["native"]["InvPrevious"]),"adjacent payload")
            else:
                same(row["proposal"],"span-miss","prior stamp without prior import")
        same(value["earlier"],observed[prior(r)]["stamp"] if prior(r) else None,"earlier stamped owner")
        if extra and r["comparison"]["priorModules"]:
            captured=observed[prior(r)]["layers"]["parent"]
            same(extra["parent"]["native"]["alias"],captured["parent"]["native"]["alias"],"moved capture")
            same(extra["objects"]["InvPreviousReset"]["source"],
                 captured["objects"]["InvPreviousReset"]["source"],"capture definition")
        same(fresh_tuple(value),fresh_tuple(observed[role["comparator"]]),"fresh parent and direct dependency comparison")
        roles.append(dict(key=k,route=row["proposal"],comparison=bool(extra),endpoint=row["target"],
                          parent=direct["parent"]["claim"],elapsedNs=value["endNs"]-value["startNs"],
                          earlier=value["earlier"],stamp=value["stamp"]))
    result=a.compare_current(plan.bundle,current,seeds)
    same([x["key"] for x in result["compared"]],list(plan.jobs),"checked getter scope")
    return dict(records=roles, getterComparison=key(result), routes=dict(Counter(r["route"] for r in roles)),
                status="development-only",bound=[],acceptance=False)


def fresh_tuple(record):
    x=record["layers"]
    return [x["current"]["terms"]["direct"],x["parent"]["terms"]["direct"],
            x["parent"]["logs"],x["parent"]["parent"]]


def evidence(folder,step,lo,hi,status):
    """Capture a b1_apps-compatible event with artifacts relative to a named layer."""
    files=["logs/"+step["name"]+"."+s for s in ("stdout","stderr","rss")]
    if step["artifact"]:
        files.append(step["artifact"])
    return dict(step=step,startNs=lo,endNs=hi,exit=status,
                files={n:sha(apps.direct(folder/n).read_bytes()) for n in files if (folder/n).exists()})


def setup(plan,prepared,first_ns):
    """Pinned project SDK plus independently sealed, charged, public flat support."""
    same(sorted(prepared),sorted(["sdk","finishedNs","support","preparation"]),"support fields")
    c.pin(prepared["preparation"])
    need(type(prepared["finishedNs"]) is int and 0<prepared["finishedNs"]<=first_ns,"late preparation")
    sdk=prepared["sdk"]
    apps.setup(plan.src,sdk)
    for tool in (apps.PREFIX/"bin/lake",):
        same(sha(tool.resolve(strict=True).read_bytes()),sdk["tools"][str(tool)],"nested tool")
    paths=prepared["support"]
    root=plan.root/"invalidation-support"/"lib"
    allowed={m.replace(".","/")+ext for m in (*x.NATIVE,*x.SUPPORT) for ext in (".olean",*COMPANIONS)}
    required={m.replace(".","/")+".olean" for m in (*x.NATIVE,*x.SUPPORT)}
    need(required<=paths.keys()<=allowed,"support roster")
    apps.exact(root,paths)
    for path,pin in paths.items():
        same(sha(apps.direct(root/path).read_bytes()),c.pin(pin),"support drift "+path)


def closure(plan,prepared,part,here,raw):
    """Check ReplayInventory paths. No cross-worker module may be resolved."""
    seen={}
    from b1_isupport import restrict_layer, view, STAGE
    support=plan.root/STAGE/view(part)
    for line in raw.splitlines():
        name,path=line.split("\t")
        need(name not in seen and re.fullmatch(r"[A-Za-z0-9_'.]+",name),"duplicate import or invalid name")
        fname=name.replace(".","/")+".olean"
        if name in part["order"]:
            same(path,str(here/fname),"local object "+name)
        elif name in x.SUPPORT or name in x.NATIVE:
            same(path,str(support/fname),"support import "+name)
            same(sha(apps.direct(Path(path)).read_bytes()),prepared["support"][fname],"support view")
        elif name.startswith("Theseus."):
            same(path,str(plan.root/STAGE/"sdk"/fname),"project import "+name)
            same(sha(apps.direct(Path(path)).read_bytes()),prepared["sdk"]["modules"][name],"project object")
        else:
            need(name.split(".")[0] in EXTERNAL and any(str(p/fname)==path for p in apps.CHAIN[1:]),
                 "unapproved import "+name)
            need(Path(path).resolve(strict=True)==Path(path),"indirect import")
        seen[name]=path
    need(set(part["order"]+part["support"]+["Init"])<=seen.keys(),"incomplete imported workers")
    restrict_layer(plan,part,seen)
    return seen


def event_gate(step,record,previous,hi,stdout,stderr,rss):
    start,end=record["startNs"],record["endNs"]
    need(type(start) is type(end) is int and previous<=start<end<=hi and
         end-start<=step["seconds"]*10**9,"clock "+step["name"])
    same([record["step"],record["exit"]],[step,0],"attempt or command changed")
    need(not stderr and re.fullmatch(rb"[1-9]\d*\n",rss),"unexpected diagnostics or RSS")
    need(not re.search(rb"error:|sorryAx|uses .sorry.|Lean\.ofReduceBool",stdout),"unapproved diagnostics")
    return dict(elapsedNs=end-start,peakKiB=int(rss),raw=key(record))


def inspect_part(plan,k,part,folder,prepared,logs,raw,previous):
    loc=part["name"]
    here=folder/loc
    run=plan.runs[k]
    need(len(logs)==len(part["order"])+2+2*len(part["units"]),"layer command count")
    same(sorted(logs["kernel"].splitlines()),sorted("replaying "+m for m in part["order"]),"named replay")
    paths=closure(plan,prepared,part,here,logs["closure"])
    native=envelope(k,run,part,raw)
    for name,unit in part["units"].items():
        for mode in ("write-","read-"):
            same(logs[mode+name],f"Checked {unit['source']} as {unit['program']} in {here/(name+'.lean')}\n",
                 "native acknowledgement")
    outputs={n:logs[n] for n in part["order"][:-1]}
    claims=reports(run,part,outputs)
    graph=inspect(part,claims,logs[x.TRACE],paths)
    data=dict(native=native,logs=outputs,terms=graph,visibility=key(paths))
    if loc in ("parent","comparison"):
        standalone=apps.direct(folder/"current"/(run["parent"]["units"][0]["module"]+".lean")).read_bytes().decode()
        data["parent"]=check_parent(plan,k,part,raw,{n:outputs[n] for n in claims},standalone,previous)
    else:
        data.update(raw=raw,policy=a.policy(run["before" if loc=="seed" else "item"]))
    return data


def check_role(plan,k,prepared,records,lo,hi,old,reading):
    run=plan.runs[k]
    folder=plan.root/plan.jobs[k]["output"]
    expected=x.render(run)
    for path,text in expected.items():
        same(apps.direct(folder/path).read_bytes().decode(),text,"staged input "+path)
    accepted=set(expected)
    clock=lo
    events={}
    logs={p["name"]:{} for p in run["stack"]}
    for step,rec in zip(x.specs(plan,k),records,strict=True):
        tag=step["name"]
        loc,name=tag.split("-",1)
        data=[apps.direct(folder/"logs"/(tag+"."+s)).read_bytes() for s in ("stdout","stderr","rss")]
        events[tag]=event_gate(step,rec,clock,hi,*data)
        same(rec,evidence(folder,step,rec["startNs"],rec["endNs"],0),"artifact identity")
        need(len(rec["files"])==3+int(bool(step["artifact"])),"event file count")
        accepted.update(rec["files"])
        logs[loc][name]=data[0].decode()
        clock=rec["endNs"]
    layers={}
    for part in run["stack"]:
        loc=part["name"]
        here=folder/loc
        raw={}
        for name in (*part["units"],*part["copies"]):
            f=loc+"/"+name+".lean"
            accepted.add(f)
            text=apps.direct(folder/f).read_bytes().decode()
            if name in part["copies"]:
                original=folder/part["copies"][name]/(name+".lean")
                same(text,apps.direct(original).read_bytes().decode(),"changed translation copy")
            raw[name]=text
        prev=None
        if loc=="comparison" and run[loc]["priorModules"]:
            need(old is not None,"missing earlier capture")
            prev=old["layers"]["current"]["raw"]["InvB"]
        layer=inspect_part(plan,k,part,folder,prepared,logs[loc],raw,prev)
        objects={}
        for m in part["order"]:
            with apps.direct(here/(m+".olean")).open("rb") as stream:
                same(stream.read(14).hex(),b"olean\x04\x014.37.1\0".hex(),"Lean object version "+m)
            entries={}
            for ext in (".olean",*COMPANIONS):
                f=loc+"/"+m+ext
                if (folder/f).exists():
                    entries[ext]=sha(apps.direct(folder/f).read_bytes())
                    accepted.add(f)
            objects[m]=dict(source=sha(apps.direct(here/(m+".lean")).read_bytes()),files=entries)
        layers[loc]=dict(layer,objects=objects)
    payloads={}
    for f in expected:
        if f.endswith("/lakefile.toml"):
            p=Path(f).parent/"lake-manifest.json"
            if (folder/p).exists():
                data=apps.direct(folder/p).read_bytes()
                same(apps.parse(data)["packages"],[],"unexpected native packages")
                payloads[str(p)]=sha(data)
                accepted.add(str(p))
    if reading:
        accepted.add("receipt.json")
    apps.exact(folder,accepted)
    return dict(layers=layers,lake=payloads,events=events)


def summary(view):
    # Keep raw term tables and compiler logs in files rather than duplicating them in receipts.
    return dict(layers={n:key(v) for n,v in view["layers"].items()},lake=view["lake"],events=view["events"])


def seal(plan,k,pin,prepared,lo,hi,records,old,view):
    same(old is not None,bool(prior(plan.runs[k])),"same-arm predecessor")
    return dict(schema=x.VERSION,review=c.pin(pin),setup=key(prepared),command=key(plan.jobs[k]),key=k,
                owner=plan.runs[k]["owner"],startNs=lo,endNs=hi,earlier=old["stamp"] if old else None,
                steps=records,view=summary(view),resolution=resolution(plan.runs[k],prepared,view),acceptance=False)


def verify_stamp(job,raw,stamp,last):
    lo,hi=stamp["startNs"],stamp["endNs"]
    need(type(lo) is type(hi) is int and 0<lo<hi and lo>=last,"role clock")
    same(stamp,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=sha(raw)),"supervisor stamp")
    return lo,hi


def one(plan,k,pin,prepared,stamp,last,old):
    job=plan.jobs[k]
    path=plan.root/job["output"]/"receipt.json"
    raw=apps.direct(path).read_bytes()
    lo,hi=verify_stamp(job,raw,stamp,last)
    data=apps.parse(raw)
    records=data["steps"]
    view=check_role(plan,k,prepared,records,lo,hi,old,True)
    expected=seal(plan,k,pin,prepared,lo,hi,records,old,view)
    same(_read(data["resolution"],expected["resolution"]),None,"revalidated descriptor")
    need(c.encode(expected)+b"\n"==raw and path.read_bytes()==raw,"stale or noncanonical receipt")
    return dict(key=k,owner=expected["owner"],stamp=stamp["sha256"],earlier=expected["earlier"],
                startNs=lo,endNs=hi,**view)


def previous(plan,k,stamps,pin,prepared,lo):
    """Bind the immediate nonfresh predecessor, including span-only misses.

    The producer reads data from stamped records. The independent full-series
    consumer later reconstructs every slot from the raw bytes.
    """
    last=0
    old=prior(plan.runs[k])
    result=None
    for name,stamp in zip(list(plan.jobs)[:len(stamps)],stamps,strict=True):
        job=plan.jobs[name]
        same([stamp["command"],stamp["exit"]],[key(job),0],"earlier owner")
        need(type(stamp["startNs"]) is type(stamp["endNs"]) is int and
             last<=stamp["startNs"]<stamp["endNs"]<=lo,"earlier barrier")
        if name==old:
            path=plan.root/job["output"]
            raw=apps.direct(path/"receipt.json").read_bytes()
            start,end=verify_stamp(job,raw,stamp,last)
            receipt=apps.parse(raw)
            run=plan.runs[name]
            same([receipt[f] for f in ("schema","owner","key","review","setup","startNs","endNs")],
                 [x.VERSION,run["owner"],name,pin,key(prepared),start,end],"historical identity")
            unit=run["item"]["translations"][0]
            main=unit["module"]
            text=apps.direct(path/"current"/(main+".lean")).read_bytes().decode()
            actual=c.native_text(unit,text,run["item"]["files"])
            event,=[s for s in receipt["steps"] if s["step"]["name"]=="current-read-"+main]
            same(event["files"]["current/"+main+".lean"],actual["source"],"changed earlier payload")
            before=dict(policy=a.policy(run["item"]),raw={main:text},native={main:actual})
            result=dict(stamp=stamp["sha256"],layers={"current":before})
        last=stamp["endNs"]
    same(result is not None,old is not None,"missing earlier stamp")
    return result


def precheck(plan,k,record,old):
    run=plan.runs[k]
    get=record["layers"]["current"]
    main=run["item"]["translations"][0]["module"]
    anchor=old["layers"]["current"] if old else record["layers"].get("seed")
    if run["work"]["previous"]:
        need(anchor is not None,"unverified alias")
        same(a.contents(get["native"]["InvPrevious"]),a.contents(anchor["native"][main]),"adjacent raw import")
        same(anchor["policy"],run["row"]["expected"]["priorTable"],"earlier registry")
    elif run["row"]["proposal"]=="span-miss":
        same(run["work"]["span"],[a.spans(run[t])["getter"] for t in ("before","item")],"span evidence")
    else:
        same(run["row"]["proposal"],"reconstruct","missing candidate input")


def prices(plan,prepared,observed,accounting):
    """Command wall and RSS are exact. Optional finer leaves must have independent instrumentation."""
    details=[]
    for k,r in observed.items():
        leaves=r["events"]
        elapsed=r["endNs"]-r["startNs"]
        grouped=Counter()
        for tag,value in leaves.items():
            grouped[tag.split("-",1)[0]]+=value["elapsedNs"]
        rest=elapsed-sum(grouped.values())
        need(rest>=0,"overlapping costs")
        details.append(dict(key=k,elapsedNs=elapsed,byLayerNs=dict(grouped),otherNs=rest,
                            rssKiB=max(o["peakKiB"] for o in leaves.values()),
                            termCensus={n:layer["terms"]["dependencies"] for n,layer in r["layers"].items()}))
    external=None
    if accounting is not None:
        # CPU and heartbeats cannot be recovered from elapsed time. Admit only
        # independently authenticated whole-owner ledgers on these exact stamps.
        same(len(accounting),len(details),"accounting owners")
        logs=[]
        for (k,record),att in zip(observed.items(),accounting,strict=True):
            same(sorted(att),["ledger","stamp"],"meter fields")
            same(att["stamp"],record["stamp"],"meter attachment")
            log=att["ledger"]
            same(log["key"],k,"meter order")
            edge=record["startNs"]
            for event in log["events"]:
                same(event["startNs"],edge,"unpriced interval")
                edge=event["endNs"]
            same(edge,record["endNs"],"meter endpoint")
            logs.append(log)
        external=a.review_costs(plan.bundle,logs)
        need(all(not v["chargeGaps"] and not v["unmeasured"] and not v["failed"] and v["counters"]["failures"]==0
                 for v in external["records"]),"incomplete first-attempt cost coverage")
    return dict(setupNs=prepared["sdk"]["elapsedNs"],workers=details,external=external,
                unresolved=[] if external else ["exclusive CPU, heartbeats and adjacent counters",*c.CHARGE])


def resolution(run,prepared,view):
    layer=view["layers"]["current"]
    main=run["item"]["translations"][0]["module"]
    payload=layer["native"][main]
    return dict(include=run["item"]["translations"][0],order=layer["policy"],
                toolchain=c.pin(prepared["sdk"]["tools"][str(apps.LEAN)]),
                body=[payload["program"],payload["declarations"],payload["body"]],
                absence=run["item"]["translations"][1]["probes"])


def _read(receipt,current):
    """Conservative data prefilter. Positive equality never supplies a judgment."""
    for field in ("include","order","toolchain","body","absence"):
        if c.encode(receipt[field])!=c.encode(current[field]):
            return field
    return None


def controls(plan,prepared,observed):
    """Actual adverse Lean evidence where the decision admits a guard, plus separate receipt mutations."""
    from copy import deepcopy
    tool=c.pin(prepared["sdk"]["tools"][str(apps.LEAN)])
    checks=Counter()
    tested=[]
    for k,r in plan.runs.items():
        layer=observed[k]["layers"]["current"]
        request=resolution(r,prepared,observed[k])
        need(_read(request,request) is None,"rejected unchanged descriptor")
        missed=next(i for i,s in enumerate(request["absence"]) if not s[2])
        mutants=deepcopy(request)
        del mutants["absence"][missed]
        stale=deepcopy(request["include"])
        path=stale["order"][-1]
        stale["digests"][path]=key(["different-import",stale["digests"][path]])
        changes=[("include",stale),
                 ("order",[["preferred",request["order"][0][1]+1]]+request["order"]),
                 ("toolchain",("0" if tool[0]!="0" else "1")+tool[1:]),
                 ("body",[*request["body"][:2],key(["mutate",request["body"][2]])]),
                 ("absence",mutants["absence"])]
        for label,(field,mutant) in zip(c.CONTROLS,changes,strict=True):
            same(_read(dict(request,**{field:mutant}),request),field,"data challenge "+label)
            checks[label]+=1
        if "guard" in r["row"]["filters"]:
            need({"Version.Arm.nowPresent","Version.Arm.changedBody"}<=layer["terms"]["roots"].keys(),
                 "missing actual failed checks")
            tested.append(k)
    return dict(dataOnly=dict(checks),guardRefutations=tested)
