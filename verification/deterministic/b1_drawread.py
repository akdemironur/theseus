"""Generated positive inventories. Only reads direct, independently selected B1 products."""
from collections import Counter
import csv
from math import isfinite
from pathlib import Path
import re

from b1_apps import parse
from b1_coverage import key, need
from b1_current_build import digest, same, LEAN, prefix, snap

ROOT = snap.ROOT
MANIFEST = "verification/draws.tsv"
PIN = "ed07647d203fb69c2442406c94fde555723fd906f13add75a5863a17be39e1bd"
INSPECT = "scripts/ReplayInventory.lean"
CHECKER = "scripts/framework_replay.py"
SEEDS = {"20261218":6,"8731209":6,"20261219":3}
FRESH = 71849361
DRIVERS = dict(scalar="scalar_comparison", guard="guard_comparison", reverse="range_clients",
               selected="selected_clients", search="search_launch", fifo="fifo_launch")
GROUPS = tuple(DRIVERS)
SCALAR = ("reference","branch","framed","loop")
DENOM = dict(reference=17,branch=18,framed=17,loop=19,guard=17,reverse=20,queue=20,dynamic=21,
             unique=19,list=19,mini=19,history=19,refarray=20,search=23,ring=20,fifo=21)
PROVIDER = ("ImplementationInput RecoverContracts RecoverActivated RecoverLifecycle RecoverProvider "
            "CutScope CutMode CutThrough CutRoute CutApi CutImplementation BodyAudit")
TARGETS = {
    **dict.fromkeys(SCALAR,"Program Body Caller Facts Link Witness Audit"),
    "guard":"Program Use Trace CutOpen Link Witness LegacyData Comparison Audit",
    "reverse":"Program Body Use Linked Witness Audit LinkAudit Comparison",
    **dict.fromkeys(["queue","ring"],"Program Use Linked Witness Audit"),
    **dict.fromkeys(["unique","list"],"Program Open Link Witness Checks"),
    **dict.fromkeys(["history","mini"],"Program Caller Link Witness Audit"),
    **dict.fromkeys(["dynamic","refarray"],"Program Arguments Caller Link Witness Audit"),
    "search":"Program Caller Link Witness Audit Final",
    "fifo":"Program FifoContract FifoOpen FifoUse Link Witness Audit",
}
TARGETS["loop"] += " Increment"


def read(path):
    need(path.resolve(strict=True)==path and path.is_file() and path.stat().st_nlink==1,"indirect record")
    return parse(path.read_bytes())


def positive(n):
    return type(n) in (int,float) and isfinite(n) and n>0


def group(f):
    need(f in DENOM,"unsupported family")
    return "scalar" if f in SCALAR else f if f in DRIVERS else "selected"


def point(row):
    return ("edge-" if row["kind"]=="edge" else row["seed"]+":")+row["index"]


def manifest(src):
    path = ROOT/MANIFEST
    same([src["files"][MANIFEST]["sha256"],digest(path)],[PIN,PIN],"public denominator")
    with path.open() as fp:
        rows = list(csv.DictReader(fp, delimiter="\t"))
    same(dict(Counter(r["family"] for r in rows)), DENOM, "fixed families")
    need(len({(r["family"],point(r)) for r in rows})==309 and len({r["source_sha256"] for r in rows})==308
         and len({(r["family"],r["structure_sha256"]) for r in rows})==138,"draw identities")
    need(Counter((r["seed"],r["kind"]) for r in rows)==
         {("20261218","draw"):96,("8731209","draw"):96,("20261219","draw"):48,("20261219","edge"):69},
         "seed denominator")
    return rows


def coverage(frozen,rows):
    want = {(r["family"],point(r)):(r["source_sha256"],*[int(r[k]) for k in ("shape","n","k")])
            for r in frozen}
    got = Counter((r["family"],r["point"]) for r in rows)
    changes = []
    for r in rows:
        k = r["family"],r["point"]
        if k in want and want[k]!=(r["source_sha256"],*[r["case"][f] for f in ("shape","n","k")]):
            changes.append(k)
    missing,extra = sorted(set(want)-set(got)), sorted(set(got)-set(want))
    dup = sorted(k for k,n in got.items() if n>1)
    return dict(expected=len(want),observed=len(rows),missing=missing,extra=extra,duplicates=dup,
                changed=sorted(changes),by_family=dict(Counter(r["family"] for r in rows)),
                full=not (missing or extra or dup or changes))


def inputs(folder,launch):
    idx = folder/("inputs.json" if launch else "summary.json")
    index = read(idx)
    plan = index if launch else index["planned"]
    kind = "launch" if launch else "framework"
    need(type(plan) is list and plan and launch==(folder/"inputs.json").exists(),"positive job plan")
    header = dict(kind=kind,input=str(folder),input_sha256=digest(idx),planned=len(plan))
    if launch:
        header["results_sha256"] = digest(folder/"results.json")
        results = read(folder/"results.json")
        same(len(results),len(plan),"launch record count")
    dirs = {p.name for p in folder.iterdir() if p.name[0].isdigit() and p.is_dir()}
    rows = []
    for i,item in enumerate(plan):
        if launch:
            origin,pt,case = item
            if origin=="edge":
                pt = "edge-"+pt
        elif type(item) is dict:
            case,pt = item["case"],item["point"]
        else:
            case,pt = item[:2]
        f = case["family"]
        need(f in TARGETS,"unknown family")
        name = f"{i:03d}"
        if name not in dirs:
            name += "-"+f
        need(name in dirs,"missing case")
        if launch:
            same(read(folder/name/"manifest.json"),results[i],"manifest mismatch")
        rows.append(dict(directory=name,case=case,point=pt,family=f))
    same(sorted(dirs),sorted(r["directory"] for r in rows),"unplanned case")
    return header,rows


def module_groups(f,launch):
    if launch:
        mods = "Client Audit" + ("" if f in (*SCALAR,"guard") else " "+f.capitalize()+"Open")
        return [(False,"after",mods)] + ([(True,"new","GuardFamily")] if f=="guard" else [])
    return [(False,"",TARGETS[f])] + ([(True,"provider",PROVIDER)] if f=="guard" else [])


def products(folder,row,launch):
    base = folder/row["directory"]
    label = "manifest" if launch else "selection" if (base/"selection.json").exists() else "result"
    file = base/(label+".json")
    r = read(file)
    need("error" not in r and r["stage"] in ("pass","complete") and
         (not launch or r["after"]=="pass"),"failed proof")
    pt = ("edge-" if r.get("kind")=="edge" else "")+r["point"]
    same([r["case"],pt],[row["case"],row["point"]],"case and point")
    cpp = digest(base/"case.cpp")
    same(cpp,r.get("source_sha256",r.get("source",r.get("sha256"))),"case source")
    objects = {}
    for common,subdir,names in module_groups(row["family"],launch):
        path = (folder if common else base)/subdir
        check = r
        if subdir=="provider":
            check = read(folder/"summary.json")["provider"]
            same(check["stage"],"pass","guard provider")
        same(sorted(p.stem for p in path.glob("*.olean")),sorted(names.split()),"module set")
        for name in names.split():
            need(name not in objects and not list(path.glob(name+".olean.*")),"duplicate or split module")
            source,obj = path/(name+".lean"),path/(name+".olean")
            data = dict(directory=str(path.relative_to(folder)),source_sha256=digest(source),
                        olean_sha256=digest(obj),bytes=obj.stat().st_size)
            need(data["bytes"]>0,"empty object")
            for k,p in (("source_sha256",source),("olean_sha256",obj)):
                if "artifacts" in r:
                    same(r["artifacts"][p.name],data[k],"stale artifact")
                cmd = check.get("commands",{}).get(name,{})
                if k in cmd:
                    same(cmd[k],data[k],"recompiled object")
            if name in r.get("modules",{}):
                same(r["modules"][name],data["source_sha256"],"stale source")
            objects[name] = data
    return dict(source_sha256=cpp,record_sha256=digest(file),modules=sorted(objects),files=objects)


def inventory(lines,folder,modules):
    graph = {}
    for line in lines:
        mod,path,count,imports = line.split("\t")
        need(mod in modules and mod not in graph and path==str(folder/(mod+".olean"))
             and re.fullmatch(r"0|[1-9][0-9]*",count),"invalid module resolution")
        graph[mod] = dict(constants=int(count),imports=sorted(set(imports.split())))
    same(sorted(graph),modules,"object coverage")
    external = sorted({m for data in graph.values() for m in data["imports"]}-set(modules))
    need(all(re.fullmatch(r"(?:Lean|Init|Std|Iris|Theseus)(?:\.[A-Za-z_][A-Za-z_0-9]*)*",n) for n in external),
         "unapproved external")
    return graph,external


def child(out,name,command,record):
    path = out/(name+".log")
    need(positive(record["wall_s"]) and type(record["peak_kib"]) is int and record["peak_kib"]>=0,
         "inner resource record")
    same(record,dict(log=path.name,command=list(map(str,command)),status=0,log_sha256=digest(path),
                     wall_s=record["wall_s"],peak_kib=record["peak_kib"]),"child command")
    return path.read_text().splitlines()


def path_roots():
    paths = [ROOT/".lake/packages"/p/".lake/build/lib/lean" for p in ("batteries","Qq","iris/Iris")]
    return {"Batteries":paths[0],"Qq":paths[1],"Iris":paths[2],
            "Theseus":ROOT/".lake/build/lib/lean","system":prefix()/"lib/lean"}


def report(out,mode):
    data = read(out/"summary.json")
    roots = path_roots()
    paths = data["lean_path"].split(":")
    same(sorted(paths),sorted(map(str,roots.values())),"project path roster")
    need(positive(data["wall_s"]),"missing elapsed time")
    common = dict(schema=1,mode=mode,complete=True,failures=[],seconds=240 if mode=="cases" else 1800,
                  rss_mib=0,threads=1,lean_path=data["lean_path"],toolchain=LEAN,
                  script_sha256=digest(ROOT/CHECKER),inspector_sha256=digest(ROOT/INSPECT),wall_s=data["wall_s"])
    return data,common


def cases(out,folder,launch,expected,stdout):
    data,common = report(out,"cases")
    head,plan = inputs(folder,launch)
    same(head["planned"],expected,"producer denominator")
    rows,imports,count = [],set(),0
    known = {"summary.json"}
    for row,observed in zip(plan,data["rows"],strict=True):
        details = products(folder,row,launch)
        mods = details["modules"]
        name = row["directory"]
        inv,kernel = observed["stages"]
        lines = child(out,name+".inventory",["lean","--run",ROOT/INSPECT,*mods],inv)
        work = Path(lines[0].split("\t")[1]).parent
        need(work.parent==out and re.fullmatch(r"tmp[a-z0-9_]+",work.name),"unexpected replay scratch")
        graph,edges = inventory(lines,work,mods)
        lines = child(out,name+".kernel",["leanchecker","-v",*mods],kernel)
        same(sorted(lines),sorted("replaying "+n for n in mods),"named replay inventory")
        rows.append(dict(**row,**details,status="pass",stages=[inv,kernel],graph=graph,external=edges))
        imports.update(edges)
        count += len(mods)
        known.update((name+".inventory.log",name+".kernel.log"))
    same(sorted(p.name for p in out.iterdir()),sorted(known),"unexpected replay products")
    same(data,dict(**common,**head,selected=expected,passed=expected,rows=rows,module_count=count,
                   case_imports=sorted(imports)),"replay reports")
    same(stdout.splitlines(),[*(r["directory"]+" pass " for r in rows),str(out/"summary.json")],"case log")
    return dict(kind=head["kind"],cases=expected,modules=count,summary=digest(out/"summary.json"))


def fresh_root(out,representative,imports,closure,stages):
    work = out/"root"
    mods = representative["modules"]
    name = "GeneratedAudit"
    targets = sorted(set(mods)|imports)
    source,obj = work/(name+".lean"),work/(name+".olean")
    same(source.read_bytes().decode(),"".join("import "+n+"\n" for n in targets),"aggregate source")
    for m in mods:
        same(digest(work/(m+".olean")),representative["files"][m]["olean_sha256"],"representative object")
    inv,inspect,replay = stages
    child(out,"compile",["lean","-j1","-R",work,"-o",obj,source],inv)
    paths = {}
    roots = path_roots()
    for line in child(out,"closure",["lean","--run",ROOT/INSPECT,"--closure",name],inspect):
        mod,path = line.split("\t")
        need(mod not in paths and re.fullmatch(r"[A-Za-z0-9_'.]+",mod) and ".." not in mod,"closure name")
        root = work if mod in [name,*mods] else roots[mod.split(".")[0]] if mod.split(".")[0] in roots else roots["system"]
        same(path,str(root/(mod.replace(".","/")+".olean")),"aggregate origin")
        paths[mod] = path
    need(set([name,*targets])<=paths.keys(),"missing dependency closure")
    same(closure,sorted(paths),"fresh closure")
    lines = child(out,"fresh",["leanchecker","--fresh","-v",name],replay)
    same(lines,["replaying GeneratedAudit with --fresh"],"fresh acknowledgement")
    same(sorted(p.name for p in out.iterdir()),sorted(["root","closure.log","summary.json","compile.log","fresh.log"]),
         "aggregate layout")
    same(sorted(p.name for p in work.iterdir()),sorted([source.name,obj.name,*[m+".olean" for m in mods]]),
         "aggregate objects")
    return digest(source),digest(obj)


def aggregate(out,paths,frozen,fresh,stdout):
    data,common = report(out,"fresh")
    groups = {"framework":[],"launch":[]}
    reports,sources,imports,modules = [],[],set(),Counter()
    for path in paths:
        # The dispatcher has authenticated these exact prior output trees, including each log.
        file = path/"summary.json"
        row = read(file)
        family = row["kind"]
        groups[family].extend(row["rows"])
        sources.extend((family,row["input"],r) for r in row["rows"])
        imports.update(row["case_imports"])
        modules[family] += row["module_count"]
        reports.append(dict(path=str(path),sha256=digest(file),kind=family,input=row["input"],
                            count=row["passed"],modules=row["module_count"]))
    same(dict(modules),{"framework":678} if fresh else {"framework":2144,"launch":856},"module totals")
    cov = {k:coverage(frozen,rows) for k,rows in groups.items()}
    if fresh:
        same(sorted((r["family"],r["point"]) for r in groups["framework"]),
             sorted((f,f"{FRESH}:{i}") for f in DENOM for i in range(6)),"fresh draw keys")
        need(not groups["launch"],"unexpected launch proof")
    else:
        need(all(r["full"] for r in cov.values()),"incomplete frozen comparison")
    kind,base,r = min(sources,key=lambda item:(item[2]["family"]!="reference",item[0]!="framework",
                                              item[2]["family"],item[2]["point"],item[1]))
    rep = dict(kind=kind,input=base,**{k:r[k] for k in ("directory","family","point","modules","source_sha256")})
    src,obj = fresh_root(out,r,imports,data["closure"],data["stages"])
    same(data,dict(**common,reports=reports,manifest_sha256=PIN,module_count=sum(modules.values()),
                   stages=data["stages"],fresh=True,case_imports=sorted(imports),passed=len(sources),
                   coverage=cov,representative=rep,root_source_sha256=src,root_olean_sha256=obj,
                   closure=data["closure"]),"joined reports")
    same(stdout.splitlines(),[str(out/"summary.json")],"aggregate acknowledgement")
    return dict(cases=len(sources),modules=sum(modules.values()),closure=len(data["closure"]),
                kind=kind,source=src,object=obj,summary=digest(out/"summary.json"))
