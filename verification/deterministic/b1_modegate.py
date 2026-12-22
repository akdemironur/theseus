"""Read-only B1 generator and mode barriers. Stage proposals never run a command."""
from pathlib import Path
import re

import b1_current_build as b
import b1_publicroots as p
import b1_coverage as c
from b1_coverage import key, need, fields
from b1_current_build import digest, same

ROOT = p.ROOT
SELF = c.BASE+"b1_modegate.py"
SCHEMA = "theseus.b1-modegate/1"
KEYS = ["generator-controls","mode-freeze"]
CONTROL,FREEZE = KEYS
CARGO = ["cargo","build","--offline","--locked","--jobs","1","--quiet","--message-format=json",
         "--manifest-path","fuzz/Cargo.toml","--target-dir","fuzz/target","--example","proofs"]


def public(root,src):
    import b1_modes as m
    need(root.resolve()==root and root.is_absolute() and not root.is_relative_to(ROOT) and
         not ROOT.is_relative_to(root) and not re.search(r"[\s:\\{}]",str(root)), "external root")
    m.sources(src)
    for module in (p,b,m):
        same(str(Path(module.__file__).resolve()),str(ROOT/module.SELF),"reader path")
    same(str(Path(__file__).resolve()),str(ROOT/SELF),"gate path")
    for path in [SELF,b.SELF,p.SELF]:
        same(digest(ROOT/path),src["files"][path]["sha256"],path)
    return m,c.policies()[1]


def reservation(src,matrix,name):
    need(name in KEYS,"gate name")
    rule = dict(lane="serial",revision=src["commit"],policy=key([name,key(matrix),src["commit"]]))
    return dict(keys=[name],lane="serial",condition=None,revision=src["commit"],policy=key([rule]))


def command(m,root,name):
    out = root/name
    if name==CONTROL:
        base = p.steps(root,"ordinary")[0]["env"]
        return CARGO,dict(base,TMPDIR=str(out/"tmp"),EPHYRA_REGRESSIONS_DIR=str(out/"regressions-build"))
    need(name==FREEZE,"gate")
    return [str(m.LAKE),"env","printenv","LEAN_PATH"],m.environment(out)


def bind(m,root,src,matrix,name):
    argv,env = command(m,root,name)
    return dict(**reservation(src,matrix,name),argv=argv,env=env,output=name)


def jobs(root,src,reserved):
    """Plan even when some mode slots are unimplemented. Dispatch fails until complete."""
    m,matrix = public(root,src)
    m.catalog(matrix)
    same(reserved[b.KEY],b.reservation(src),"required current build")
    for name in KEYS:
        same(reserved[name],reservation(src,matrix,name),"gate policy")
    return [bind(m,root,src,matrix,name) for name in KEYS]


def complete(m,matrix):
    catalog = m.catalog(matrix)
    missing = [n for n,row in catalog.items() if not row["registration"]]
    need(not missing,"unregistered modes "+", ".join(missing))
    same(sorted(catalog),sorted(m.PROFILES),"mode profiles")
    same(sorted(catalog),sorted(matrix["modes"]),"mode names")
    need(len(catalog)==16,"mode count")
    for name,row in catalog.items():
        profile = m.PROFILES[name]
        need(c.label(name) and profile.MODE==name and profile.EDGES and profile.CHECKS,"empty profile")
        same([row["kind"],row["registration"]],[matrix["modes"][name],profile.CONFIG],"registered property")
    return catalog


def commands(m,root,name,catalog):
    """Reconstruct every child. Separate regression paths for each control, even for shared Rust families."""
    argv,env = command(m,root,name)
    out = root/name
    steps = []
    def child(label,args,settings):
        i = len(steps)
        steps.append(dict(label=label,argv=list(map(str,args)),env=settings,cwd=str(ROOT),
                          log=f"{i:03}.stdout",stderr=f"{i:03}.stderr",seconds=m.LIMIT,rssMiB=m.RSS))
    child("build" if name==CONTROL else "search",argv,env)
    if name==FREEZE:
        return steps
    for mode in catalog:
        q = m.PROFILES[mode]
        def draw(label,verb,*args,**options):
            reg = out/f"regressions-{mode}-{label}"
            child(f"{mode}-{label}",[m.GEN,verb,q.FAMILY,*args],
                  dict(m.environment(out),EPHYRA_REGRESSIONS_DIR=str(reg),**options))
        draw("check","check",EPHYRA_TESTS="4096",EPHYRA_SEED=str(q.SEED))
        draw("diversity","draw",EPHYRA_TESTS=str(getattr(q,"SAMPLE_COUNT",32)),EPHYRA_SEED=str(q.SEED))
        draw("shrink","shrink",*q.SHRINK)
    return steps


def current(root,src,review,lo,item):
    same([item[k] for k in ("schema","review","revision","tree","status","acceptance","newBodyCredits","command")],
         [b.SCHEMA,review,src["commit"],src["tree"],"checked-observations",False,0,
          key(b.bind(root,src,b.reservation(src)))],"checked build")
    need(type(item["endNs"]) is int and 0<item["endNs"]<=lo,"build time")
    location = root/b.OUTPUT
    same(digest(location/"receipt.json"),item["observation"],"build receipt")
    artifacts = b.artifacts(location,src)
    same({k:item[k] for k in artifacts},artifacts,"prepared objects")
    return item["observation"]


def exclude(review,src,authority,lo):
    """Authority must be separately authenticated and complete through the pre-freeze barrier."""
    fields(authority,"schema review revision values endNs")
    same([authority[k] for k in ("schema","review","revision")],
         [SCHEMA+"/exclusions",review,src["commit"]],"exclusion scope")
    need(type(authority["endNs"]) is int and 0<authority["endNs"]<=lo,"late exclusions")
    values = authority["values"]
    need(type(values) is list and values and all(type(x) is int and 0<=x<2**63 for x in values)
         and sorted(set(values))==values,"invalid exclusion roster")
    return values


def scope(root,src,job,review,context,lo):
    m,matrix = public(root,src)
    name, = job["keys"]
    need(type(lo) is int and lo>0 and re.fullmatch("[0-9a-f]{64}",review),"stage scope")
    same(job,bind(m,root,src,matrix,name),"command identity")
    catalog = complete(m,matrix)
    fields(context,"build" if name==CONTROL else "build previous authority")
    pin = current(root,src,review,lo,context["build"])
    if name==FREEZE:
        older = context["previous"]
        need(type(older["endNs"]) is int and older["endNs"]<=lo,"controls after freeze")
        check(root,src,bind(m,root,src,matrix,CONTROL),review,older,dict(build=context["build"]))
        exclude(review,src,context["authority"],lo)
    return m,name,catalog,pin


def dispatch(root,src,job,review,context,lo):
    """Only the anchor. Continue with the other controls after observing the locked build."""
    m,name,catalog,_ = scope(root,src,job,review,context,lo)
    return commands(m,root,name,catalog)[:1]


def admission(m,out,first,row,lo,catalog):
    pin = digest(out/first["log"])
    p.commands([first],[row],{first["log"]:pin},lo,row["endNs"])
    require_charge(row,digest(out/first["stderr"]))
    data, = p.read_logs(out,[first],{first["log"]:pin})
    return dict(artifact=cargo(data,m.GEN),buildEvent=key(row),prepared=products(m,catalog))


def after_build(root,src,job,review,context,lo,row):
    """Seal the product and toolchain before use. Retain the exact return under gate custody."""
    m,name,catalog,_ = scope(root,src,job,review,context,lo)
    need(name==CONTROL,"not a generator stage")
    steps = commands(m,root,name,catalog)
    return admission(m,root/name,steps[0],row,lo,catalog),steps[1:]


def unique_json(line):
    import json
    def unique(pairs):
        need(len(dict(pairs))==len(pairs),"duplicate cargo field")
        return dict(pairs)
    row = json.loads(line,object_pairs_hook=unique)
    c.encode(row)
    return row


def cargo(text,executable):
    """Verify the root artifact, not just a completed cargo invocation."""
    rows = [unique_json(line) for line in text.splitlines()]
    need(len(rows)>1,"no cargo evidence")
    same(rows.pop(),dict(reason="build-finished",success=True),"cargo completion")
    need(all(r["reason"] in ("compiler-artifact","build-script-executed") for r in rows),"cargo diagnostic")
    target, = (r for r in rows if r["reason"]=="compiler-artifact" and r.get("executable") is not None)
    spec = target["target"]
    same([target["manifest_path"],target["executable"],spec["name"],spec["kind"],spec["src_path"],
          target["profile"]["test"]],
         [str(ROOT/"fuzz/Cargo.toml"),str(executable),"proofs",["example"],str(ROOT/"fuzz/examples/proofs.rs"),False],
         "generator artifact")
    need(str(executable) in target["filenames"] and type(target["fresh"]) is bool,"cargo product")
    return dict(fresh=target["fresh"],artifact=key(target),manifest=key(rows))


def products(m,table):
    """Requires external exclusive custody of the locked build and the actual binary."""
    info = m.prepared()
    gen = info["tools"][str(m.GEN)]
    same([gen["path"],gen["sha256"]],[str(m.GEN),digest(m.GEN)],"generator identity")
    ids = {name:list(module.SDK) for name,module in m.PROFILES.items()}
    same(sorted(info["modules"]),sorted({n for modules in ids.values() for n in modules}),"SDK closure")
    same(sorted(ids),sorted(table),"prepared mode set")
    return info


class ReadDraw:
    """Pass archived stdout through the registered public coordinate validators. No writer or launch path."""
    def __init__(self,m,out,mode,steps,logs):
        self.folder,self.mode = out,mode
        self.job = dict(env=m.environment(out))
        self.pending = list(zip(steps,logs,strict=True))

    def directory(self,path):
        need(path.parent==self.folder and path.name.startswith("regressions-"),"draw path")
        return self.folder/("regressions-"+self.mode+"-"+path.name.removeprefix("regressions-"))

    def run(self,label,argv,*,env):
        step,text = self.pending.pop(0)
        same([step["label"],step["argv"],step["env"]],
             [self.mode+"-"+label,list(map(str,argv)),env],"actual draw recipe")
        return text


def validate_mode(m,out,q,steps,logs):
    reader = ReadDraw(m,out,q.MODE,steps,logs)
    expected = [("edge-"+str(i),q.domain(x)) for i,x in enumerate(q.EDGES)]
    same(m.coordinates(reader,q,"boundaries",None),expected,"edge coverage")
    need(not reader.pending and len(steps)==3,"partial controls")
    samples = m.parse_draw(logs[1],getattr(q,"SAMPLE_COUNT",32),q)
    children = m.parse_draw(logs[2],None,q)
    sources = {q.generate(x)[1] for x in samples}
    need(len(sources)>=16 and all(isinstance(s,str) and s for s in sources),"source diversity")
    need(any(sum(x)<sum(q.SHRINK) for x in children),"missing strictly smaller child")
    edges = []
    for point,value in expected:
        case,source,roles = q.generate(value)
        oracle = q.oracle(value)
        native = {"Program"}
        origin = {}
        if q is getattr(m,"incremental",None):
            before = oracle["previousSource"]
            need(before.count("return x - 1;")==1 and before.replace("return x - 1;","return x;")==source,
                 "prior source recipe")
            same((q.PREVIOUS,q.ORIGIN),("Facts","Campaign.prior"),"previous import role")
            native.add(q.PREVIOUS)
            origin["previous"] = dict(role=q.PREVIOUS,name=q.ORIGIN,source=c.digest(before.encode()))
        if q is getattr(m,"lowering",None):
            same([c.digest(q.PREVIEW.encode()),q.PROJECT,list(q.LOCAL)],
                 [q.CONFIG["typed"],q.CONFIG["typedOrigin"],q.CONFIG["typedInputs"]],"typed source recipe")
            origin["projection"] = dict(role="Facts",input=q.PROJECT,headers=list(q.LOCAL),typed=q.TYPED)
        same(sorted(roles),sorted(set(q.ORDER)-native),"incomplete proof recipe")
        need(source and roles and all(roles.values()),"empty generated input")
        answers = oracle["allowed"]
        need(answers and all(type(v) is int and v in range(256) for v in answers),"invalid boundary oracle")
        edges.append(dict(**origin,point=point,case=case,coordinates=value,oracle=key(oracle),
                          source=c.digest(source.encode()),roles={k:c.digest(v.encode()) for k,v in roles.items()}))
    return dict(family=q.FAMILY,draws=len(samples),sample=key(samples),uniqueSources=len(sources),
                shrink=key(children),children=len(children),boundaries=edges,controls=q.CHECKS)


def layout(out,steps):
    need(out.resolve(strict=True)==out and out.is_dir(),"stage path")
    dirs = {out/"tmp"}
    files = [out/"commands.json"]
    if out.name==CONTROL:
        files.append(out/"admission.json")
    for s in steps:
        files.extend([out/s["log"],out/s["stderr"]])
        if "EPHYRA_REGRESSIONS_DIR" in s["env"]:
            dirs.add(Path(s["env"]["EPHYRA_REGRESSIONS_DIR"]))
    for d in dirs:
        need(d.parent==out and d.resolve(strict=True)==d and d.is_dir() and not any(d.iterdir()),"scratch or regression")
    same(sorted(f.name for f in out.iterdir() if f.name!="receipt.json"),
         sorted(f.name for f in [*dirs,*files]),"gate inventory")
    need(all(f.is_file() and f.stat().st_nlink==1 for f in files),"indirect output")
    if (out/"receipt.json").is_symlink():
        raise ValueError("indirect receipt")
    return {f.name:digest(f) for f in files}


def require_charge(row,stderr):
    need(stderr==c.digest(b"") and 0<row["peakKiB"]<=row["rssMiB"]*1024 and
         row["endNs"]-row["startNs"]<=row["seconds"]*10**9,"diagnostic or limit")


def observe(out,steps,lo,hi):
    hashes = layout(out,steps)
    records = c.read(out/"commands.json",hashes["commands.json"])
    costs = p.commands(steps,records,hashes,lo,hi)
    for r in records:
        require_charge(r,hashes[r["stderr"]])
    return hashes,costs,p.read_logs(out,steps,hashes)


def freeze(m,src,review,context,lo,hi,catalog,build,sdk,logs):
    same(logs,[m.SEARCH+"\n"],"Lean search path")
    authority = context["authority"]
    excluded = exclude(review,src,authority,lo)
    frozen = dict(schema=m.SCHEMA+"/freeze",review=review,revision=src["commit"],catalog=key(catalog),
                  build=build,generatorControls=context["previous"]["sha256"],
                  toolchain=sdk,priorSeeds=excluded,endNs=hi)
    same(m.seal(src,review,frozen),hi,"seal identity")
    return dict(exclusionAuthority=key(authority),frozen=frozen)


def supervisor(root,src,job,review,context,lo,hi):
    m,name,catalog,build = scope(root,src,job,review,context,lo)
    out = root/name
    steps = commands(m,root,name,catalog)
    hashes,costs,logs = observe(out,steps,lo,hi)
    sdk = products(m,catalog)
    if name==CONTROL:
        first = c.read(out/"commands.json",hashes["commands.json"])[0]
        authorized = c.read(out/"admission.json",hashes["admission.json"])
        same(authorized,admission(m,out,steps[0],first,lo,catalog),"locked generator before use")
        same(authorized["prepared"],sdk,"generator during controls")
        result = dict(lockedBuild=authorized["artifact"],admission=hashes["admission.json"],profiles={})
        for i,mode in enumerate(catalog):
            j = 1+3*i
            result["profiles"][mode] = validate_mode(m,out,m.PROFILES[mode],steps[j:j+3],logs[j:j+3])
    else:
        # Do not silently accept a different executable/SDK from the one that passed the controls.
        prior = c.read(root/CONTROL/"receipt.json",context["previous"]["sha256"])
        same(prior["prepared"],sdk,"pre-freeze products")
        result = freeze(m,src,review,context,lo,hi,catalog,build,sdk,logs)
    m.sources(src)
    same(products(m,catalog),sdk,"SDK drift")
    same(layout(out,steps),hashes,"command drift")
    return dict(schema=SCHEMA,stage=name,command=key(job),review=review,revision=src["commit"],tree=src["tree"],
                build=build,catalog=key(catalog),startNs=lo,endNs=hi,exit=0,prepared=sdk,artifacts=key(hashes),
                commands=hashes["commands.json"],costs=costs,result=result)


def check(root,src,job,review,before,context):
    name, = job["keys"]
    need(name in KEYS,"gate name")
    path = root/name/"receipt.json"
    lo,hi = before["startNs"],before["endNs"]
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"gate stamp")
    receipt = c.read(path,before["sha256"])
    expected = supervisor(root,src,job,review,context,lo,hi)
    same(receipt,expected,"reconstructed gate")
    need(path.stat().st_nlink==1 and digest(path)==before["sha256"],"receipt drift")
    return dict(**receipt,status="checked-observations",acceptance=False,newBodyCredits=0,observation=before["sha256"])
