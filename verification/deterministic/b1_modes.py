"""Conditional B1 proof mode jobs. Only a trusted supervisor invokes an event.
The five records for one mode stay separate from every other mode and every
inherited suite. Unregistered modes remain unresolved even at planning time.
"""
import json
import os
from pathlib import Path
import re
import sys
import time

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE+"b1_modes.py"
_paths = sys.path[:]
try:
    sys.path[:0] = [str(Path(__file__).parent),str(ROOT/BASE),str(ROOT/"scripts")]
    import b1_coverage as c
    import b1_mode_pure as pure
    import b1_mode_search as search
    import b1_mode_refinement as refinement
    import b1_mode_protocol as protocol
    import b1_mode_invocation as invocation
    import b1_mode_views as views
    import b1_mode_specification as specification
    import b1_mode_synthesis as synthesis
    import b1_mode_spatial as spatial
    import b1_mode_adapters as adapters
    import b1_mode_reconstruction as reconstruction
    import b1_mode_lifetime as lifetime
    import b1_mode_composition as composition
    import b1_mode_lowering as lowering
    import b1_mode_incremental as incremental
    import framework_replay as replay
    from b1_coverage import need, key, encode, digest, fields
finally:
    sys.path[:] = _paths

SCHEMA = "theseus.b1-modes/1"
PARTS = ("boundaries","fixed","fixed-check","fresh","fresh-check")
REPLAY = "scripts/framework_replay.py"
PROFILES = {p.MODE:p for p in (spatial,views,adapters,refinement,search.loops,lifetime,synthesis,
                                      reconstruction,pure,search.algorithms,composition,lowering,
                                      protocol,incremental,invocation,specification)}
PREFIX = Path.home()/".elan/toolchains/leanprover--lean4---v4.37.1"
GEN = ROOT/"fuzz/target/debug/examples/proofs"
CLI = ROOT/".lake/build/bin/theseus"
LAKE = PREFIX/"bin/lake"
LEAN = PREFIX/"bin/lean"
TOOL = "leanprover/lean4:v4.37.1"
LIB = ".lake/build/lib/lean"
CHAIN = [ROOT/".lake/packages"/dep/LIB for dep in ("Qq","batteries","iris/Iris")]
CHAIN += [ROOT/LIB,PREFIX/"lib/lean"]
SEP = os.pathsep
SEARCH = SEP.join(map(str,CHAIN))
LIMIT = 240
RSS = 4608
FIXED = {8731209,20261218,20261219}
CAP = 1<<63
ORIGIN = "Campaign.program"
IMPORT = [str(CLI),"import","case.cpp","Program.lean","--name",ORIGIN]
ACK = "Checked case.cpp as Campaign.program in Program.lean\n"
STALE = "Missing or stale translation Program.lean. Review and refresh with --write\n"


def same(a,b,why):
    need(encode(a)==encode(b),"changed "+why)


def integer(x,minval=0):
    need(type(x) is int and minval<=x<CAP, "invalid integer")
    return x


def sha(h):
    need(isinstance(h,str) and re.fullmatch("[0-9a-f]{64}",h),"bad SHA256")
    return h


def regular(path):
    need(path.resolve(strict=True)==path and path.is_file() and path.stat().st_nlink==1,
         "indirect, multiply linked or missing file "+str(path))
    return path


def fingerprint(path):
    return digest(regular(path).read_bytes())


def inputs():
    return sorted({SELF,BASE+"b1_coverage.py",BASE+"b1_order.py",BASE+"matrix/plan.json",
                   REPLAY,"scripts/ReplayInventory.lean","lean-toolchain","lakefile.toml","lake-manifest.json",
                   "Theseus/Frontend/Import.lean","fuzz/Cargo.toml","fuzz/Cargo.lock","fuzz/native.rs",
                   "fuzz/examples/proofs.rs",*(f for p in PROFILES.values() for f in p.FILES)})


def sources(src):
    for m,name in [(sys.modules[__name__],SELF),(c,BASE+"b1_coverage.py"),
                   (c.order,BASE+"b1_order.py"),(replay,REPLAY),
                   (pure,pure.SELF),(search,search.SELF),
                   (refinement,refinement.SELF),(protocol,protocol.SELF),
                   (views,views.SELF),(invocation,invocation.SELF),
                   (synthesis,synthesis.SELF),(specification,specification.SELF),
                   (spatial,spatial.SELF),(adapters,adapters.SELF),
                   (reconstruction,reconstruction.SELF),(lifetime,lifetime.SELF),
                   (composition,composition.SELF),(lowering,lowering.SELF),(incremental,incremental.SELF)]:
        same(str(Path(m.__file__).resolve()),str(ROOT/name),"module "+name)
    need(sys.flags.isolated and sys.dont_write_bytecode and ROOT==Path.cwd(),"run python3 -IB in source root")
    for f in inputs():
        same(fingerprint(ROOT/f),src["files"][f]["sha256"],f)
    same((ROOT/"lean-toolchain").read_text().strip(),TOOL,"toolchain")
    same(c.order.PARTS,PARTS,"mode stages")


def catalog(matrix):
    modes = matrix["modes"]
    counts = matrix["schedule"]["campaignCounts"]
    same([counts["fixedPerMode"],counts["freshPerMode"]],[6,6],"draw counts")
    need(len(modes)==16 and set(PROFILES)<=modes.keys(),"mode registration")
    result = {}
    for name,kind in modes.items():
        need(c.label(name) and kind in ("source","proof"),"mode kind")
        rows = [r for r in matrix["rows"] if r["mode"]==name]
        need(rows,"missing comparison scope")
        reg = PROFILES.get(name)
        if reg:
            need(kind==reg.CONFIG["kind"]==("source" if reg is lowering else "proof") and reg.MODE==name and reg.EDGES and
                 len(set(reg.EDGES))==len(reg.EDGES) and set(reg.CONFIG["rows"])<={r["id"] for r in rows},
                 "unsupported property")
            same(sorted(reg.ORDER),sorted(replay.TARGETS[reg.FAMILY].split()),"isolated root family")
            for x in reg.EDGES:
                reg.domain(x)
        result[name] = dict(kind=kind,rows=[r["id"] for r in rows],registration=reg.CONFIG if reg else None,
                            reservations={p:key([name,kind,p,counts]) for p in PARTS})
    return result


def keys(mode):
    return ["mode/"+mode+"/"+part for part in PARTS]


def unresolved(matrix):
    return {m:keys(m) for m,d in catalog(matrix).items() if not d["registration"]}


def environment(folder):
    return dict(PATH=str(PREFIX/"bin")+":/usr/bin:/bin",HOME=str(Path.home()),LC_ALL="C.UTF-8",TZ="UTC",
                LEAN_NUM_THREADS="1",LEAN_ABORT_ON_PANIC="1",THESEUS=str(CLI),ELAN_TOOLCHAIN=TOOL,
                PYTHONDONTWRITEBYTECODE="1",CARGO_NET_OFFLINE="true",CXX="g++",CLANGXX="clang++-22",
                GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL=os.devnull,GIT_NO_REPLACE_OBJECTS="1",
                GIT_TERMINAL_PROMPT="0",TMPDIR=str(folder/"tmp"))


def work(root,mode,part):
    return root/("mode-"+mode+"-"+part)


def cases(root,mode,part):
    run = work(root,mode,part.removesuffix("-check"))/"cases"
    dest = work(root,mode,part)/"replay"
    return [sys.executable,"-IB",REPLAY,"cases",str(run),str(dest),
            "--seconds",str(LIMIT),"--rss-mib",str(RSS)]


def jobs(root,src):
    need(root.is_absolute() and root.resolve()==root and not root.is_relative_to(ROOT) and
         not ROOT.is_relative_to(root) and not re.search(r"[\s:\\{}]",str(root)), "separate output root")
    sources(src)
    bound = {}
    for mode,item in catalog(c.policies()[1]).items():
        if not item["registration"]:
            continue
        for ident,part in zip(keys(mode),PARTS,strict=True):
            folder = work(root,mode,part)
            rule = dict(lane="serial",policy=item["reservations"][part],revision=src["commit"])
            # The seed is unavailable at planning time. The anchor is always a real child.
            argv = cases(root,mode,part) if part.endswith("-check") else [str(LAKE),"env","printenv","LEAN_PATH"]
            bound[ident] = dict(keys=[ident],condition=None,lane="serial",revision=src["commit"],
                                argv=argv,env=environment(folder),policy=key([rule]),output=folder.name)
    return bound


def routes(bound,actual):
    for ident,job in bound.items():
        row = actual[ident]
        same([row[k] for k in ("kind","command","ordinal","output")],
             ["driver",key(job),0,job["output"]],"driver mode "+ident)
    # Ordering across every mode including unbound keys is already required by b1_order.
    for name in PROFILES:
        order = ["generator-controls","mode-freeze",*keys(name)[:3],"fresh-open",
                 *keys(name)[3:],"fresh-aggregate"]
        waves = [integer(actual[k]["wave"]) for k in order]
        same(waves,sorted(set(waves)),"mode sequencing")


def approved(release,snapshot,plan,review,pin,root):
    actual = dict(c.check(release,snapshot,plan,review,pin)["final"])
    src = c.read(snapshot,c.read(review,pin)["snapshot"])["source"]
    bound = jobs(root,src)
    routes(bound,actual)
    return src,bound


def tools():
    # Called only on the prepared profile, never by the resolver. Raw olean
    # roots and the locked Cargo build belong to the external build attestation.
    roots = [GEN,CLI,LAKE,LEAN,PREFIX/"bin/leanchecker",Path(sys.executable),
             *(Path("/usr/bin")/x for x in ("clang++-22","g++","timeout","sha256sum"))]
    result = {}
    for p in roots:
        path = p.resolve(strict=True)
        need(path.is_file() and os.access(path,os.X_OK),"missing tool "+str(p))
        result[str(p)] = dict(path=str(path),sha256=c_file(path))
    return result


def c_file(path):
    from hashlib import file_digest
    with path.open("rb") as f:
        return file_digest(f,"sha256").hexdigest()


def prepared():
    expected = [str(p) for p in CHAIN]
    for base in CHAIN:
        need(base.resolve(strict=True)==base and base.is_dir(),"noncanonical SDK")
        for p in PROFILES.values():
            for name in p.ORDER:
                need(not os.path.lexists(base/(name+".olean")),"prior case root "+name)
    compiled = {}
    for p in PROFILES.values():
        for name in p.SDK:
            rel = name.replace(".","/")+".olean"
            candidates = [base/rel for base in CHAIN if os.path.lexists(base/rel)]
            need(candidates==[ROOT/LIB/rel],"missing or ambiguous SDK module "+name)
            compiled[name] = c_file(regular(candidates[0]))
    return dict(paths=expected,tools=tools(),modules=compiled)


def seal(src,pin,frozen):
    """The caller authenticates freeze and opening records outside this module."""
    fields(frozen,"schema review revision catalog build generatorControls toolchain priorSeeds endNs")
    catalog_ = catalog(c.policies()[1])
    same([frozen[k] for k in ("schema","review","revision","catalog")],
         [SCHEMA+"/freeze",sha(pin),src["commit"],key(catalog_)],"mode-freeze")
    same(frozen["toolchain"],prepared(),"toolchain pin")
    for k in ("build","generatorControls"):
        sha(frozen[k])
    used = frozen["priorSeeds"]
    same(used,sorted(set(integer(n) for n in used)),"seed exclusions")
    need(FIXED.union(p.SEED for p in PROFILES.values())<=set(used),"prior seeds omitted")
    return integer(frozen["endNs"],1)


def opening(frozen,opened,mode,fixed):
    fields(opened,"schema freeze fixed seeds endNs")
    same([opened["schema"],opened["freeze"]],[SCHEMA+"/open",key(frozen)],"fresh-open")
    groups = [n for n in c.policies()[1]["modes"]]
    for part in ("fixed","seeds"):
        same(sorted(opened[part]),sorted(groups),"all "+part+" groups")
    seeds = set()
    end = integer(opened["endNs"],1)
    pins = set()
    for name in groups:
        entry = opened["fixed"][name]
        fields(entry,"receipt endNs")
        pins.add(sha(entry["receipt"]))
        need(frozen["endNs"]<integer(entry["endNs"])<end,"seed opened before fixed closure")
        seed = integer(opened["seeds"][name],1)
        need(seed not in frozen["priorSeeds"] and seed not in seeds,"seed already used")
        seeds.add(seed)
    need(len(pins)==len(groups),"aliased fixed-check receipts")
    same(opened["fixed"][mode],dict(receipt=fixed["sha256"],endNs=fixed["endNs"]),"fixed-check close")
    return end,opened["seeds"][mode]


def parse_draw(data,n,profile):
    rows=[]
    for line in data.splitlines():
        need(re.fullmatch("[0-9]+ [0-9]+ [0-9]+",line),"generator output")
        rows.append(profile.domain(tuple(map(int,line.split()))))
    same(data,"".join("%d %d %d\n"%x for x in rows),"draw format")
    need(rows and (n is None or len(rows)==n),"wrong draw count")
    return rows


def exact(path,entries):
    need(path.resolve(strict=True)==path and path.is_dir(),"indirect folder")
    same(sorted(f.name for f in path.iterdir()),sorted(entries),"inventory "+str(path))


class Trace:
    """Regenerate the same child commands and data for writing and read-only validation."""
    def __init__(self,folder,job,lo,*,invoke=None,clock=None,record=None):
        self.folder,self.job,self.lo = folder,job,integer(lo,1)
        self.invoke,self.clock,self.record = invoke,clock,record
        self.writing = invoke is not None
        self.pending = "setup"
        self.events = []
        self.files = set()
        self.dirs = {folder}
        self.last = lo
        self.logs = self.directory(folder/"logs")
        self.directory(folder/"tmp")

    def directory(self,path):
        need(path.is_relative_to(self.folder) and path not in self.dirs,"duplicate directory")
        self.dirs.add(path)
        if self.writing:
            path.mkdir()
        need(path.resolve(strict=True)==path and path.is_dir(),"unsafe directory")
        return path

    def material(self,path,data=None):
        need(path.parent in self.dirs and path not in self.files,"duplicate material")
        if isinstance(data,str):
            data = data.encode()
        if self.writing and data is not None:
            with path.open("xb") as f:
                f.write(data)
        raw = regular(path).read_bytes()
        need(raw and (data is None or raw==data),"incorrect bytes "+str(path))
        self.files.add(path)
        return raw

    def put(self,path,data):
        self.material(path,encode(data)+b"\n")

    def run(self,label,argv,*,cwd=ROOT,env=None,status=0,err="",seconds=LIMIT):
        need(c.label(label) and all(s["name"]!=label for s in self.events),"stage name")
        step = dict(name=label,cwd=str(cwd),env=dict(self.job["env"] if env is None else env),
                    argv=list(map(str,argv)),seconds=seconds,rssMiB=RSS)
        out = self.logs/(label+".stdout")
        diag = self.logs/(label+".stderr")
        self.pending = step
        if self.writing:
            with out.open("xb") as stdout, diag.open("xb") as stderr:
                left = self.clock()
                usage = self.invoke(dict(step),stdout,stderr)
                right = self.clock()
        else:
            row = self.record["events"][len(self.events)]
            left,right = row["startNs"],row["endNs"]
            usage = {k:row[k] for k in ("exit","userUs","systemUs","peakKiB")}
        fields(usage,"exit userUs systemUs peakKiB")
        item = dict(**step,**usage,startNs=left,endNs=right,stdout=fingerprint(out),stderr=fingerprint(diag))
        self.files.update((out,diag))
        self.events.append(item)
        if not self.writing:
            same(row,item,"stage "+label)
        need(self.last<=integer(left)<integer(right)<=left+seconds*10**9,"step time "+label)
        self.last = right
        integer(usage["userUs"])
        integer(usage["systemUs"])
        need(integer(usage["peakKiB"],1)<=RSS*1024,"RSS limit "+label)
        same(usage["exit"],status,"status "+label)
        same(diag.read_bytes().decode(),err,"diagnostic "+label)
        return out.read_bytes().decode()

    def finish(self):
        need(sum(1 for step in self.events if all(self.job[k]==step[k] for k in ("argv","env")))==1,
             "missing or repeated primary child")
        # Retain empty directories as well. An extra file may change Lean visibility.
        for folder in self.dirs:
            names = [p.name for p in self.files|self.dirs if p.parent==folder]
            if not self.writing and folder==self.folder:
                names.append("receipt.json")
            exact(folder,names)
        return {str(p.relative_to(self.folder)):fingerprint(p) for p in sorted(self.files)}


def draw(t,p,tag,verb,*args,options=None,goal=None):
    reg = t.directory(t.folder/("regressions-"+tag))
    env = dict(t.job["env"],EPHYRA_REGRESSIONS_DIR=str(reg),**(options or {}))
    output = t.run(tag,[GEN,verb,p.FAMILY,*args],env=env)
    if verb=="check":
        same(output,"","generator self-check")
        return
    return parse_draw(output,goal,p)


def coordinates(t,p,part,seed):
    if part=="boundaries":
        draw(t,p,"check","check",options=dict(EPHYRA_TESTS="4096",EPHYRA_SEED=str(p.SEED)))
        n = getattr(p,"SAMPLE_COUNT",32)
        sample = draw(t,p,"diversity","draw",options=dict(EPHYRA_TESTS=str(n),EPHYRA_SEED=str(p.SEED)),goal=n)
        same(sorted({x[0] for x in sample}),p.SHAPES,"shape diversity")
        if p in (spatial,views,adapters,lifetime,synthesis,reconstruction,composition,lowering,
                 protocol,incremental,invocation,specification):
            p.diversity(sample)
        need(len({p.generate(x)[1] for x in sample})>=16,"source diversity")
        children = draw(t,p,"shrink","shrink",*p.SHRINK)
        if p is protocol:
            protocol.shrink(children)
        else:
            need(all(x[0]==p.SHRINK[0] for x in children) and any(sum(x)<sum(p.SHRINK) for x in children),
                 "invalid shrink")
        return [("edge-"+str(i),p.domain(x)) for i,x in enumerate(p.EDGES)]
    need(part in ("fixed","fresh"),"not a generation stage")
    items = draw(t,p,"draw","draw",options=dict(EPHYRA_TESTS="6",EPHYRA_SEED=str(seed)),goal=6)
    return [(f"{seed}:{i}",v) for i,v in enumerate(items)]


def stage_inputs(t,folder,data):
    for name,raw in data.items():
        path = folder/name
        need(path.is_relative_to(folder) and ".." not in path.parts,"relative source")
        for d in reversed(path.parents):
            if d.is_relative_to(folder) and d not in t.dirs:
                t.directory(d)
        t.material(path,raw)


def unchanged(folder,data):
    for name,raw in data.items():
        need(regular(folder/name).read_bytes()==raw,"immutable source "+name)


def overlay(t,folder,data):
    stage_inputs(t,folder,data)
    t.material(folder/"lean-toolchain",(ROOT/"lean-toolchain").read_bytes())
    t.material(folder/"lakefile.toml",'name = "checkedCase"\n')
    t.material(folder/"lake-manifest.json",
               '{"version": "1.3.0",\n "packagesDir": ".lake/packages",\n "packages": [],\n'
               ' "name": "checkedCase",\n "lakeDir": ".lake",\n "fixedToolchain": false}\n')


def translated_prefix(profile,data,origin=ORIGIN):
    if not getattr(profile,"LOCAL",()):
        metadata = "-- Source SHA256 "+digest(data["case.cpp"])
    else:
        metadata = "\n".join([*profile.NATIVE,
                            *("-- "+name+" SHA256 "+digest(raw) for name,raw in data.items())])
    module = "Theseus.Declarations" if profile is lowering else "Theseus.Syntax"
    return ("import "+module+"\n\n-- Generated by theseus import\n"+metadata+
            "\ndef "+origin+" : Theseus.Program :=\n")


def translate(t,base,tag,data,profile,origin=ORIGIN):
    env = dict(t.job["env"],LEAN_PATH=SEARCH)
    overlay(t,base,data)
    argv = [*IMPORT[:-1],origin,*getattr(profile,"FLAGS",()),*getattr(profile,"IMPORT_FLAGS",())]
    for action,flags in (("write",["--write"]),("read",[])):
        line = t.run(tag+action,[*argv,*flags],cwd=base,env=env)
        same(line,ACK.replace(ORIGIN,origin),"translation")
        path = base/"Program.lean"
        if flags:
            text = t.material(path).decode()
            head = translated_prefix(profile,data,origin)
            need(text.startswith(head) and text.count("def "+origin+" ")==1 and
                 (profile is not lowering or
                  text.count("def "+origin+"_declarations : Theseus.Declarations "+origin+" :=")==1) and
                 all(x in text for x in ('"case.cpp:', '"d0"', "LValueToRValue", ".lvalue",
                                         ".prvalue", "nonThrowing :=")), "translation identity")
        same(path.read_bytes().decode(),text,"immutable translation")
        unchanged(base,data)
    # Non-semantic updates to individual input bytes must invalidate a readback.
    mutations = [("stale-source","case.cpp"),("changed-declaration",None)]
    if getattr(profile,"LOCAL",()):
        labels = getattr(profile,"STALE_LABELS",("stale-header",) if len(profile.LOCAL)==1 else
                         ("stale-header","stale-selector"))
        mutations += list(zip(labels,profile.LOCAL,strict=True))
    for label,file in mutations:
        bad = t.directory(base/label)
        copies = dict(data)
        lean = text
        if file is not None:
            copies[file] += b"// new revision\n"
        else:
            lean = text.replace('"d0"','"d999"',1)
        overlay(t,bad,copies)
        t.material(bad/"Program.lean",lean)
        same(t.run(tag+label,argv,cwd=bad,env=env,status=1,err=STALE),"","rejection stdout")
        unchanged(bad,copies)
        same((bad/"Program.lean").read_bytes().decode(),lean,"read-only control")
    return text


def prior_import(t,base,tag,files,intent):
    """Import the previous version, then attempt a stale read on the current source."""
    previous = intent["spec"]["previousSource"]
    need(previous.replace("return x - 1;","return x;").encode()==files["case.cpp"],"return edit")
    need(previous.count("return x - 1;")==1,"single changed return")
    origin = incremental.ORIGIN
    older = t.directory(base/"prior")
    old = translate(t,older,tag+"prior-",{"case.cpp":previous.encode()},incremental,origin)
    incremental.library().campaign.screen(old)
    stale = t.directory(base/"cross-revision")
    overlay(t,stale,files)
    t.material(stale/"Program.lean",old)
    same(t.run(tag+"cross-revision",[*IMPORT[:-1],origin],cwd=stale,
               env=dict(t.job["env"],LEAN_PATH=SEARCH),status=1,err=STALE),"","stale previous translation")
    unchanged(stale,files)
    same((stale/"Program.lean").read_bytes().decode(),old,"unchanged prior import")
    return old


def reports(p,name,src,out):
    if name not in p.REPORTS:
        same(out,"","diagnostic "+name)
        return []
    ns,expected = p.REPORTS[name]
    if p is invocation:
        prefix = invocation.prefix(name)
        need(out.startswith(prefix),"invocation roles or sibling order "+name)
        out = out[len(prefix):]
    elif p is specification:
        prefix = specification.prefix(name,src)
        need(out.startswith(prefix),"typed specification replies "+name)
        out = out[len(prefix):]
    elif p is adapters:
        prefix = adapters.prefix(name)
        need(out.startswith(prefix),"adapter refusal controls "+name)
        out = out[len(prefix):]
    elif p is reconstruction:
        prefix = reconstruction.prefix(name,src)
        need(out.startswith(prefix),"reconstruction tree or manual edge "+name)
        out = out[len(prefix):]
    elif p is synthesis:
        prefix = synthesis.prefix(name,src,out)
        out = out[len(prefix):]
    # The public parser checks the axiom allowlist. Also require exact order,
    # multiplicity and no ignored output (including warnings or blank lines).
    pattern = r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[[^\[\]]+\])\n"
    matches = list(re.finditer(pattern,out))
    same("".join(m[0] for m in matches),out,"unread diagnostic")
    same([m[1] for m in matches],[ns+"."+n for n in expected],"report target")
    same(p.library().check_axioms(src,out,ns),len(expected),"assumptions")
    return [m[0].rstrip() for m in matches]


def compile_roles(t,base,case,tag,p,modules):
    imports = {}
    artifacts = {}
    axioms = {}
    for m,deps in p.ORDER.items():
        root = t.directory(base/m)
        src,obj = (root/(m+ext) for ext in (".lean",".olean"))
        t.material(src,modules[m])
        paths = [str(base/dep) for dep in deps]
        env = dict(t.job["env"],LEAN_PATH=SEP.join([*paths,SEARCH]))
        out = t.run(tag+m,[LEAN,"-j1","-DElab.async=false","-DmaxHeartbeats=4000000",
                          "-DmaxRecDepth=32768","-R",root,"-o",obj,src],cwd=root,env=env)
        result = reports(p,m,modules[m],out)
        if result:
            axioms[m]=result
        raw = t.material(obj)
        for path,data in ((src,modules[m].encode()),(obj,raw)):
            t.material(case/path.name,data)
            artifacts[path.name]=digest(data)
        direct = re.findall(r"^import ([\w.]+)$",modules[m],re.M)
        need(set(direct).intersection(p.ORDER)<=set(deps),"undeclared role dependency")
        imports[m] = sorted({"Init",*direct})
    return artifacts,imports,axioms


def generate(t,profile,part,seed):
    same(t.run("resolver",[LAKE,"env","printenv","LEAN_PATH"]),SEARCH+"\n","installed roots")
    items = coordinates(t,profile,part,seed)
    data,proposed = [],[]
    # Only previews use the pinned recipe alone. Require an actual projection in each batch.
    if profile is lowering:
        typed = lowering.typed(t)
    for point,value in items:
        if profile is lowering:
            case,src,roles = profile.generate(value,typed)
        else:
            case,src,roles = profile.generate(value)
        model = profile.oracle(value)
        if profile is protocol:
            model["fixed"],model["smallVisible"] = protocol.monitor(value)
        need(model["allowed"] and all(type(v) is int and v in range(256) for v in model["allowed"]),
             "ineligible native comparison")
        proposed.append(dict(case=case,point=point,source=digest(src.encode()),spec=model,
                             proofs={n:digest(text.encode()) for n,text in roles.items()}))
        data.append((src,roles))
    t.put(t.folder/"prediction.json",proposed)
    output = t.directory(t.folder/"cases")
    t.put(output/"summary.json",dict(planned=[dict(case=r["case"],point=r["point"]) for r in proposed]))
    reports = []
    for i,(intent,(src,roles)) in enumerate(zip(proposed,data,strict=True)):
        name = f"{i:03d}"
        tag = name+"-"
        case = t.directory(output/name)
        base = t.directory(t.folder/("work-"+name))
        files = {"case.cpp":src.encode(),**{f:regular(ROOT/f).read_bytes() for f in getattr(profile,"LOCAL",())}}
        stage_inputs(t,case,files)
        if profile is incremental:
            roles = {incremental.PREVIOUS:prior_import(t,base,tag,files,intent),**roles}
        program = translate(t,base,tag,files,profile)
        profile.library().campaign.screen(program)
        artifacts,imports,axioms = compile_roles(t,base,case,tag,profile,dict(Program=program,**roles))
        # No executed answer, native result or trace is an input to the symbolic proof.
        answers = intent["spec"]["allowed"]
        if profile is protocol:
            unchanged(base,files)
            obs = protocol.observe(t,base,tag,intent["case"],LEAN,GEN,SEARCH)
            same([(x["picks"],x["visible"]) for x in obs["fixed"]],intent["spec"]["fixed"],"picks")
            same(obs["complete"],intent["spec"]["smallVisible"],"exhaustive domain")
            unchanged(base,files)
        else:
            need(len(answers)==1,"only deterministic singleton native profiles registered")
            answer, = answers
            flags = getattr(profile,"FLAGS",())
            nodes = str(getattr(profile,"NODES",500000))
            unchanged(base,files)
            same(t.run(tag+"fixed",[CLI,*flags,"case.cpp"],cwd=base),f"ok {answer}\n","fixed observation")
            unchanged(base,files)
            same(t.run(tag+"all",[CLI,"--all","--nodes",nodes,"--fuel","2000",*flags,"case.cpp"],cwd=base),
                 f"complete\nok {answer}\n","bounded exploration")
            unchanged(base,files)
            same(t.run(tag+"native",[GEN,"native","case.cpp",*getattr(profile,"NATIVE_FLAGS",())],cwd=base),f"{answer}\n"*4,"native membership")
            unchanged(base,files)
            obs = dict(fixed=answer,complete=[answer],native=[answer]*4)
        unchanged(case,files)
        row = dict(**intent,stage="pass",artifacts=artifacts,imports=imports,reports=axioms,
                   controls=profile.CHECKS,roleVisibility=profile.ORDER,bodyClass=profile.CONFIG["bodyClass"],
                   observations=obs)
        reports.append(row)
        t.put(case/"result.json",row)
    return reports


def replays(t,p,part,results):
    # scripts/framework_replay.py cases accepts a complete case manifest.
    # The retained modules are copies of the separately elaborated opaque roles.
    for i,result in enumerate(results):
        point = result["point"]
        if part=="boundaries":
            same(point,"edge-"+str(i),"boundary coordinate")
            value = p.EDGES[i]
        else:
            value, = draw(t,p,"redraw-"+str(i),"draw",
                          options=dict(EPHYRA_REPLAY=point,EPHYRA_TESTS="0"),goal=1)
        same(p.generate(value)[0],result["case"],"coordinate replay")
    folder = t.folder/"replay"
    line = t.run("isolated",cases(t.folder.parent,p.MODE,part),seconds=len(results)*LIMIT*2+60)
    same(line,"".join(f"{i:03d} pass \n" for i in range(len(results)))+str(folder/"summary.json")+"\n",
         "isolated acknowledgements")
    need(folder.resolve(strict=True)==folder and folder.is_dir(),"replay directory")
    t.dirs.add(folder)
    t.material(folder/"summary.json")
    for i in range(len(results)):
        for step in ("inventory","kernel"):
            t.material(folder/f"{i:03d}.{step}.log")
    summary = replay.validated(folder)
    same([summary[k] for k in ("input","script_sha256","lean_path","seconds","rss_mib","threads","passed")],
         [str(work(t.folder.parent,p.MODE,part.removesuffix("-check"))/"cases"),fingerprint(ROOT/REPLAY),
          SEARCH,LIMIT,RSS,1,len(results)],"independent check input")
    for i,(row,expected) in enumerate(zip(summary["rows"],results,strict=True)):
        same([row["directory"],row["point"],row["modules"]],[f"{i:03d}",expected["point"],sorted(p.ORDER)],
             "independent case")
        same({m:r["imports"] for m,r in row["graph"].items()},expected["imports"],"case import closure")
        lines = (folder/f"{i:03d}.inventory.log").read_text().splitlines()
        staged = Path(lines[0].split("\t")[1]).parent
        need(staged.parent==folder and not os.path.lexists(staged),"unexpected replay root")
        same([s.split("\t")[0] for s in lines],sorted(p.ORDER),"argument order")
        for step in row["stages"]:
            need(type(step["wall_s"]) in (int,float) and 0<step["wall_s"]<=LIMIT and
                 0<integer(step["peak_kib"])<=RSS*1024,"kernel stage limit")
        for name in p.ORDER:
            entry = row["files"][name]
            same([entry["source_sha256"],entry["olean_sha256"]],
                 [expected["artifacts"][name+x] for x in (".lean",".olean")],"replayed objects")
    return dict(path=str(folder),summary=fingerprint(folder/"summary.json"),
                cases=len(results),arguments=summary["module_count"],imports=summary["case_imports"])


def perform(t,src,pin,profile,index,frozen,opened,prior,rows):
    part = PARTS[index]
    mode = profile.MODE
    lower = prior[-1]["endNs"] if prior else frozen["endNs"]
    seed = None
    if index>=3:
        start,seed = opening(frozen,opened,mode,prior[2])
        lower = max(lower,start)
    elif part=="fixed":
        seed = profile.SEED
    need(t.lo>=integer(lower),"owner overlaps prerequisite")
    if part.endswith("-check"):
        samples = rows[-1]["samples"]
    else:
        samples = generate(t,profile,part,seed)
    checked = replays(t,profile,part,samples) if part.endswith("-check") or part=="boundaries" else None
    expected = len(profile.EDGES) if part=="boundaries" else 6
    same(len(samples),expected,"generated sample count")
    files = t.finish()
    usage = [dict(name=e["name"],wallNs=e["endNs"]-e["startNs"],peakKiB=e["peakKiB"],
                  userUs=e["userUs"],systemUs=e["systemUs"]) for e in t.events]
    hi = t.clock() if t.writing else t.record["endNs"]
    need(t.last<=integer(hi),"incomplete owner interval")
    return dict(schema=SCHEMA,review=pin,revision=src["commit"],command=key(t.job),mode=mode,part=part,
                previous=[s["sha256"] for s in prior],freeze=key(frozen),open=key(opened) if index>=3 else None,
                startNs=t.lo,endNs=hi,events=t.events,files=files,samples=samples,checked=checked,
                costs=usage,otherNs=hi-t.lo-sum(e["wallNs"] for e in usage),acceptance=False)


def validate(root,src,commands,pin,mode,frozen,opened,before,target):
    need(mode in PROFILES and type(before) is list and len(before)<=len(PARTS),"unregistered or bad prefix")
    need((opened is not None)==(target>=3),"early or missing seed opening")
    same(commands,jobs(root,src),"family bindings")
    seal(src,pin,frozen)
    if target>=3:
        opening(frozen,opened,mode,before[2])
    rows = []
    for i,stamp in enumerate(before):
        job = commands[keys(mode)[i]]
        folder = root/job["output"]
        path = regular(folder/"receipt.json")
        data = c.read(path,sha(stamp["sha256"]))
        same(stamp,dict(command=key(job),startNs=data["startNs"],endNs=data["endNs"],exit=0,
                        sha256=fingerprint(path)),"authenticated owner")
        trace = Trace(folder,job,data["startNs"],record=data)
        item = perform(trace,src,pin,PROFILES[mode],i,frozen,opened,before[:i],rows)
        same(data,item,"observation "+job["output"])
        rows.append(item)
    return rows


def stable(root,src,commands,pin,mode,frozen,before,rows):
    # No concurrent writer is authorized to touch the build or the prior cases.
    sources(src)
    seal(src,pin,frozen)
    for ident,stamp,row in zip(keys(mode)[:len(before)],before,rows,strict=True):
        folder = root/commands[ident]["output"]
        same(fingerprint(folder/"receipt.json"),stamp["sha256"],"receipt drift")
        for filename,h in row["files"].items():
            same(fingerprint(folder/filename),h,"retained file "+filename)


def produce(root,src,commands,pin,mode,frozen,opened,before,index,invoke,clock=time.monotonic_ns):
    """One new owner. All predecessor stamps and seals must be authenticated by the caller."""
    need(type(index) is int and index==len(before)<len(PARTS),"wrong owner")
    start = clock()
    rows = validate(root,src,commands,pin,mode,frozen,opened,before,index)
    need(all(not os.path.lexists(root/commands[k]["output"]) for k in keys(mode)[index:]),"existing owner")
    job = commands[keys(mode)[index]]
    folder = root/job["output"]
    folder.mkdir(mode=0o700)
    t = Trace(folder,job,start,invoke=invoke,clock=clock)
    try:
        data = perform(t,src,pin,PROFILES[mode],index,frozen,opened,before,rows)
        stable(root,src,commands,pin,mode,frozen,before,rows)
        end = integer(clock(),data["endNs"])
        data["otherNs"] += end-data["endNs"]
        data["endNs"] = end
        path = folder/"receipt.json"
        with path.open("xb") as out:
            out.write(encode(data)+b"\n")
        return dict(command=key(job),startNs=start,endNs=end,exit=0,sha256=fingerprint(path))
    except BaseException as error:
        with (folder/"failure.json").open("xb") as out:
            out.write(encode(dict(command=key(job),review=pin,startNs=start,endNs=clock(),
                                  events=t.events,pending=t.pending,error=type(error).__name__))+b"\n")
        raise


def check(root,src,commands,pin,mode,frozen,opened,before):
    """Read an authenticated prefix, including fixed-check before any fresh disclosure."""
    need(0<len(before)<=5,"empty or excess prefix")
    rows = validate(root,src,commands,pin,mode,frozen,opened,before,len(before)-1)
    stable(root,src,commands,pin,mode,frozen,before,rows)
    return dict(schema=SCHEMA,status="checked-prefix",review=pin,mode=mode,revision=src["commit"],
                completed=[r["part"] for r in rows],remaining=list(PARTS[len(rows):]),
                receipts=[s["sha256"] for s in before],
                fixedChecked=len(rows)>=3,freshChecked=len(rows)==5,
                isolated=[r["checked"] for r in rows if r["checked"]],
                costs=[dict(part=r["part"],elapsedNs=r["endNs"]-r["startNs"],otherNs=r["otherNs"],
                            events=r["costs"]) for r in rows],
                acceptance=False,credits=0)
