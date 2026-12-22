"""Incremental source review of two pinned development surfaces. No gate or execution."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

# Different studies. Never substitute the old Combined, or merge source sets across them.
FOUR = "94031332a6db2b5f994672117f380f2d08d40f9d2fbe12e4a942681eac9eccec"
AB = "02d74885d200dd5f53cfbeff70eb186e370f0e6e1dc223b68a1ef4cee744d3aa"
P = "tests.framework.invoke."
COST = "verification/deterministic/applications/costs/"
INVOKE = "tests/framework/invoke/"
FILES = {
    INVOKE+"expected.json": "acbce9e183c268c3d351a83d626472fb7f5bdeef0537024bad9b9772c664c526",
    INVOKE+"active/jobs.json": "cecad2eda33a3aadbf9feb99ff01c0b620f13ab379517e7d6d6654748d194482",
    COST+"invoke_spans.json": "bf357046607aee50ac8b88cb45e3d02188e0981d660d116369cf21ab78e92a97",
    COST+"scope.json": "c0f87cd8aaf6b77cb3a5177d6a95da6fd8793e9e5cd0a59621495a86a2e9fdfb"}
# Representative public declarations forbidden as proof dependencies by the original reader.
# Verify availability at the recorded source hash, independently of term reachability.
WATCH = {
    "Theseus.Applications.QueueTransitions": ("Theseus.Applications.Bounded", "push"),
    "Theseus.Applications.QueueAPI": ("Theseus.Applications.Bounded", "certified implementation"),
    "Theseus.Applications.OwnerBasic": ("Theseus.Applications.Owner", "giveUp"),
    "OwnerLifetime": ("Owner.Client", "transferMain"),
    "AccumulatorClient": ("Accumulator.Client", "verify"),
    "CombinedClient": ("Combined", "test total move src dst held first second inner main Declare"),
    "CombinedBindings": ("Combined.Native", "abChecked baChecked"),
    "PairedPublic": ("ProjectedScope", "reverse")}
SKIP = {"Init","Std","Lean","Qq","Batteries","Iris","Lake"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pinned(path, expected):
    require(path.is_file() and path.resolve() == path.absolute(), "missing or indirect "+str(path))
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == expected, "unreviewed observation or policy "+str(path))
    return json.loads(raw)


def local(root, module):
    require(all(re.fullmatch(r"[A-Za-z0-9_']+", p) for p in module.split(".")), "module path")
    roots = [""] if "." in module else ["tests/framework/"+p for p in
        ("","clients","edits","derived","derived/owners")] + ["verification/deterministic/pair"]
    paths = [root/p/(module.replace(".","/")+".lean") for p in roots]
    found = [p for p in paths if p.is_file()]
    require(len(found)==1 and found[0].resolve()==found[0], "ambiguous or missing source "+module)
    return found[0]


def ledger(spans, scope):
    labels = {}
    for path, spec in spans["files"].items():
        labels[path] = (spec["sha256"], [(lo,hi,k) for lo,hi,k,*_ in spec["rows"]])
    codes = dict(s="setup",h="hint",z="audit",p="proof",a="adapter",c="specification",
                 m="model",r="representation",i="invariant")
    for path, text in scope["lines"].items():
        require(path not in labels, "ambiguous review")
        rows, start = [], 1
        for span in text.split():
            last, code = span.split(":")
            rows.append((start,int(last),codes[code]))
            start = int(last)+1
        labels[path] = (None,rows)  # source identity comes from the separately fixed AB observation
    return labels


def inspect(root, module, source, labels):
    path = local(root,module)
    rel, raw = path.relative_to(root).as_posix(), path.read_bytes()
    item = dict(file=rel,recorded=source["sha256"],current=sha256(raw).hexdigest())
    if item["current"] != item["recorded"]:
        return dict(item,state="source-drift")
    lines = raw.decode().splitlines()
    if source["generated"]:
        return dict(item,state="translation")
    if module in WATCH:
        namespace, names = WATCH[module]
        require("namespace "+namespace in lines, "declaration namespace")
        public = {}
        for n in names.split():
            loc, = [i for i,s in enumerate(lines,1) if re.match(r"^(?:theorem|def) "+n+r"\b",s)]
            public[namespace+"."+n] = loc
        item["available"] = public
    if source["patterns"]:
        item["flags"] = source["patterns"]
    if rel not in labels:
        return dict(item,state="outside-line-review")
    pin, rows = labels[rel]
    require(pin in (None,item["recorded"]), "stale source label "+rel)
    start = 1
    for lo,hi,_ in rows:
        require(start==lo<=hi,"invalid span "+rel)
        start = hi+1
    require(start==len(lines)+1, "incomplete spans "+rel)
    return dict(item,state="line-reviewed",spans=rows)


def surface(worker, observed, claims):
    imports = observed["imports"]
    seen, todo = set(), [P+worker]
    while todo:
        mod = todo.pop()
        if mod in seen or mod.split(".")[0] in SKIP:
            continue
        require(mod in imports, "unrecorded import "+mod)
        seen.add(mod)
        todo.extend(imports[mod])
    require(seen == set(imports), "unreachable module")
    reg = observed["registrations"]
    names = {r["name"] for r in reg}
    used = {n for c in claims.values() for n in c["registrations"]}
    require(reg and all(r["module"] in seen for r in reg) and used <= names,
            "registration origin")
    require(len(names) == len(reg), "ambiguous registration name")
    labels = {r["name"] for r in reg if r["role"]=="label"}
    return dict(visible=len(reg),byRole=dict(Counter(r["role"] for r in reg)),
                reachedByName=sorted(used),labelsOutsideClaims=sorted(labels-used),
                workerHooks=[r["name"] for r in reg if r["module"].startswith(P)])


def stage(root, worker, case, sources, labels, inventory, details=False):
    arms, command = case.get("arms",case), case["workers"][worker]
    one, explicit = arms["invoke-"+worker], arms["explicit-"+worker]
    def without_lines(arm):
        # Only source positions differ between the two recorded graphs.
        return dict(arm,claims={n:{k:v for k,v in c.items() if k!="lines"} for n,c in arm["claims"].items()})
    require(without_lines(one)==without_lines(explicit),"arm discrepancy")
    claims = one["claims"]
    require(claims,"claim inventory")
    callback = surface(worker,one,claims)
    external = sorted(one["externalSourceModules"])
    modules = sorted(set(one["imports"])-set(external))
    require(len(modules)+len(external)==len(one["imports"]), "translation scope")
    for m in modules:
        if m not in inventory:
            inventory[m]=inspect(root,m,sources["invoke/"+m if m.startswith(P) else m],labels)
    if details:
        callback["entries"] = []
        for r in one["registrations"]:
            owner = inventory.get(r["module"])
            status = owner["state"] if owner else "external"
            spans = []
            if status == "line-reviewed":
                a, b = r["lines"]
                spans = [row for row in owner["spans"] if row[0] <= b and a <= row[1]]
            callback["entries"].append(dict(r, sourceStatus=status, overlappingSpans=spans))
    src = inventory[P+worker]
    require(src["state"]=="line-reviewed" and not src.get("flags"),"unreviewed worker")
    text = command["manualPrefix"]+command["command"]+"\n\nend InvokeCases\n"
    require(sha256(text.encode()).hexdigest()==src["current"],"worker outside command")
    start = command["line"]
    end = start+len(command["command"].splitlines())-1
    require(start==1+command["manualPrefix"].count("\n") and
            all(c["lines"]==[start,end] for c in claims.values()),"misattributed proof")
    legacy = {n for m in modules for n in inventory[m].get("available",{})}
    for k,c in claims.items():
        require(legacy <= set(c["rejected"]) and not legacy.intersection(c["type"]+c["value"]),
                "predecessor dependency "+k)
    counts = Counter(inventory[m]["state"] for m in modules)
    return dict(worker=worker,site=[start,end],claims=sorted(claims),providers=command["providers"],
                directImports=one["imports"][P+worker],
                callbacks=callback,modules=modules,counts=dict(counts),external=external,
                stale=[m for m in modules if inventory[m]["state"]=="source-drift"],
                excludedButVisible=sorted(legacy),exposure="legacy" if legacy else "unresolved")


def review(root, earlier, selected, details=False):
    cfg = {p:pinned(root/p,h) for p,h in FILES.items()}
    labels = ledger(cfg[COST+"invoke_spans.json"],cfg[COST+"scope.json"])
    old, active = pinned(earlier,FOUR), pinned(selected,AB)
    inventory, results = {"earlier":{},"selected":{}}, []
    for job, profile in zip(cfg[INVOKE+"active/jobs.json"],cfg[INVOKE+"expected.json"]["cases"],strict=True):
        name = job["id"]
        origin, packet, case = (("selected",active,active["case"]) if name=="combined"
                                else ("earlier",old,old["cases"][name]))
        require(case.get("profile",profile)==profile and name==profile["name"], "input profile")
        require(set(job["proof"])==case["workers"].keys(), "worker roster")
        both = case["checks"]
        expected = ["tests.framework.KernelDeps","tests.framework.AuditModules",P+"Check"]
        expected += [P+m for m in job["support"]+job["proof"]+[job["audit"]]]
        require(both["invoke"]==both["explicit"] and both["invoke"]["replay"]==expected,"reported checks")
        stages = [stage(root,w,case,packet["sources"],labels,inventory[origin],details) for w in job["proof"]]
        legacy = any(s["excludedButVisible"] for s in stages)
        for s in stages:
            s["visibleModules"] = len(s["modules"])+len(s["external"])
            if not details:
                del s["modules"]
        # Line categories identify work to review. An adapter span is not proof of misuse.
        support = {}
        for helper in job["support"]:
            item = inventory[origin][P+helper]
            require(item["state"]=="line-reviewed","support review drift "+helper)
            support[helper]=[r for r in item["spans"] if r[2] in ("proof","adapter","hint")]
        results.append(dict(case=name,origin=origin,requested=profile["class"],target=profile["answer"],
                            supportReview=support,stages=stages,audit=job["audit"],
                            bundleExposure="legacy" if legacy else "unresolved",automaticCredit=False))
    rows = [s for item in results for s in item["stages"]]
    claims = [c for row in rows for c in row["claims"]]
    require(len(rows) == 8 and len(claims) == len(set(claims)) == 47, "worker or role inventory")
    return dict(schema="theseus.invoke-availability/1",observations=dict(earlier=FOUR,selected=AB),
                workers=len(rows), rolesPerArm=len(claims),
                scope="two development observations",cases=results,sources=inventory if details else None,
                unresolved=["support independence and unrelated reuse","generator and hint review",
                            "fresh native and imported object identities","audit and launcher availability",
                            "first attempt and repair history"],acceptance=False)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("earlier",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("--details",action="store_true",help="include module paths, digests and source spans")
    args=parser.parse_args()
    print(json.dumps(review(Path.cwd(),args.earlier,args.selected,args.details),sort_keys=True,indent=2))
