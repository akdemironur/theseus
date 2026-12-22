"""Four shift mechanisms at each of two identical closed consumer cuts.

One independent, fully charged observation per approved serial slot. No dispatch.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import time

ROOT = Path.cwd()
BASE = "verification/deterministic/"
SELF = BASE+"b1_transport.py"
sys.path.insert(0, str(ROOT/BASE))
import b1_infer as n
import b1_linked_infer as j
import b1_links as links
from b1_infer import (cov, need, same, fields, key, digest, stage_row, stage_file, replay, intval, catalog)

SCHEMA = "theseus.b1-transport/1"
CAP = dict(n.CAP, fresh=False)
DIR = "tests/framework/shift/"
MEASURED, RESULT, CONTROL, AUDIT = "ShiftRoutes ShiftResults ShiftReject ShiftAudit".split()
SHIFT = "DirectA DirectB PrefixBinding Stable StableControls GeneralA GeneralB ShiftClients".split()
ARMS = {"prefix-rebuild":"prefix", "manual-parameterization":"manual",
        "stable-name":"stable", "transport":"transport"}
SITES = {"api-a":("A","BA"), "api-b":("B","AB")}
PINS = {
    BASE+"pair/routes.sha256": "f166264168dbe8bdba999d5bef5a42fc1f8b670b8911edab278c2b071192d83a",
    BASE+"pair/routes.sh": "d3e291924799d44473cafec5d8074f5591a87c615eda1f019211adfa8bcc9888",
    BASE+"pair/generate.py": "9662245b77cf4ef7df01a8d2ed70854e3ef10e3da05d10a77bd0e5a6f85d15e5",
    BASE+"pair/route_costs.py": "fb62775048c3f4869c28b903c6e74bdf7d88e29e18b562ec59e623ed4be49802",
    BASE+"package-audit/check.py": "88ea11a44e91a10ad1247c39980bfee5bdf49ba0e7b885b8e5544744c15f7807",
    BASE+"packages/A.json": "78e785ea56d262840c70405045988746acbb067c673747341d539f61777725aa",
    BASE+"packages/B.json": "d4b7a598ab34c129b6db7c7a7e3635fac32651f4a12e5f5c35b795677b1b61be",
    BASE+"packages/Both.json": "fac3065630b95d0812be532af5e1e09ef07b78459bc70545439a73dca9d049b4",
    "tests/framework/Transport.lean": "0c9f6857fc4460b946b04884789f847c5208caba688e4405abccde4c61aba67f",
}


def pins():
    out = PINS.copy()
    for f, h in PINS.items():
        same(digest(ROOT/f), h, "reviewed transport input "+f)
    for row in (ROOT/BASE/"pair/routes.sha256").read_text().splitlines():
        h, f = row.split("  ")
        need(f not in out, "repeated route pin")
        same(digest(ROOT/f), h, "reviewed route source "+f)
        out[f] = h
    return out


def helper(path):
    f = BASE+path
    same(digest(ROOT/f), PINS[f], "reviewed reader")
    spec = importlib.util.spec_from_file_location("transport_reader", ROOT/f)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def roster(slots):
    same([(s["case"],s["arm"]) for s in slots], [(c,a) for c in SITES for a in ARMS], "transport order")


def controls(slot):
    out = {"selection:same-name-changed-lookup":"Pair.Stable.changedLookup"}
    if slot["case"] == "api-b":
        out.update({"selection:same-signature-changed-destructor":"Pair.Stable.changedCleanup",
                    "proof:lost-unmapped-frame":"ShiftReject.lostOutside"})
    out.update({"proof:missing-order":"TransportTest.rejectDroppedChoice",
                "proof:unmapped-position":"ShiftReject.position", "audit:reproved-target":"ShiftReject.rebuilt"})
    return out


def endpoints(slot):
    side, order = SITES[slot["case"]]
    method = ARMS[slot["arm"]]
    op = "advance" if side=="A" else "destroy"
    return dict(embedding="LinkedShift.to"+order, transport="Transported."+op,
                operation="ShiftRoutes."+method+side, client="Combined.Native.client"+order,
                link="ShiftRoutes."+method+order, adequacy="ShiftResults."+method+order,
                witness=["Combined.Reachable."+k+order for k in ("walk","storage")])


def base_slots(matrix):
    row, = [r for r in matrix["rows"] if r["id"]=="transport"]
    same(key(row), "649965ff39bd25b25b0256a6339ac884fbb119334f04ce1255383a774f4fedc3", "transport policy")
    result = {}
    for slot in cov.slots(dict(matrix, rows=[row]), []):
        same([slot[k] for k in "trial protocol output lane input cohort condition".split()],
             [1,"compare","first","serial","domain-assisted","public",None], "transport scope")
        same(slot["controls"], list(controls(slot)), "transport controls")
        same(slot["replay"], list(endpoints(slot)), "transport replay")
        result["slot/"+slot["slot"]] = slot
    roster(list(result.values()))
    return result


def archives():
    return [DIR+m+".lean" for m in (MEASURED, RESULT, AUDIT)]


def ranges(m):
    """Inclusive cuts in the reviewed, hash-pinned originals."""
    lines = (ROOT/(DIR+m+".lean")).read_text().splitlines(True)
    return lambda start, end: "".join(lines[start-1:end])


def projections(slot):
    a, side = SITES[slot["case"]]
    b = int(a=="B")
    i = list(ARMS).index(slot["arm"])
    method = ARMS[slot["arm"]]
    prefix_b = i==0 and b
    op, link = method+a, method+side
    first, last = ((18+2*b,19+2*b),(24+b,24+b),(28+b,28+b),(32+b,32+b))[i]
    extra = [["Direct"+a]+(["PrefixBinding"] if b else []), ["General"+a], ["Stable","General"+a], []][i]
    cut = ranges(MEASURED)
    app = cut(1,1)+"".join("import "+x+"\n" for x in extra)+cut(6,11)+cut(12+b,12+b)+"\n"
    app += (cut(15,16) if prefix_b else "")+cut(first,last)+cut(35+3*i+b,35+3*i+b)
    app += (cut(47,47) if prefix_b else "")+cut(48+4*i+b,48+4*i+b)+cut(50+4*i+b,50+4*i+b)+cut(64,64)
    cut = ranges(RESULT)
    obs = cut(1,26)+cut(27+5*i+2*b,28+5*i+2*b)+cut(46,60)+cut(61+2*i+b,61+2*i+b)+cut(69,71)
    cut = ranges(AUDIT)
    audit = cut(1,3)+"import PrefixBinding\nimport GeneralA\nimport GeneralB\nimport TransportDeps\nimport ShiftReject\n"
    audit += cut(4,33).replace(",``aggregateB", "" if not prefix_b else ",``aggregateB")
    audit += (cut(40,42) if i==2 else "")+(cut(47,47) if i==3 else "")+cut(48,48)
    check, length = ((34+2*b,2),(38+b,1),(43+2*b,2),(49+2*b,2))[i]
    audit += cut(check,check+length-1)
    audit += f"""  checkPass env [``ShiftReject.position,``TransportTest.rejectDroppedChoice{',``ShiftReject.lostOutside' if b else ''}] [] []
  checkPass env [``ShiftReject.rebuilt] [] [``General{a}.provider]
  let accepted ← try
    checkPass env [``ShiftReject.rebuilt] direct []
    pure true
  catch err =>
    unless (← err.toMessageData.toString).contains "depends on forbidden" do throw err
    pure false
  if accepted then throwError "accepted a direct reproof as transport"
"""
    audit += cut(53,55)+f"  let links{a} := [(``{op},``{link},``ShiftResults.{link})]\n"
    audit += f"  let allMethods := links{a}.map Prod.fst\n"+cut(63,78)+cut(79+2*b,80+2*b)+cut(83,91)
    return {MEASURED:app, RESULT:obs, CONTROL:reject(a,side), AUDIT:audit}


def reject(a, side):
    """Use the live target binding, the same operation cut and the simultaneous ticket check."""
    name, fn, ri, fi = ("Advance","advance",1,6) if a=="A" else ("Destroy","destroy",3,15)
    lost = "" if a=="A" else """
open TransportWitness

def lost : Memory :=
  { target 7 with blocks := (target 7).blocks.setIfInBounds total.root none }

theorem lostOutside :
    (checkBatch (target 7) (batch 7)).isSome = true ∧
    (checkBatch lost (OwnerDestroy.resources receiver held)).isSome = true ∧
    (checkBatch lost (batch 7)).isSome = false := by
  decide +kernel

#print axioms lostOutside
"""
    return f"""import ShiftClients
import General{a}
import LinkedShift
import Transport
import TransportWitness

noncomputable section
namespace ShiftReject
open Theseus Theseus.Logic Theseus.Logic.Indexed
set_option maxHeartbeats 3000000

theorem position : ¬ ShiftTest.{a.lower()}.Checked Pair.{a.lower()} Pair.client{side} ShiftTest.{fn} 0 1 {ri} 1 := by
  intro bad
  have wrong : (Pair.client{side}.funcs[1]?).map Func.name ≠
      (Pair.client{side}.funcs[{fi}]?).map Func.name := by decide +kernel
  exact wrong (congrArg (Option.map Func.name) (bad.targetDecl.trans LinkedShift.to{side}.targetDecl.symm))

theorem rebuilt : ShiftClients.{name} := General{a}.target

#print axioms position
#print axioms rebuilt
{lost}
end ShiftReject
"""


def support():
    """Only the literal imports reachable from the projected audit enter the job."""
    pins()
    flat = {m:DIR.rstrip("/") for m in SHIFT}
    native = {}
    gen = n.phases.generate
    for package in ("A","B","Both"):
        spec = json.loads((ROOT/BASE/"packages"/(package+".json")).read_text())
        for p in spec["parts"]:
            for m in p["modules"]:
                same(flat.setdefault(m,p["root"]),p["root"],"ambiguous module "+m)
        for t in spec["translations"]:
            m = t["mod"]
            need(m not in native and m not in flat,"duplicate native binding")
            u = gen.UNITS[m]
            same(t, dict(mod=m,decl=u.name,includes=[str(gen.SRC/r) for r in u.roots],
                         headers=[str(gen.SRC/h) for h in u.headers],
                         client=(str(gen.SRC/u.client) if u.client else "")), "translation recipe "+m)
            native[m] = dict(definition=u.name, files=u.sources(), flags=u.command(Path(m+".lean"))[6:])
    same(sorted(native),sorted(gen.UNITS),"all pair inputs")
    return flat, native


def design(folder, slot, deps=None):
    flat, native = deps or support()
    texts = projections(slot)
    graph = {}

    def visit(m):
        if m in graph or m.partition(".")[0] in catalog.EXTERNAL:
            return
        if m in texts:
            need(m not in flat and m not in native, "shadowed generated module")
            base, path = str(folder), str(folder/(m+".lean"))
            imports = re.findall(r"^import (\S+)$", texts[m], re.M)
        elif m in native:
            base, path, imports = "@translations", m+".lean", ["Theseus.Declarations"]
        else:
            if m in flat:
                base = flat[m]
                path = str(Path(base)/(m.replace(".","/")+".lean"))
            else:
                need(m.startswith(("Theseus.","tests.framework.")), "unregistered flat import "+m)
                base, path = catalog.source(m)
            imports = catalog.imports(m,path)
        graph[m] = dict(base=base,path=path,imports=imports,compile=not m.startswith("Theseus."))
        for dep in imports:
            visit(dep)

    visit(AUDIT)
    case = links.restrict(AUDIT,graph,native)
    same(sorted(case["native"]),sorted(native),"native header, client and both orders")
    order = case["order"]
    same([m for m in order if m in texts],list(texts),"observation order")
    deps = set(SHIFT+"LinkedShift Transport TransportDeps TransportWitness PairBindings CombinedWitness".split())
    need(deps.issubset(order) and not {"CombinedResults","CombinedRealization"}.intersection(graph),
         "missing control or leaked result")
    need("Theseus.Framework.TransportBody" not in links.restrict("Stable",graph,native)["graph"],
         "changed stable duplicate context")
    positive = links.restrict(MEASURED,graph,native)["order"]
    same(order[:len(positive)],positive,"preloaded control")
    need(not {RESULT,CONTROL,AUDIT,"CombinedWitness","StableControls","TransportDeps"}.intersection(positive),
         "downstream proof visible to positive root")
    need({"Accumulator","OwnerDestroy","CombinedMethods","Transported","LinkedShift"}.issubset(positive),
         "source or transport context missing")
    return texts, case


def inputs(case, texts):
    generated = {case["graph"][m]["path"] for m in texts}
    active = set(links.inputs(case))-generated
    need(not active.intersection(archives()), "unprojected comparison in active graph")
    return sorted(active | set(pins()) |
                  {SELF,n.SELF,j.SELF,BASE+"b1_order.py",BASE+"b1_coverage.py"})


def sources(slots):
    roster(slots)
    files, deps = set(), support()
    for slot in slots:
        texts, case = design(ROOT, slot, deps)
        files.update(inputs(case, texts))
    return sorted(files)


def location(root, src):
    j.location(root, src)
    same(str(Path(__file__).resolve()), str(ROOT/SELF), "installed transport controller")
    same(src["files"][SELF]["sha256"], digest(ROOT/SELF), "controller revision")


def command(root, src, slot, system):
    out = "transport-"+slot["slot"]
    folder = root/out
    work = folder/"trial/objects"
    spec = dict(policy=key(slot), lane="serial", revision=src["commit"])
    argv = [system["tools"]["lean"]["path"], "-j1", "-R", str(folder), "-o",
            str(work/(MEASURED+".olean")), str(folder/(MEASURED+".lean"))]
    return dict(keys=["slot/"+slot["slot"]], output=out, revision=src["commit"],
                policy=key([spec]), lane="serial", condition=None, argv=argv, env=replay.env(work,system))


def bind(root, src, slot):
    location(root, src)
    same(slot, base_slots(cov.policies()[1])["slot/"+slot["slot"]], "unapproved transport slot")
    return command(root, src, slot, n.environment())


def proposals(root, src, slots, routes, matrix, system):
    base = base_slots(matrix)
    subset = {k:s for k,s in slots.items() if s["row"] == "transport"}
    same([k for k,s in subset.items() if s["protocol"]=="compare"], list(base), "transport roster")
    jobs, missing, wave = {}, {}, 0
    for k,s in subset.items():
        if s["protocol"] != "compare":
            missing[k] = "no transport promotion recipe"
            continue
        same(s, base[k], "base transport slot")
        job = command(root, src, s, system)
        if routes is not None:
            route = routes[k]
            same([route[f] for f in ("command","output","ordinal")],
                 [key(job),job["output"],0], "approved transport command")
            need(wave < intval(route["wave"], 1), "serial comparison order")
            wave = route["wave"]
        jobs[k] = job
    return jobs, missing


def project(root, src, slots, routes=None):
    location(root, src)
    return proposals(root, src, slots, routes, cov.policies()[1], n.environment())


def approved(release, snapshot, plan, review, pin, root):
    routes = dict(cov.check(release,snapshot,plan,review,pin)["final"])
    lock = cov.read(review,pin)
    src = cov.read(snapshot,lock["snapshot"])["source"]
    _, matrix, panel = cov.policies()
    slots, _ = cov.inventory(matrix,panel,lock["decisions"])
    return src, *project(root,src,slots,routes)


def steps(folder, ctx):
    trial = folder/"trial"
    system = ctx["system"]
    env = replay.env(trial/"objects",system)
    for name, argv, output in replay.commands(trial,ctx["case"],system,False):
        yield dict(name=name,argv=argv,env=env,cwd=str(ROOT),output=output)


def report(reader, case, texts, m, raw):
    """Exact imported assumptions. Two physical Stable proofs share a public name."""
    source = texts[m] if m in texts else (ROOT/case["graph"][m]["path"]).read_text()
    result = reader.audit_text(m,source,raw,set(case["graph"]))
    expected = []
    if m == AUDIT:
        expected = [["Theseus.Framework.Transport."+suffix,"Stable","Theseus.Framework.TransportBody"]
                    for suffix in ("Shift.action.eq_1","Action.mk.congr_simp")]
    same(result["duplicateOccurrences"],expected,"unexpected proof occurrence "+m)
    if m in texts or m in SHIFT:
        ns = "Pair.Stable" if m.startswith("Stable") else m
        names = [ns+"."+k for k in re.findall(r"^#print axioms (\S+)",source,re.M)]
        same([name for name,_ in result["axioms"]],names,"axiom identity "+m)
        need(len(names)==len(set(names)), "nonunique named reports")
    return result


def roles(slot, observed):
    """Bind each replay role and control to an actual, unique named print in its owner."""
    ep = endpoints(slot)
    same(list(ep),slot["replay"],"ordered proof roles")
    owners = dict(embedding="LinkedShift",transport="Transported",operation=MEASURED,
                  client="CombinedLinks",link=MEASURED,adequacy=RESULT,witness="CombinedWitness")
    required = [(owners[role],n) for role,ns in ep.items() for n in (ns if type(ns) is list else [ns])]
    required.extend([("LinkedShift","LinkedShift.resume"), ("LinkedShift","LinkedShift.seven"),
                     ("StableControls","Pair.Stable.noLiteralPrefix"),("Transport","TransportTest.fixedAgrees")])
    for name in controls(slot).values():
        m = "StableControls" if name.startswith("Pair.") else "Transport" if name.startswith("TransportTest.") else CONTROL
        required.append((m,name))
    for m,name in required:
        same([n for n,_ in observed[m]["axioms"]].count(name),1,"named role "+name)
    return ep


def pair_scope(files, arm):
    """A second lens only. Never add paired slices to per-slot whole files."""
    reader = helper("pair/route_costs.py")
    same(list(reader.ARMS.values()),list(ARMS),"paired arms")
    code, = [c for c,a in reader.ARMS.items() if a==arm]
    shared, added, other = {}, {}, {}
    priced = set()
    for path, spans in reader.source_files():
        f = str(path)
        need(f not in priced,"duplicate paired source")
        priced.add(f)
        raw = (ROOT/path).read_text()
        counts = [len(n.meter.WORD.findall(line)) for line in
                  n.meter.strip_comments(raw,".lean").split("\n")[:len(raw.splitlines())]]
        same(sum(counts),files[f],"partition token count "+f)
        prior = 0
        for hi,mask,label in spans:
            if hi is None:
                hi = len(counts)
            need(prior < hi <= len(counts),"paired interval "+f)
            dest = shared if mask=="*" else added if code in mask else other
            dest[label] = dest.get(label,0)+sum(counts[prior:hi])
            prior = hi
        same(prior,len(counts),"unpriced paired tail "+f)
    whole = sum(files[f] for f in priced)
    inc = sum(added.values())
    same([len(priced),whole,sum(shared.values()),inc],
         [41,75379,26940,dict(P=4417,M=5242,S=7682,T=7147)[code]],"paired source budget")
    same(whole,sum(shared.values())+inc+sum(other.values()),"paired coverage")
    return dict(shared=shared,added=added,outside=other,increment=inc,withCommon=26940+inc,scope=whole)


def buckets(case):
    """Positive import order is exact. Only downstream stages admit witnesses and controls."""
    modules = {}
    for root, dep, role in ((MEASURED,"prerequisite","application"),(RESULT,"witnessSupport","result"),
                            (AUDIT,"controlSupport","audit")):
        for m in links.restrict(root,case["graph"],case["native"])["order"]:
            modules.setdefault(m, "nativeLean" if m in case["native"] else role if m==root else dep)
    modules[CONTROL] = "negative"
    same(list(modules),case["order"],"misplaced support")
    return modules


def partitions(case, slot, prices):
    raw, per = prices["wholeFiles"], {}
    modules = buckets(case)
    graph = case["graph"]
    same(sorted(prices["generated"]), sorted([MEASURED,RESULT,CONTROL,AUDIT]), "projection price scope")
    same(sorted(prices["translated"]), sorted(case["native"]), "translation price scope")
    paths = {item["path"]:modules.get(m,"prebuilt") for m,item in graph.items()
             if m not in case["native"] and m not in prices["generated"]}
    need(set(paths)<=raw.keys(),"unpriced import")
    for f,t in raw.items():
        if f in paths:
            part = paths[f]
        elif f in archives():
            part = "originals"
        elif f.endswith((".cpp",".hpp")):
            part = "nativeSource"
        else:
            part = "infrastructure"
        per.setdefault(part,{})[f] = t
    for group in ("generated","translated"):
        for m,t in prices[group].items():
            per.setdefault(modules[m],{})[group+"/"+m+".lean"] = t
    total = {k:sum(v.values()) for k,v in per.items()}
    same(sum(total.values()), sum(sum(prices[k].values()) for k in ("wholeFiles","generated","translated")),
         "source token accounting")
    positive = sum(total[k] for k in ("nativeLean","nativeSource","prebuilt","application","prerequisite"))
    return dict(byStage=per,tokens=total,allTokens=sum(total.values()),throughApplication=positive,
                generatedBytes=prices["generatedBytes"],pairedReference=pair_scope(raw,slot["arm"]))


def summarize(case, rows, start, end):
    modules = buckets(case)
    stages = {}
    for name,ev in rows:
        if name.startswith("compile-"):
            part = modules[name[8:]]
        elif name.startswith(("write-","read-")):
            part = "translation"
        else:
            part = "replay" if name=="replay" else "inspection"
        cur = stages.setdefault(part,dict(commands=0,wallNs=0,userUs=0,systemUs=0,peakKiB=0))
        cur["commands"] += 1
        cur["wallNs"] += ev["endNs"]-ev["startNs"]
        for f in ("userUs","systemUs"):
            cur[f] += ev[f]
        cur["peakKiB"] = max(cur["peakKiB"],ev["peakKiB"])
    other = end-start-sum(x["wallNs"] for x in stages.values())
    need(other>=0 and all(stages[x]["commands"]==1 for x in ("application","result","negative","audit","replay")),
         "missing cost or inconsistent wall clock")
    # Overlapping detail for mixed files. Never assign an entire module to a
    # particular theorem within it, or subtract reference proofs already visible.
    builds = {tag[8:]:dict(ev,wallNs=ev["endNs"]-ev["startNs"]) for tag,ev in rows if tag.startswith("compile-")}
    same(list(builds),case["order"],"imported proof times")
    return dict(stages=stages,builds=builds,durationNs=end-start,otherNs=other)


def setup(root, src, slot, job):
    """Rebuild and pin the selected case at both ends of the observation."""
    same(job, bind(root, src, slot), "approved transport job")
    folder = root/job["output"]
    texts, case = design(folder, slot)
    files = {}
    for f in inputs(case, texts):
        p = ROOT/f
        need(p.resolve() == p and p.is_relative_to(ROOT), "indirect source " + f)
        files[f] = digest(p)
        same(files[f], src["files"][f]["sha256"], "snapshot source " + f)
    system = n.environment()
    for tool in system["tools"].values():
        tool["sha256"] = digest(Path(tool["path"]).resolve(strict=True))
    for path in system["roots"]:
        base = Path(path)
        need(base.is_dir() and not any(os.path.lexists(base/catalog.obj(m)) for m in case["graph"]),
             "external module shadowing")
    pins = replay.support_pins(dict(cases={"transport":case}))
    generated = {m:cov.digest(text.encode()) for m,text in texts.items()}
    return folder, texts, dict(case=case, files=files, generated=generated, limits=CAP,
                               system=system, pins=pins)


def record(folder, ctx, texts, slot, job, pin, start, end, events):
    """Reconstruct from live files. Never use a retained plan as the recipe."""
    need(type(pin) is str and re.fullmatch("[a-f0-9]{64}", pin), "review pin")
    need(intval(start, 1) < intval(end, 1) and type(events) is list, "job clock")
    for m,text in texts.items():
        need((folder/(m+".lean")).read_bytes() == text.encode(), "generated input drift")
    trial = folder/"trial"
    rows, prior = [], start
    reader, observed = helper("package-audit/check.py"), {}
    for step, ev in zip(steps(folder, ctx), events, strict=True):
        tag, output = step["name"], step["output"]
        log = stage_file(folder, tag, "log")
        actual = digest(Path(output)) if output else None
        saved = stage_row(step, log, ev, prior, end, actual)
        same(replay.read(stage_file(folder,tag,"json")), saved, "child receipt " + tag)
        if tag == "compile-" + MEASURED:
            same([step["argv"],step["env"]], [job["argv"],job["env"]], "anchor")
        if tag.startswith("compile-") and tag[8:] not in ctx["case"]["native"]:
            m = tag[8:]
            observed[m] = report(reader, ctx["case"], texts, m, log.read_text())
        rows.append((tag,ev))
        prior = ev["endNs"]
    inspected = replay.verify(trial, ctx["case"], ctx)
    same(inspected["checked"], ctx["case"]["order"], "kernel scope")
    need(inspected["fresh"] is False and MEASURED in inspected["checked"], "wrong replay scope")
    # Seal the whole retained tree as well as command receipts, including generated source.
    manifest = {}
    for p in sorted(folder.rglob("*")):
        need(not p.is_symlink(), "indirect artifact")
        if p == folder/"receipt.json" or p.is_dir():
            continue
        need(p.is_file() and p.stat().st_nlink == 1, "aliased or special artifact")
        manifest[str(p.relative_to(folder))] = digest(p)
    ep = roles(slot,observed)
    prices = partitions(ctx["case"], slot, n.costs(ctx,folder,texts))
    return dict(schema=SCHEMA, scope="transport-projection", review=pin, command=key(job), slot=slot,
                routedSource=archives(), controls=controls(slot),
                normalizationFailures={"Pair.Stable.changedLookup":"target member lookup or unsupported use",
                                       "Pair.Stable.changedCleanup":"normalized body",
                                       "Pair.Stable.ambiguous":"duplicate definition for"},
                usesTransport=slot["arm"]=="transport", projections=ctx["generated"],
                context=key(ctx), sealed=manifest, inspected=key(inspected), startNs=start, endNs=end, events=events,
                elapsed=summarize(ctx["case"],rows,start,end), prices=prices, endpoints=ep, observed=observed, missingRoles=[])


def produce(root, src, slot, job, pin, invoke, clock=time.monotonic_ns):
    """Call invoke(step, merged_binary_stream) once per stage. Retain every attempted folder."""
    start = clock()
    folder, texts, ctx = setup(root, src, slot, job)
    folder.mkdir(mode=0o700)
    trial = folder/"trial"
    trial.mkdir()
    (trial/"objects").mkdir()
    (trial/"translations").mkdir()
    events, pending = [], "preparation"
    try:
        for m,text in texts.items():
            with (folder/(m+".lean")).open("xb") as out:
                out.write(text.encode())
        replay.stage(trial/"objects", ctx["case"], ctx["pins"])
        replay.publish(trial/"environment.json", replay.env(trial/"objects",ctx["system"]))
        for step in steps(folder,ctx):
            tag, output = step["name"], step["output"]
            pending = tag
            log = stage_file(folder, tag, "log")
            before = None
            if output and tag.startswith("read-"):
                before = digest(Path(output))
            elif output:
                need(not os.path.lexists(output), "preexisting result " + tag)
            with log.open("xb") as out:
                left = clock()
                result = invoke(dict(json.loads(json.dumps(step)), limits=CAP.copy()), out)
                right = clock()
            events.append(dict(result, startNs=left, endNs=right))
            after = digest(Path(output)) if output else None
            if before:
                same(before, after, "native read-back")
            row = stage_row(step, log, events[-1], start if len(events)==1 else events[-2]["endNs"], right, after)
            replay.publish(stage_file(folder,tag,"json"), row)
            if tag == "support":
                replay.verify_support(log.read_text().splitlines(),ctx["case"],trial,ctx["pins"])
        pending = "inspection"
        end = clock()
        data = record(folder,ctx,texts,slot,job,pin,start,end,events)
        same(setup(root,src,slot,job)[2], ctx, "inputs changed during operation")
        replay.publish(folder/"receipt.json", data)
    except BaseException as error:
        replay.publish(folder/"failed.json", dict(pending=pending, error=type(error).__name__,
                                                  startNs=start, endNs=clock(), events=events))
        raise
    return dict(command=key(job), startNs=start, endNs=end, exit=0, sha256=digest(folder/"receipt.json"))


def check(root, src, slot, job, pin, before):
    """The supervisor authenticates the stamp independently, including the job's interval."""
    folder, texts, ctx = setup(root, src, slot, job)
    fields(before, "command startNs endNs exit sha256")
    same([before["command"], before["exit"]], [key(job),0], "slot stamp")
    same(sorted(p.name for p in folder.iterdir()),
         sorted(["trial","receipt.json",*(m+".lean" for m in texts)]),
         "unexpected files")
    path = folder/"receipt.json"
    need(folder.resolve() == folder and path.stat().st_nlink == 1, "indirect or aliased job")
    data = cov.read(path,before["sha256"])
    summary = record(folder,ctx,texts,slot,job,pin,before["startNs"],before["endNs"],data["events"])
    same(data,summary,"transport receipt")
    same(setup(root,src,slot,job)[2],ctx,"inputs changed while reading")
    same(digest(path),before["sha256"],"unstable receipt")
    return dict(status="transport-projection", acceptance=False, newBodyCredits=0, observation=before["sha256"],
                **{f:summary[f] for f in ("slot","elapsed","prices","endpoints","observed",
                                          "routedSource","controls","normalizationFailures","usesTransport","projections","missingRoles")})
