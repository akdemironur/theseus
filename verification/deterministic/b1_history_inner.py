"""Reconstruct 15 released inner stage receipts. No command runner or producer-controlled dispatch."""
from pathlib import Path
import os
import re

import b1_history as h
import b1_history_aux as aux
import b1_history_delegate as delegated
import b1_history_eval as proof
import b1_history_recipes as r
import b1_history_transfer as transfer
from b1_coverage import fields, key, need
from b1_current_build import digest, same

SELF = h.c.BASE + "b1_history_inner.py"
SCHEMA = "theseus.b1-history-inner/1"
KEYS = [k for k in r.KEYS if k not in [*h.KEYS,h.V3]]
# Other proof directories used by the reader or producer. The immediate predecessor is checked separately.
LINKS = {
    "v1-controls":["v1-transfer"], "v2-recheck":["v1-transfer"], "v2-assisted":["v1-transfer"],
    "v2-nested":["v2-transfer"], "v3-round1-recheck":["v1-transfer","v2-recheck"],
    "v3-round1-assisted":["v1-transfer","v2-assisted"], "v3-nested":["v2-transfer"],
    "v3-round2-recheck":["v2-transfer"], "v3-round2-assisted":["v2-transfer"],
    "v3-history-audit":["v3-round1-assisted","v3-round2-assisted","v3-transfer"],
}


def sources(root, src):
    h.sources(root,src)
    proof.sources(src)
    need(Path(__file__).resolve()==h.ROOT/SELF,"installed history reader")
    for module in (h,proof,aux,transfer,delegated):
        need(Path(module.__file__).resolve()==h.ROOT/module.SELF,"reader path")
    for p in (SELF,proof.SELF,aux.SELF,transfer.SELF,delegated.SELF,*delegated.SPECIAL):
        pin = digest(h.ROOT/p)
        same(pin,src["files"][p]["sha256"],p)
        if p in delegated.SPECIAL:
            same(pin,delegated.SPECIAL[p],"specialized reader")


def jobs(root, src, reserved):
    sources(root,src)
    return h.select(root,src,reserved,KEYS)


def billing_inputs(root, src, name, review, links, until):
    needed = LINKS.get(name,[])
    same(sorted(links),sorted(needed),"linked inputs")
    result = {}
    for link in needed:
        item = links[link]
        previous = r.out(root,link)
        same([item["schema"],item["status"],item["acceptance"],item["review"],item["tree"],item["revision"],
              item["key"],item["command"]],
             [SCHEMA,"checked-observations",False,review,src["tree"],src["commit"],
              "legacy/"+link,key(r.bind(root,src,link))],"linked reader")
        need(type(item["endNs"]) is int and 0<item["endNs"]<=until,"late input")
        body = h.c.read(previous/"receipt.json",item["observation"])
        same(item,dict(**body,observation=item["observation"],acceptance=False,newBodyCredits=0,
                       status="checked-observations"),"linked evidence")
        same(item["artifacts"],key(proof.tree(previous,True)),"linked artifacts")
        result[link] = item["observation"]
    return result


def inputs(root, src, job, review, context, lo):
    """Caller authenticates the grant before any reader accesses stage data."""
    owner, = job["keys"]
    need(owner in KEYS and re.fullmatch("[0-9a-f]{64}",review) and type(lo) is int and lo>0,"history owner")
    name = owner.removeprefix("legacy/")
    sources(root,src)
    same(job,r.bind(root,src,name),"proposed history route")
    project = r.location(root,name)
    archived = project != r.ROOT
    fields(context,"previous build links grant" + (" preparation" if archived else ""))
    previous = context["previous"]
    h.prior(root,src,name,review,previous,lo)
    delegated.preflight(src,root,name,job,review,previous["endNs"],context["grant"],lo)
    built = context["build"]
    same([built["status"],built["acceptance"],built["review"],built["revision"],built["tree"]],
         ["checked-observations",False,review,src["commit"],src["tree"]],"build scope")
    need(type(built["endNs"]) is int and 0<built["endNs"]<=previous["endNs"],"early use of build")
    if archived:
        version = project.name
        stage = version+"-build"
        same([built["schema"],built["key"],built["command"],built["seals"]],
             [h.SCHEMA,"legacy/"+stage,key(r.bind(root,src,stage)),key(context["preparation"])],"archived build")
        p = context["preparation"]
        h.launch.external(root,src,review,p,lo)
        files = h.launch.archive(project,p["exports"][list(h.launch.EXPORTS).index(version)]["sourceSha256"])
        same(key(files),built["sources"],"archived project")
        folder = r.out(root,stage)
        deps = h.launch.packages(project,p["pins"])
        current = h.launch.artifacts(folder,project,files,deps,{"theseus":digest(folder/"theseus")})
    else:
        b = h.build
        same([built["schema"],built["command"]],[b.SCHEMA,key(b.bind(root,src,b.reservation(src)))],"current build")
        files = {k:v["sha256"] for k,v in src["files"].items()}
        folder = root/b.OUTPUT
        current = b.artifacts(folder,src)
    same(current,{k:built[k] for k in current},"build products")
    same(digest(folder/"receipt.json"),built["observation"],"build observation")
    if previous.get("key") == built.get("key") and archived:
        same(previous,built,"build immediately previous")
    links = billing_inputs(root,src,name,review,context["links"],previous["endNs"])
    if previous["stage"] in links:
        same(previous["observation"],links[previous["stage"]],"immediate predecessor")
    expected = proof.engine(project,built["result"]["cli_sha256"],files)
    return name,expected,dict(grant=key(context["grant"]),previous=previous["observation"],
                              build=built["observation"],links=links,engine=key(expected))


def dispatch(root, src, job, review, context, lo):
    name,_,_ = inputs(root,src,job,review,context,lo)
    need(not os.path.lexists(root/job["output"]),"existing output")
    return r.steps(root,name)


def preparation(root, name):
    """Supervisor actions between fresh dispatch and the first child command."""
    need("legacy/"+name in KEYS,"unsupported preparation")
    return dict(copies=[[str(a),str(b)] for a,b in r.inheritance(root,name)],
                mkdir=[str(r.out(root,name)/"observed")] if name.startswith("v3-round2-") else [])


def inspect(root, name, recipe, lo, hi):
    out = r.out(root,name)
    inventory = proof.tree(out,True)
    files, dirs = inventory["files"], inventory["dirs"]
    need("receipt.json" not in dirs and {"tmp",*(f"regressions-{i}" for i in range(len(recipe)))}<=set(dirs),
         "missing command scratch")
    known = {s["log"] for s in recipe}
    same(sorted(n for n in files if "/" not in n and n.endswith(".log")),sorted(known),"retained transcripts")
    for a,b in r.inheritance(root,name):
        same(proof.tree(a),proof.tree(b),"inherited input")
    rows = h.c.read(out/"commands.json",files["commands.json"])
    costs = h.public.commands(recipe,rows,files,lo,hi)
    logs = h.public.read_logs(out,recipe,files)
    return key(inventory),files["commands.json"],costs,logs


def requests(root, src, job, review, context, lo, hi):
    """Proposed external inspection spec. Called only after the child barrier; hi is a preliminary upper bound."""
    name, engine, _ = inputs(root,src,job,review,context,lo)
    inventory,_,costs,_ = inspect(root,name,r.steps(root,name),lo,hi)
    return dict(grant=key(context["grant"]),evidence=inventory,after=costs["intervals"][-1]["endNs"],
                calls=delegated.recipe(root,name,engine[0]))


def read_result(E, root, name, logs, engine):
    work = r.out(root,name)
    if name=="evaluation-controls":
        return proof.controls(E,work,r.location(root,name),logs,engine),None
    if name in ("v3-round1-recheck","v3-round1-assisted"):
        return proof.round1_recheck(E,root,name,logs,engine),None
    if name in ("v1-controls","v2-recheck","v2-assisted"):
        return aux.assistance(E,root,name,logs,engine)
    if name in transfer.PUBLISHED:
        return transfer.transfer(E,root,name,logs,engine)
    if name in ("v2-nested","v3-nested"):
        return aux.nested(root,name,logs),None
    if name=="v3-fresh-paired":
        totals, target = aux.fresh(root,logs),"fresh"
    else:
        need(name=="v3-history-audit","unimplemented stage")
        totals, target = aux.history(root,logs,E,engine),"post"
    return dict(**totals,summary=digest(work/target/"summary.json")),totals


def supervisor(root, src, job, review, context, lo, hi, transcript):
    name, engine, links = inputs(root,src,job,review,context,lo)
    recipe = r.steps(root,name)
    inventory, commands, costs, logs = inspect(root,name,recipe,lo,hi)
    calls = delegated.recipe(root,name,engine[0])
    need((transcript is None) == (not calls),"missing or unexpected specialist authority")
    result, data = read_result(proof.evaluator(src),root,name,logs,engine)
    outputs = delegated.returns(name,result,data)
    observed = delegated.verify(context["grant"],inventory,calls,outputs,transcript,costs["intervals"][-1]["endNs"],hi)
    same(key(proof.tree(r.out(root,name),True)),inventory,"evidence drift")
    return dict(schema=SCHEMA,key=job["keys"][0],stage=name,command=key(job),review=review,**links,
                revision=src["commit"],tree=src["tree"],startNs=lo,endNs=hi,exit=0,
                actions=preparation(root,name),commands=commands,artifacts=inventory,
                costs=costs,readers=observed,result=result)


def check(root, src, job, review, before, context, transcript):
    """All supervisor arguments must be independently authenticated and external to the job."""
    lo,hi = before["startNs"],before["endNs"]
    expected = supervisor(root,src,job,review,context,lo,hi,transcript)
    path = root/job["output"]/"receipt.json"
    same(before,dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=digest(path)),"stage receipt pin")
    same(h.c.read(path,before["sha256"]),expected,"reconstructed history")
    need(path.stat().st_nlink==1,"aliased receipt")
    same(digest(path),before["sha256"],"receipt drift")
    return dict(**expected,observation=before["sha256"],status="checked-observations",acceptance=False,newBodyCredits=0)
