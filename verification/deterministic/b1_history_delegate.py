"""Read-only specialist call specifications and independent transcript validation.

Never execute a historical acceptance reader here. Every call is a *required* externally
authenticated observation. The transcript is a supervisor input. A job cannot provide it.
"""
from pathlib import Path

import b1_history as h
import b1_history_eval as e
import b1_history_recipes as r
from b1_coverage import need, key, fields
from b1_current_build import same

SELF = h.c.BASE + "b1_history_delegate.py"
SCHEMA = "theseus.b1-history-inspection/1"
HISTORY, ONE, TWO, THREE = ("framework_accept_"+n for n in ("history","round1","round2","round3"))
PAIRED, REPAIR, POST = ("framework_"+n for n in ("paired_clients","transfer_repair","history_audit"))
SPECIAL = {
    "scripts/framework_history_audit.py":"0642d12dab776c4aa347356ff670399f9b0733b47e1a9da6856c2b8d8b7782ca",
    "scripts/framework_paired_clients.py":"7d6f81bcad5141377db400cd939551fe622356cfa3460a45964d72817894eae0",
    "scripts/framework_transfer_report.py":"062dc804c2e11341a6fbd7a60270d62d127368d01e83304259ce6414187861a7",
    "scripts/framework_transfer_repair.py":"8b233517506da04fc8c3dbd00ea9f35b561ce99d0c6915b1c7e169d3f2dfd1b1",
}
LOCAL = ("evaluation-controls","v3-round1-recheck","v3-round1-assisted")


def preflight(src, root, name, job, review, before, approved, lo):
    """Authenticate before accessing the corresponding historical inputs, including transitive modules."""
    fields(approved,"schema revision tree review key root command before endNs sourcePlan policy")
    need(type(approved["endNs"]) is int and before<=approved["endNs"]<=lo,"history visibility")
    same(approved,dict(schema=SCHEMA+"/grant",revision=src["commit"],tree=src["tree"],review=review,
                       key="legacy/"+name,root=str(root),command=key(job),before=before,endNs=approved["endNs"],
                       sourcePlan=key(src),policy="sealed-read-only-no-processes-no-writes"),"approved inspection")


def call(module, fn, *args, **kwargs):
    path = f"scripts/{module}.py"
    def arg(value):
        if isinstance(value, Path):
            need(value.is_absolute(),"reader path")
            return dict(path=str(value))
        return dict(value=value)
    return dict(path=path,pin={**r.PIN,**SPECIAL}[path],function=fn,
                args=[arg(x) for x in args],kwargs={k:arg(x) for k,x in kwargs.items()})


def recipe(root, name, engine):
    """Fixed allowlist. Only observations from the read-only branches can match."""
    w, project = r.out(root,name),r.location(root,name)
    first = r.out(root,"v1-transfer")
    cli = (root / h.build.OUTPUT if project == r.ROOT else r.out(root,project.name+"-build")) / "theseus"
    old = r.out(root,"v2-transfer")
    if name in LOCAL:
        return []
    if name == "v1-transfer":
        return [call(HISTORY,"verify_transfer",w,project,cli,engine),
                call(HISTORY,"diagnostics",w/"first",e.read(w/"first/summary.json"))]
    if name == "v1-controls":
        return [call(HISTORY,"generators",first,w/"000.log",w/"001.log"),
                call(HISTORY,"reduced",w/"minima",first,project,engine),
                call(HISTORY,"synthetic",w/"synthetic",first,project,engine)]
    if name == "v2-recheck":
        return [call(ONE,"verify_recheck",w/"recheck",first,project,cli,engine),
                call(HISTORY,"reduced",w/"minima",first,project,engine,repaired=True)]
    if name == "v2-assisted":
        return [call(ONE,"verify_assisted",w,first,project,cli)]
    if name in ("v2-transfer","v3-transfer"):
        module = THREE if name=="v3-transfer" else TWO
        return [call(module,"generators",w,w/"001.log",w/"002.log"),
                call(module,"joined",w,project,cli,project/f"transfer/round{name[1]}/initial-results.json")]
    if name in ("v2-nested","v3-nested"):
        return [call(TWO,"verify_nested",old/"attempt",w/"pairs",w/"prior",name=="v3-nested",project,cli)]
    if name == "v3-fresh-paired":
        return [call(PAIRED,"check",w/"fresh",project,cli)]
    if name in ("v3-round2-recheck","v3-round2-assisted"):
        return [call(REPAIR,"validate",w,project,cli,name.rsplit("-",1)[1])]
    need(name=="v3-history-audit","specialist route")
    return [call(POST,"check",w/"post",project,cli,r.out(root,"v3-round1-assisted")/"recheck",
                 r.out(root,"v3-round2-assisted")/"assisted",r.out(root,"v3-transfer")/"first")]


def returns(name, result, data):
    if name in LOCAL:
        return []
    if name=="v1-transfer":
        return [data,result["diagnoses"]]
    if name=="v1-controls":
        return [result[k] for k in ("generators","natural","synthetic")]
    if name=="v2-recheck":
        return [data,result["reduced"]]
    if name in ("v2-transfer","v3-transfer"):
        return [{k:result[k] for k in ("generator","replay")},data]
    if name in ("v2-nested","v3-nested"):
        return [result]
    need(name in ("v2-assisted","v3-round2-assisted","v3-round2-recheck","v3-fresh-paired","v3-history-audit")
         and data is not None,"return signature")
    return [data]


def verify(grant, inventory, plans, expected, transcript, after, hi):
    if not plans:
        need(expected==[] and transcript is None,"unexpected specialized check")
        return None
    fields(transcript,"schema grant evidence records")
    same([transcript["schema"],transcript["grant"],transcript["evidence"]],
         [SCHEMA,key(grant),inventory],"external reader scope")
    observed = transcript["records"]
    need(type(observed) is list and len(plans)==len(observed)==len(expected),"reader count")
    timing = []
    for spec, result, item in zip(plans,expected,observed,strict=True):
        amounts = {k:item[k] for k in ("startNs","endNs","userUs","systemUs","peakKiB")}
        need(all(type(n) is int and n>=0 for n in amounts.values()) and
             after<=item["startNs"]<item["endNs"]<=hi,"reader interval")
        expected_row = dict(call=key(spec),result=key(result),exit=0,spawned=0,writes=0,**amounts)
        same(item,expected_row,"reader identity, purity and result")
        timing.append(amounts)
        after = item["endNs"]
    return dict(pin=key(transcript),records=observed,intervals=timing)
