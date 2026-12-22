"""Inner ledger checks using the public evaluator's read mode. No historical acceptance driver."""
from collections import Counter
import importlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

import b1_history as h
from b1_coverage import need
from b1_current_build import same, digest

SELF = h.c.BASE + "b1_history_eval.py"
TOOLS = {
    "framework_measure": "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    "axiom_report": "12b8eb78c916c9471cf743413a817c129509c5d8658054cefaee35c3a047856a",
    "framework_stress": "58bf50fd6886c4f6249d1c5de433c49d6bcb9b14b79d9b8e7ab501d83138b21d",
    "framework_evaluate": "55b68e019b288ae3a7cf6e8e1063a1aaac9a24a9a4813f7cc1ccf9aa41aac7c4",
}
DEPENDENCIES = "tests/LogicDependencies.lean"
MEASURED = {"profile_units", "wall_s", "peak_kib", "artifact_bytes", "ledger"}


def sources(src):
    for name, pin in TOOLS.items():
        rel = "scripts/" + name + ".py"
        same([src["files"][rel]["sha256"],digest(h.ROOT/rel)], [pin,pin], "current evidence reader")


def evaluator(src):
    """For a trusted, isolated supervisor only. Never import from the measured source export."""
    sources(src)
    need(sys.dont_write_bytecode and "THESEUS_PROJECT" not in os.environ, "isolated reader environment")
    folder = h.ROOT / "scripts"
    sys.path.insert(0,str(folder))
    try:
        for name in TOOLS:
            spec = importlib.util.find_spec(name)
            need(spec and spec.origin == str(folder / (name+".py")), "unreviewed module " + name)
            module = importlib.import_module(name)
            need(Path(module.__file__) == folder / (name+".py"), "unreviewed module file")
        need(module.ROOT == h.ROOT, "foreign evaluator root")
        return module
    finally:
        sys.path.pop(0)


def tree(folder, omit_receipt=False):
    """Record files independently of directory names and reject aliases before parsing."""
    need(folder.resolve(strict=True) == folder and folder.is_dir(), "indirect stage")
    files, dirs = {}, set()
    def raise_error(exc):
        raise exc
    for root, children, names in os.walk(folder,onerror=raise_error):
        at = Path(root)
        for child in children:
            p = at / child
            need(not p.is_symlink(), "indirect directory")
            dirs.add(p.relative_to(folder).as_posix())
        for n in names:
            p = at / n
            need(p.is_file() and not p.is_symlink() and p.stat().st_nlink == 1, "indirect result")
            rel = p.relative_to(folder).as_posix()
            if not omit_receipt or rel != "receipt.json":
                files[rel] = digest(p)
    need(files, "empty evidence")
    return dict(files=files,dirs=sorted(dirs))


def read(path):
    return h.c.read(path,digest(path))


def json_load(text):
    def unique(pairs):
        result = dict(pairs)
        need(len(pairs) == len(result), "duplicate field")
        return result
    result = json.loads(text,object_pairs_hook=unique)
    h.c.encode(result)
    return result


def receipt(folder):
    return {f:digest(folder/f) for f in ["inputs.json","summary.json"]}


def engine(project, cli, sources):
    ordinary = {"Theseus.lean", "lean-toolchain", "lake-manifest.json", DEPENDENCIES}
    ordinary.update(f for f in sources if f.startswith("Theseus/") and f.endswith(".lean"))
    files = {f:sources[f] for f in ordinary}
    helpers = {n+".py":sources[f"scripts/{n}.py"] for n in TOOLS if n != "framework_evaluate"}
    info = dict(files=files,helpers=helpers,driver=sources["scripts/framework_evaluate.py"],
                cli=cli,threads=1,heartbeats=25_000_000,timeout_s=240)
    raw = (project / DEPENDENCIES).read_bytes()
    same(h.c.digest(raw), files[DEPENDENCIES], "dependency traversal source")
    text = raw.decode()
    start = text.index("private def dependencies")
    stop = text.index("/-- Coverage follows", start)
    return info, text[start:stop]


def exited(stages, result):
    status = result["status"]
    failed = status not in ("pass", "blocked")
    need(bool(stages) is (status != "blocked") and
         (not failed or stages[-1]["stage"] == result["stage"]), "terminal stage")
    for i, stage in enumerate(stages):
        same([stage["returncode"],stage["timeout"]],
             [int(failed and i == len(stages)-1),False], "terminal exit")


def evaluate(E, folder, context, mode):
    """Reconstruct generated checks, dependency closure, unit products, statuses and costs.

    E.evaluate with env=None is the script's non-producing route. Every non-success
    must terminate in an ordinary rejection, except a blocked unit which has no work.
    """
    expected, traversal = context
    info = read(folder / "inputs.json")
    attempt = E.attempt_keys(folder / "archive")
    old = info["recheck"]
    actual = "recheck" if old else "assisted" if attempt["previous"] else "first"
    same(actual,mode,"evaluation mode")
    if mode != "recheck":
        same(old,None,"spurious receipt")
        same(attempt["engine"], E.engine_id(expected), "attempt engine")
    else:
        h.c.fields(old,"inputs.json summary.json")
        need(all(re.fullmatch("[a-f0-9]{64}",v) for v in old.values()),"invalid recheck")
    same(info,{"pass":mode,"engine":expected,"attempt":attempt,"recheck":old,"traversal":traversal},
         "evaluation input")
    machine = read(folder / "machine.json")
    same([machine[k] for k in ("cli_sha256","stage_timeout_s","threads","pins")],
         [expected["cli"],240,1,expected["files"]["lake-manifest.json"]],"machine")
    result = E.evaluate(folder,info,None)
    same(read(folder / "summary.json"),result,"evaluated proof summary")
    for row in result["records"]:
        ledger = folder / row["case"] / row["module"] / "stages.json"
        exited(read(ledger) if row["ledger"] else [],row)
    return result


def without_metrics(report):
    return [{k:v for k,v in row.items() if k not in MEASURED} for row in report["records"]]


def stdout(logs, result):
    expected = {k:v for k,v in result.items() if k!="records"}
    need(len(logs)==2,"run and check logs")
    for log in logs:
        same(json_load(log),expected,"per-pass command report")


def totals(report, expected):
    """Recount, including records of failed and blocked proof groups."""
    rows = report["records"]
    same({k:report[k] for k in expected}, expected, "cohort totals")
    need(len(rows)==len({(r["case"],r["module"]) for r in rows})==expected["groups"]
         and len({r["case"] for r in rows})==expected["planned"],"case or module census")
    same(dict(Counter(r["role"] for r in rows)),expected["roles"],"role census")
    same(dict(Counter(r["status"] for r in rows)),expected["outcomes"],"status census")
    completed = set()
    for row in rows:
        if row["complete_case"] is True:
            completed.add(row["case"])
    same(len(completed),expected["complete"],"case completion")
    same([r["complete_case"] for r in rows],[r["case"] in completed for r in rows],"uniform completion")
    same([r["automatic"] for r in rows],
         [expected["mode"]=="first" and r["complete_case"] and r["direct"] for r in rows],"automation flags")
    for role, metric in (("client","automatic_clients"),("body","automatic_bodies")):
        same(sum(r["role"]==role and r["automatic"] is True for r in rows), expected[metric],"automation totals")
    return expected


def round1(report, phase):
    old = phase in ("v1-transfer","v2-recheck","v3-round1-recheck")
    first = phase == "v1-transfer"
    roles = dict(body=48, client=39, contract=48, control=39, header=39, link=39, program=39, safety=39, witness=39)
    if first:
        outcomes = {"blocked":78,"matched control":20,"pass":182,"unclassified failure":51,
                    "unexpected control outcome":19,"unresolved obligation":19}
    elif old:
        outcomes = {"pass":201,"unresolved obligation":48,"matched control":39,"unclassified failure":3,"blocked":78}
    else:
        need(phase in ("v2-assisted","v3-round1-assisted"),"first-round phase")
        roles["helper"] = 537
        outcomes = {"pass":867,"matched control":39}
    mode = "first" if first else "assisted" if phase=="v2-assisted" else "recheck"
    return totals(report,dict(round="v1-initial",mode=mode,planned=39,complete=0 if old else 39,
                              groups=sum(roles.values()),roles=roles,outcomes=outcomes,
                              automatic_clients=0,automatic_bodies=0))


def require_same_claims(current, reference, phase):
    kind = "v2-assisted" if phase=="v3-round1-assisted" else "v2-recheck"
    round1(reference,kind)
    checked = round1(current,phase)
    same(without_metrics(current),without_metrics(reference),"changed logical results")
    return checked


def round1_recheck(E, root, name, logs, context):
    """The assisted plan must be the exact already checked one with its original ancestry."""
    r = h.recipes
    old = r.out(root,"v1-transfer")
    assisted = name == "v3-round1-assisted"
    need(assisted or name=="v3-round1-recheck","round one only")
    work = r.out(root,name)/"recheck"
    variant = r.out(root,"v2-assisted") if assisted else old
    plan = variant / ("assisted-plan" if assisted else "attempt")
    prior = variant / ("assisted" if assisted else "first")
    reference = prior if assisted else r.out(root,"v2-recheck")/"recheck"
    info = read(work/"inputs.json")
    same(info["recheck"],receipt(prior),"reviewed recheck basis")
    same(info["attempt"],read(prior/"inputs.json")["attempt"],"preserved proof groups")
    same(info["attempt"]["previous"],receipt(old/"first") if assisted else None,"assisted ancestry")
    same(tree(work/"archive"),tree(plan),"reviewed plan bytes")
    report = evaluate(E,work,context,"recheck")
    stdout(logs,report)
    result = require_same_claims(report,read(reference/"summary.json"),name)
    return dict(results=result,receipt=receipt(prior),reference=receipt(reference),
                plan=digest(plan/"attempt.json"),report=digest(work/"summary.json"))


V1_PIN = "d973a599eb6d420a9b8e326759cf045e6620fca1506b3207493339dcf5e45099"
REJECTIONS = [
    "scalar blank empty duplicate denominator credit number status stopped control link audit replay input different indirect",
    "instance omit assistance",
]
CONTROLS = {"first": ("attempt", None), "negative": ("changed","first"), "rejected": ("conceal","negative"),
            "assisted": ("fixed","rejected"), "recheck": ("attempt",None), "interfaces": ("attempt",None)}


def control_targets(label):
    need(label in CONTROLS, "control shape")
    common = dict(Library="header",Program="program",Proof="body",Caller="client",Link="link",
                  Safety="safety",Witness="witness",Wrong="control")
    cases, failed = {"Sample":common}, {}
    if label == "interfaces":
        cases = {"Pair":dict(common,Contract="contract",Bonus="body",Compose="law"),
                 "Thermometer":dict(common,Contract="contract")}
    elif label in ("negative","rejected"):
        failed = dict(Link="blocked",Safety="blocked")
        if label == "negative":
            failed.update(Proof="unresolved obligation", Witness="failed audit")
        else:
            common["Bridge"] = "helper"
            failed.update(Caller="failed audit")
    mode = "first" if label in ("first","interfaces") else "recheck" if label=="recheck" else "assisted"
    cells = {}
    for case, mods in cases.items():
        for mod, role in mods.items():
            automatic = mode=="first" and (role=="client" or (role=="body" and case!="Thermometer"))
            status = "matched control" if role=="control" else failed.get(mod,"pass")
            cells[case,mod] = [role,status,automatic,not failed]
    values = dict(round="development",mode=mode,planned=len(cases),complete=0 if failed else len(cases),
                  groups=len(cells),roles=dict(Counter(r[0] for r in cells.values())),
                  outcomes=dict(Counter(r[1] for r in cells.values())),
                  automatic_clients=sum(v[0]=="client" and v[2] for v in cells.values()),
                  automatic_bodies=sum(v[0]=="body" and v[2] for v in cells.values()))
    return cells, values


def control_report(label, report):
    expected, values = control_targets(label)
    for row in report["records"]:
        case = (row["case"],row["module"])
        need(case in expected,"missing or duplicated group")
        same([row[k] for k in ["role","status","automatic","complete_case"]],expected.pop(case),"control group")
    need(not expected,"omitted group")
    return totals(report,values)


def class_reports(E, work, log, traversal):
    info = read(work/"inputs.json")
    cases = ["IntList","Unique"]
    roles = {"Library":"header","Program":"program","Contract":"contract","Caller":"client"}
    same([c["id"] for c in info["cases"]],cases,"class fixtures")
    same(log.splitlines(),[f"Checked native import, contract, open client and replay for {c}" for c in cases],
         "class acknowledgement")
    expected = sorted(f"{c}/{m}" for c in cases for m in roles)
    same(sorted(str(f.parent.relative_to(work)) for f in work.glob("*/*/stages.json")),expected,"class ledgers")
    same(sorted(info["groups"]),cases,"class fixture groups")
    for case in info["cases"]:
        label = case["id"]
        units = E.proof_files(work/"archive",case,{"Caller":"contract"})
        same({m:g["role"] for m,g in units.items()},roles,"class module roles")
        same(info["groups"][label],units,"class proof files")
        same([units["Caller"][k] for k in ("level","judgment","closure")],
             ["contract","complete",["Contract","Program"]],"class caller")
        same(sorted(p.name for p in (work/label).iterdir()), sorted(roles), "class modules")
        audit = dict(attempt=dict(groups={label:units}),traversal=traversal)
        for mod, group in units.items():
            result = E.unit(work/label/mod,mod,group,case,audit,[],None)
            exited(result["stages"],result)
            same(result["status"],"pass","class proof")
            actual = result["stages"][-1]
            targets = [mod] if roles[mod] in ("header","program") else [mod,"Inspect"]
            same(actual["command"],["/usr/bin/env","-C","{out}","leanchecker",*targets],"class targets")
    return dict(open_callers=len(cases),groups=len(expected),kernel_replays=len(expected))


def controls(E, work, project, logs, context):
    same(digest(project/"verification/framework-v1.json"),V1_PIN,"v1 report")
    need(logs[0].splitlines().count(h.snapshot.MATCH)==1,"v1 snapshot acknowledgement")
    for i, labels in enumerate(REJECTIONS,1):
        same(re.findall(r"^rejected (\w+)",logs[i],re.M),labels.split(),"evaluator control order")
    reports = {}
    for label, (plan, predecessor) in CONTROLS.items():
        base = work / ("interfaces" if label=="interfaces" else "smoke")
        folder = base / ("results" if label=="interfaces" else label)
        info = read(folder/"inputs.json")
        same(tree(folder/"archive"),tree(base/plan),"control plan")
        same(info["attempt"]["previous"],receipt(base/predecessor) if predecessor else None,"previous attempt")
        same(info["recheck"],receipt(base/"first") if label=="recheck" else None,"recheck basis")
        result = evaluate(E,folder,context,control_targets(label)[1]["mode"])
        reports[label] = control_report(label,result)
    need("import implementation or witness module Proof" in
         (work/"smoke/rejected/Sample/Caller/audit.log").read_text(),"indirect provider control")
    return dict(snapshot=V1_PIN,reports=reports,classes=class_reports(E,work/"classes",logs[3],context[1]))
