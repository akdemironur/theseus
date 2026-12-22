"""Independent cross-checks of assistance, reduction, repair and post-score ledgers."""
from collections import Counter, defaultdict
import re

import b1_history as h
import b1_history_eval as e
import b1_history_recipes as r
from b1_history_transfer import tests
from b1_coverage import need
from b1_current_build import same,digest
from b1_history_eval import read, receipt

SELF = h.c.BASE + "b1_history_aux.py"
ASSISTED = "1287f12716d59ed6a87f0d6f594b5a45f2c6697914e6ab1e79ff489b80ef0a69"
COUNTS = dict(rounds=3,callers=117,provider_claims=144,providers=9,projections=432,used=425,skipped=7)


def checked_log(log):
    return e.json_load(log.splitlines()[-1])


def group_doc(folder, label):
    need(re.fullmatch("[A-Za-z][A-Za-z0-9_]*",label), "group name")
    return folder / label


def reduced(work, repaired):
    summary = read(work/"minima/summary.json")
    same(summary["repaired"],repaired,"repair condition")
    need(len(summary["results"])==3,"natural minima")
    for case, groups in summary["results"].items():
        for mod, (status,pin) in groups.items():
            folder = group_doc(group_doc(work/"minima",case),mod)
            same(digest(folder/"stages.json"),pin,"minima ledger")
            if repaired:
                same(status,"matched control" if mod=="Wrong" else "pass","repaired result")
        if not repaired:
            need(groups["Caller"][0] in ("unresolved obligation","unclassified failure"),"natural failure")
    return len(summary["results"])


def assistance(E, root, name, logs, engine):
    work, old = r.out(root,name), r.out(root,"v1-transfer")
    if name=="v1-controls":
        count = reduced(work,False)
        data = read(work/"synthetic/summary.json")
        same([data["kind"],len(data["rounds"])],["synthetic",3],"synthetic controls")
        same(data["rounds"][-1]["draw"],data["confirmation"]["draw"],"confirmed reduction")
        return dict(generators=checked_log(logs[0]),natural=count,synthetic=len(data["rounds"])+1,
                    retained=digest(work/"synthetic/summary.json")),None
    if name=="v2-recheck":
        snap = "verification/framework-v2.json"
        same(digest(r.location(root,name)/snap),digest(h.ROOT/snap),"second snapshot")
        need(logs[0].splitlines().count(h.snapshot.MATCH)==1,"second snapshot marker")
        folder = work/"recheck"
        info = read(folder/"inputs.json")
        same(info["recheck"],receipt(old/"first"),"first receipt")
        same(info["attempt"],read(old/"first/inputs.json")["attempt"],"frozen groups")
        same(e.tree(folder/"archive"),e.tree(old/"attempt"),"archived proofs")
        report = e.evaluate(E,folder,engine,"recheck")
        e.stdout(logs[1:3],report)
        totals = e.round1(report,name)
        passed = sum(x["role"]=="client" and x["status"]=="pass" for x in report["records"])
        goals = sum(x["residuals"] for x in report["records"] if x["role"]=="body")
        same([passed,goals],[36,240],"second open clients and residuals")
        return dict(snapshot=digest(h.ROOT/snap),receipt=receipt(old/"first"),results=totals,
                    open_callers=passed,provider_goals=goals,reduced=reduced(work,True)),report
    need(name=="v2-assisted","assistance stage")
    tests(logs[0],5)
    folder = work/"assisted"
    report = e.evaluate(E,folder,engine,"assisted")
    result = e.round1(report,name)
    e.stdout(logs[2:4],report)
    same(e.tree(folder/"archive"),e.tree(work/"assisted-plan"),"assisted plan")
    saved = read(folder/"inputs.json")["attempt"]
    same(saved["previous"],receipt(old/"first"),"assistance ancestry")
    same(saved["proofs"],E.files(work/"assisted-proofs"),"source assistance")
    data = read(work/"assessment.json")
    same(data["prior"],receipt(old/"first"),"assessed predecessor")
    reference = h.c.read(h.ROOT / r.R1 / "assisted-results.json",ASSISTED)
    for name in ("proof_inputs","selection","implementation","emitters"):
        same(data[name],reference[name],"assistance charges")
    for mode in ("first","assisted"):
        actual, expected = data[mode],reference[mode]
        for name in ("authored","groups","providers","outcomes","stage_counts","automatic_bodies",
                     "automatic_clients","planned","complete"):
            same(actual[name],expected[name],"assessed mode")
        def cases(d):
            return [{k:v for k,v in case.items() if k!="seconds"} for case in d["cases"]]
        same(cases(actual),cases(expected),"assessed cases")
    return dict(results=result,receipt=data["prior"],assistance=data["proof_inputs"],
                report=digest(work/"assessment.json"),open_callers=39,
                provider_cost=data["assisted"]["providers"]["case_files"]),[report,data]


def nested(root, name, logs):
    tests(logs[0],2)
    work = r.out(root,name)
    pairs, prior = work/"pairs/summary.json", work/"prior/summary.json"
    rows = read(pairs)["results"]
    same({k:len(v) for k,v in rows.items()},dict(original=3,typed=2,reduced=3),"nested cohorts")
    same([len(read(prior)["units"]),sum(len(d["units"]) for x in rows.values() for d in x.values())],
         [5,40],"nested units")
    return dict(repaired=name=="v3-nested",groups=45,paired=digest(pairs),prior=digest(prior))


def fresh(root, logs):
    tests(logs[2],7)
    path = r.out(root,"v3-fresh-paired")/"fresh"
    data = read(path/"summary.json")
    totals = data["totals"]
    same([checked_log(log) for log in logs[:2]],[totals,totals],"paired output")
    for n in ("plan","observations","draws"):
        same(data[n],digest(path/(n+".json")),"paired inputs")
    records = read(path/"observations.json")["records"]
    proofs = data["proofs"]
    same(sorted(r["case"] for r in records),sorted(proofs),"fresh paired observations")
    need(all(row["complete"] is True for row in records),"fresh native checks")
    same([totals[k] for k in ("clients","controls","modules","native","searches")],
         [len(proofs),len(proofs),sum(map(len,proofs.values())),sum(len(o["native"]) for o in records),len(records)],
         "fresh paired scope")
    for case, rows in proofs.items():
        for name, (status, pin) in rows.items():
            f = group_doc(group_doc(path,case),name)
            same(digest(f/"stages.json"),pin,"fresh proof ledger")
            same(status,"matched control" if name=="Wrong" else "pass","paired status")
    return totals


def post_counts(rounds):
    """Count provider equivalence classes separately from the claims they discharge."""
    same(sorted(rounds),["v1","v2","v3"],"all rounds")
    values, domains, jobs = Counter(rounds=3),set(),0
    for version, rows in rounds.items():
        callers = rows["callers"]
        need(len(callers)==len({row["case"] for row in callers})==39,"caller census")
        families = defaultdict(Counter)
        for row in callers:
            values["callers"] += 1
            need(row["module"]=="Caller" and row["laws"],"caller law list")
            for law in row["laws"]:
                need(type(law["used"]) is bool,"projection flag")
                values["projections"] += 1
                values["used" if law["used"] else "skipped"] += 1
                families[row["family"]][law["law"]] += int(law["used"])
        need(len(families)==4 and all(n>0 for group in families.values() for n in group.values()),"unused law")
        same(rows["use_by_family"],{k:dict(v) for k,v in families.items()},"family census")
        used = set()
        for row in rows["histories"]:
            jobs += 1
            domains.add((version,row["module"]))
            need(row["cases"] and row["case"] in row["cases"],"empty class")
            for case in row["cases"]:
                need((case,row["module"]) not in used,"duplicate provider")
                used.add((case,row["module"]))
                values["provider_claims"] += 1
    values["providers"] = len(domains)
    same(dict(values),COUNTS,"history and law coverage")
    return dict(values,history_classes=jobs,replayed=2*(jobs+values["callers"]))


def history(root, logs, E, context):
    tests(logs[2],13)
    path = r.out(root,"v3-history-audit")/"post"
    data = read(path/"summary.json")
    totals = post_counts(data["rounds"])
    same([checked_log(log) for log in logs[:2]],[totals,totals],"post-score proof observation")
    same(data["totals"],totals,"post-score totals")
    same(data["engine"],E.engine_id(context[0]),"post-score build")
    same(data["driver"],digest(h.ROOT/"scripts/framework_history_audit.py"),"post-score reader")
    original = [r.out(root,"v3-round1-assisted")/"recheck",r.out(root,"v3-round2-assisted")/"assisted",
                r.out(root,"v3-transfer")/"first"]
    for version, folder in zip(("v1","v2","v3"),original,strict=True):
        group = data["rounds"][version]
        same(group["receipts"],receipt(folder),"history origin")
        for case in [*group["callers"],*group["histories"]]:
            mod = case["module"]
            dest = group_doc(group_doc(path/version,case["case"]),mod)
            for n, f in (("ledger","stages.json"),("source","Inspect.lean"),("artifact","Inspect.olean")):
                same(case[n],digest(dest/f),"history product")
            logs = (dest/"kernel.log").read_text().splitlines()
            same(sorted(logs),sorted(["replaying "+mod,"replaying Inspect"]),"history named replay")
            same(case["replay"],sorted(logs),"replay receipt")
            stages = read(dest/"stages.json")
            same([[s["stage"],s["timeout"],s["returncode"]] for s in stages],
                 [["audit",False,0],["kernel",False,0]],"history audit success")
            same(stages[-1]["command"],["/usr/bin/env","-C","{out}","leanchecker","-v",mod,"Inspect"],"kernel")
            for row in stages:
                same(row["log"],digest(dest/(row["stage"]+".log")),"audit log")
    return totals
