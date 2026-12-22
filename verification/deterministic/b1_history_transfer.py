"""Public transfer predicates. External specialist returns are compared with these recovered values."""
from collections import Counter
import json
import re

import b1_history as h
import b1_history_eval as proof
import b1_history_recipes as r
from b1_coverage import key, need
from b1_current_build import digest, same
from b1_history_eval import read, receipt

SELF = h.c.BASE + "b1_history_transfer.py"
PUBLISHED = {
    "v1-transfer":"441cbb4412b526166c01ad8975c6ffeaa9e1ae47ec10a7345f2cbf7e7563eb5c",
    "v2-transfer":"0b9445fcae517a3cf1bfb3c7a530b6d824c38dde0379c8fda4dd1c481e8551b4",
    "v3-transfer":"c22ee44a83b1f357a88c67b308eb88ae7547d22a2852d9c5bf4d6120e5f1c889",
    "v3-round2-recheck":"6e96d5bebd33d6144f30e054dce88684b9735008c4267a093d135e763a8edbda",
    "v3-round2-assisted":"c2c53dbfef36974c3f1218136337a450fce10457b9bdc2f0e674f241a2ba45ab",
}
SELECTION = {2:"d8ac1edcf6af9faac17afba65789021ef62a08fb3068b5d22e35576d4751c54c",
             3:"55cfcebc12c9fc724cf9879a773fec77cb0b35d373cf26560e56ba90c5d43ddb"}
ORDER = {"array":10,"dynamic":10,"lifetime":10,"paired":9}


def tests(text, count):
    found = re.findall(r"^Ran (\d+) tests in [0-9.]+s$",text,re.M)
    need(found == [str(count)] and re.search(r"^Ran \d+ tests in [0-9.]+s\s+OK\s*\Z",text,re.M),
         "control summary")


def comparable(data):
    def aggregate(group):
        result = {k:v for k,v in group.items() if k!="roles"}
        result["roles"] = {role:{k:v[k] for k in ("groups","outcomes","residuals","direct","automatic")}
                           for role,v in group["roles"].items()}
        return result
    return dict(round=data["round"],mode=data["mode"],billing=data["billing"],emitters=data["emitters"],
                cases=[{k:v for k,v in row.items() if k!="seconds"} for row in data["cases"]],
                observations={k:v for k,v in data["observations"].items() if k!="pins"},
                summary=aggregate(data["summary"]),families={k:aggregate(v) for k,v in data["families"].items()})


def replay(work, logs):
    """Recover the actual selected replay from its text, no copied point identifier."""
    report = proof.json_load(logs[1].splitlines()[-1])
    need(type(report) is dict and len(report)==4,"generator inventory")
    choices = []
    for meta in sorted((work/"source").glob("*/prediction.json")):
        prediction = read(meta)
        if "selection" not in prediction:
            continue
        sel = prediction.pop("selection")
        if type(sel) is not dict or sel.get("family")!="paired" or prediction.pop("eligible",None) is not True:
            continue
        text = (meta.parent/(meta.parent.name+".cpp")).read_text()
        if text and logs[2].endswith(text+json.dumps(prediction,sort_keys=True)+"\n") and logs[2].count(text)==1:
            choices.append(sel)
    need(len(choices)==1,"paired replay identity")
    return dict(generator=report,replay=choices[0])


def native(E, work, engine, trial):
    """Join the exact frozen archive and all observation stages. The specialist checks C++ outcomes."""
    obs = work/"observations"
    raw, frozen = obs/"archive", work/"frozen"
    for n in ("engine.json","freeze.json"):
        same(digest(raw/n),digest(frozen/n),"observation archive")
    same(read(raw/"engine.json"),engine,"native engine")
    same(E.manifest(raw/"sources"),read(frozen/"freeze.json"),"native inputs")
    same(digest(obs/"theseus"),engine["cli"],"native CLI")
    pins = read(obs/"pins.json")
    same([pins["cli"],pins["engine"],pins["manifest"],pins["options"]],
         [engine["cli"],digest(raw/"engine.json"),digest(raw/"freeze.json"),
          dict(coalesced=True,fuel=10_000,nodes=1_000_000,timeout_s=240,threads=1,std="c++20",
               variants=["gcc-O0","gcc-O2","clang-O0","clang-O2"])],"native bounds")
    ids = [c["id"] for c in read(raw/"sources/cases.json")["cases"]]
    need(len(set(ids))==len(ids)==39,"observation population")
    same(sorted(x.name for x in (obs/"cases").iterdir()),sorted(ids),"native cases")
    report = read(obs/"summary.json")
    records = report["records"]
    same([x["case"] for x in records],ids,"native coverage")
    for x in records:
        need(x["complete"] is True and len(x["stages"])==11 and len(x["native"])==4 and
             all(s["status"]=="pass" for s in x["stages"].values()),"incomplete observations")
    same(report,dict(round=trial,planned=39,complete=39,fixed=39,inventory=39,complete_searches=39,
                     native=156,failed_cases=[], outcomes={"pass":429},pins=digest(obs/"pins.json"),
                     records=records),"native summary")
    return report


def reconcile(report, observed, joined, data, folder):
    """Recount per-case claims without granting credit to incomplete direct calls."""
    mode = report["mode"]
    rows = report["records"]
    same([joined["proof"],joined["machine"],joined["inputs"],joined["seconds"]],
         [digest(folder/"summary.json"),digest(folder/"machine.json"),digest(folder/"inputs.json"),
          report["wall_s"]],"combined receipt")
    same(joined["observations"],{k:v for k,v in observed.items() if k!="records"},"native join")
    replies = {x["case"]:x for x in observed["records"]}
    cases = read(folder/"archive/sources/cases.json")["cases"]
    same(dict(Counter(case["family"] for case in cases)),ORDER,"families")
    same([x["id"] for x in joined["cases"]],[c["id"] for c in cases],"case order")
    count = Counter()
    for case,row in zip(cases,joined["cases"],strict=True):
        label = case["id"]
        group = {u["module"]:u for u in rows if u["case"]==label}
        caller = group["Caller"]
        complete = all(u["status"]==("matched control" if u["role"]=="control" else "pass") for u in group.values())
        automatic = complete and mode=="first" and caller["direct"]
        same([caller["complete_case"],caller["automatic"]],[complete,automatic],"completion scope")
        same(row,dict(id=label,family=case["family"],shape=case["shape"],answer=case["answer"],
                      source=data["sources"][label+"/"+case["program"][2]]["sha256"],
                      outcomes={m:u["status"] for m,u in group.items()},
                      failed_stages={m:u["stage"] for m,u in group.items() if "stage" in u},
                      blocked={m:u["blocked"] for m,u in group.items() if "blocked" in u},
                      goals={m:u["residuals"] for m,u in group.items() if u["residuals"]},
                      linked=complete,automatic=automatic,native=replies[label]["native"],observed=True,
                      seconds=sum(u["wall_s"] for u in group.values())),"joined case")
        count.update(dict(open=int(caller["status"]=="pass"),complete=int(complete),automatic=int(automatic)))
    same({k:joined["summary"][k] for k in count},dict(count),"coverage")
    same([report["automatic_clients"],report["complete"],report["planned"]],[count["automatic"],count["complete"],39],
         "coverage on same cases")
    return dict(count)


def transfer(E,root,name,logs,context):
    project, work = r.location(root,name),r.out(root,name)
    initial = name.endswith("-transfer")
    version = int(name[1]) if initial else 2
    mode = "first" if initial else name.rsplit("-",1)[1]
    trial = f"v{version}-initial"
    folder = work/mode
    old = work/"first"
    plan = work/("assisted-attempt" if mode=="assisted" else "attempt")
    observed = work if initial else work/"observed"
    anchor = 2 if version==1 else 5 if initial else 3 if mode=="assisted" else 2
    if version!=1:
        tests(logs[0],(5 if version==2 else 7) if initial else 2)
    data = E.attempt_keys(plan)
    same(proof.tree(folder/"archive"),proof.tree(plan),"proof bytes")
    same(read(folder/"inputs.json")["recheck"],receipt(old) if mode=="recheck" else None,"rerun receipt")
    same(data["previous"],receipt(old) if mode=="assisted" else None,"prior proof")
    same(read(work/"frozen/freeze.json"), data["sources"], "selection source")
    same(read(observed/"frozen/freeze.json"),data["sources"],"observation source")
    if initial or mode == "assisted":
        same(E.files(work/("assisted-proofs" if mode=="assisted" else "proofs")),data["proofs"],"proof inventory")
    report = proof.evaluate(E,folder,context,mode)
    observations = native(E,observed,context[0],trial)
    proof.stdout(logs[anchor:anchor+2],report)
    proof.stdout(logs[anchor+2:anchor+4],observations)
    published = project/f"transfer/round{version}"/("initial-results.json" if initial else mode+"-results.json")
    same(digest(published),PUBLISHED[name],"released outcome reference")
    if version==1:
        same(dict(Counter(x["role"] for x in report["records"] if x["status"]=="pass")),
             dict(header=39,program=39,contract=48,client=17,witness=39),"passing groups")
        # The v1 public evidence reader independently recomputes combined.json and comparable outcomes.
        read(work/"combined.json")
        kinds = Counter()
        for row in report["records"]:
            if row.get("stage")!="proof" or row["status"]=="matched control":
                continue
            log = (folder/row["case"]/row["module"]/"proof.log").read_text()
            if row["role"]=="body":
                need("error: Unexpected syntax" in log and "cpp_enter using link" in log,"provider failure")
                kinds["provider"] += 1
            elif row["role"]=="control":
                need("'change' tactic failed" in log,"negative diagnostic")
                kinds["change"] += 1
            elif "⊢ Expression book.provider.ledger" in log:
                kinds["literal"] += 1
            elif "⊢ Local book.provider.ledger" in log:
                kinds["local"] += 1
            elif "not explicitly referenced" in log:
                kinds["unused"] += 1
        same(dict(kinds),dict(provider=48,literal=12,local=7,unused=3,change=19),"first diagnoses")
        return dict(proofs=proof.round1(report,name),open_callers=17,diagnoses=dict(kinds),
                    combined=digest(work/"combined.json"),
                    observations={k:v for k,v in observations.items() if k!="records"}), [report,observations]
    joined_path = work/("combined.json" if initial else "result.json")
    joined = read(joined_path)
    same([report["round"],joined["mode"],joined["round"]],[trial,mode,trial],"transfer version")
    same(comparable(joined),comparable(read(published)),"all published claims and charges")
    counts = reconcile(report,observations,joined,data,folder)
    if initial:
        same(digest(project/f"transfer/round{version}/selection.json"),SELECTION[version],"published selection")
        result = replay(work,logs)
    else:
        same(counts,dict(open=39,complete=10 if mode=="recheck" else 39,automatic=0),"second outcome")
        result = dict(mode=mode,receipt=receipt(old),roles=report["roles"])
    result.update(outcomes=report["outcomes"],groups=report["groups"],open_callers=counts["open"],
                  automatic=counts["automatic"],complete=counts["complete"],billing=joined["billing"],
                  observations=joined["observations"])
    result["combined" if initial else "result"] = digest(joined_path)
    if version==3:
        same([counts, report["automatic_bodies"],report["groups"],report["outcomes"]],
             [dict(open=39,automatic=39,complete=39),0,909,{"pass":870,"matched control":39}],"third transfer")
        result["automatic_implementations"] = [f for f,n in ORDER.items()
                                               if f!="paired" and joined["families"][f]["automatic"]==n]
        same(result["automatic_implementations"],["array","dynamic","lifetime"],"third direct clients")
    return result,joined
