"""Synthetic receipts and public checkpoint projections. No release trees or process launches."""
import copy
from dataclasses import replace
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


def no_process(event, args):
    if event in {"subprocess.Popen", "os.system", "os.exec", "os.posix_spawn", "os.fork", "socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(no_process)
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(Path.cwd()/"verification/deterministic")]
import b1_checkpoint as cp
import b1_checkpoint_join as j
from b1_coverage import key, digest, encode


SRC = {"commit":"a"*40,"tree":"b"*40}
REV = SRC["commit"]
REVIEW = key("scope")


def model():
    def row(name, phase, arms, **kwargs):
        return dict(id=name, phase=phase, arms=arms, input="local", applications=["example"],
                    protocol="single", controls=["wrong"], replay=["proof"], **kwargs)
    rows = [row("preserve",0,["B0"]), row("overlap",1,["s","a","b","c","d"]),
            row("diagnose",1,["one","two","three"]), row("joint",4,["explicit"]),
            row("shadow",7,["direct","graph","isolated"],condition={"example":"absent"}),
            row("transport",11,["positive"])]
    rows[2]["protocol"] = "compare"
    rows[4]["applications"] = ["identical"]
    rows[4]["condition"] = {"identical":"absent"}
    for name, arms in (("edit",["clean","warm-lake","warm-reuse"]),("reuse",["declaration-only","subproof"])):
        x = row(name,11,arms)
        x.update(protocol="paired", applications=["case-a","case-b"])
        rows.append(x)
    protocols = {p:dict(repeats=1,order="fixed",lane="serial") for p in ("single","compare")}
    protocols["paired"] = dict(repeats=5, order="alternating", lane="serial", passes=["fresh","repeat"])
    matrix = dict(launch="e"*40, version=1, schedule=dict(checkpoints=list(cp.PHASES)), protocols=protocols,
                  rows=rows, cases={case:dict(cohort="public") for r in rows for case in r["applications"]},
                  mandatoryTheorems=["joint","transport","reuse"],sharedTrial=["joint","transport"])
    groups = {g:[f"R{i}_{j}" for j,_ in enumerate(pair[1].split())] for i,(g,pair) in enumerate(cp.MODULES.items())}
    return matrix, dict(companions=groups, cases=[[str(i)] for i in range(27)])


def maintenance(due, stamps, outer):
    names = [k for k,s in due.items() if s["row"] in ("edit","reuse")]
    measured, cost, consumed, grouped, joins, reports = [], [], [], {}, [], []
    for i,n in enumerate(names):
        stamp = stamps[n]
        s = due[n]
        measured.append(dict(name=n,receipt=stamp["sha256"],command=stamp["command"],
                             startNs=stamp["startNs"],endNs=stamp["endNs"]))
        prep = [dict(mode="prep")] if i<60 else []
        cost.append(dict(key=n, supervisor=stamp["sha256"],preparation=prep))
        consumed.extend(dict(slot=n,mode=p["mode"]) for p in prep)
        grouped.setdefault((s["row"],s["trial"],s["output"]),[]).append(dict(slot=n,receipt=stamp["sha256"]))
    for i,(triple, arms) in enumerate(grouped.items()):
        start = measured[-1]["endNs"] + 2*i
        group = dict(zip(("row","trial","output"),triple))
        doc = dict(schema="theseus.b1-edit-join/1",group=group,arms=arms,policy=key(["audit",i]),acceptance=False,
                   clock=dict(startNs=start,endNs=start+1))
        raw = (json.dumps(doc,sort_keys=True,indent=2)+"\n").encode()
        joins.append(dict(name="join-"+key(group),receipt=digest(raw),command=doc["policy"],startNs=start,endNs=start+1))
        reports.append(doc)
    outer["editLedger"] = dict(authorization=key("authorization"),measured=measured, joins=joins,
                               nextWave=dict(wave=len(stamps),startNs=stamps["checkpoint-11"]["startNs"]))
    outer["missingJoinCount"] = 0
    series = dict(schema="theseus.b1-edit-review/1",review=REVIEW,authorization=key("authorization"),
                  nextWave=outer["editLedger"]["nextWave"],semantic=reports,
                  measured=dict(ledger=cost,baselines=40,counters=dict(editMediansPositive=False)))
    return dict(schema="theseus.b1-edit-consumption/1",review=REVIEW,consumed=consumed,series=series)


def fixture(phase=2, previous=None):
    matrix, panel = model()
    expanded = cp.expansion(matrix,phase,[])
    slots = {"slot/"+s["slot"]:s for s in cp.expansion(matrix,11,[])["slots"]}
    held = next(iter(slots))
    authority = {"reference":"plan","preserve":dict(requires=["reference"],slot=held,policy=key(slots[held]))}
    historical = dict(revision=matrix["launch"],policy=key(authority),status="checked-observations",credits=0,
                      receipts=[[n,key(n)] for n in authority])
    entries, routes, stamps, observations = [], {}, {}, []
    cut = f"checkpoint-{phase}"
    def add(keys,handler):
        name = keys[0]
        wave = len(entries)+1
        if name in cp.KEYS:
            base = cp.reservation(SRC,matrix,name)
        elif name=="a5-check":
            base = dict(keys=keys,revision=REV,condition=None,lane="serial",policy=key(name))
        else:
            policy = key([dict(policy=key(slots[k]),lane="serial",revision=REV) for k in keys])
            base = dict(keys=keys,revision=REV,condition=slots[name]["condition"],lane="serial",policy=policy)
        job = dict(base,argv=["synthetic",name],env={},output=f"output-{wave}")
        item = dict(owner=name,handler=handler,keys=keys,job=job,reader=handler+".check",digest=key(job),wave=wave)
        entries.append(item)
        for i,k in enumerate(keys):
            routes[k] = dict(kind="driver",stage=str(wave),wave=wave,ordinal=i,output=job["output"],command=key(job))
        if cut not in stamps:
            stamps[name] = dict(startNs=wave*100,endNs=wave*100+20,command=key(job),exit=0,sha256=key(["receipt",name]))
    for n in cp.PHASES:
        for row in matrix["rows"]:
            if row["id"]=="preserve" or row["phase"]>n:
                continue
            keys=[k for k,s in slots.items() if k not in routes and s["row"]==row["id"]]
            if not keys:
                continue
            if row["id"] in ("diagnose","overlap","shadow"):
                add(keys,row["id"])
            else:
                for k in keys:
                    add([k],row["id"])
            if row["id"]=="overlap":
                add(["a5-check"],"overlap")
        add(["checkpoint-"+str(n)],"checkpoint")
    approved = dict(schema="theseus.static-coverage/1",status="planning-only",review=REVIEW,
                    historical=authority,final=list(routes.items()))
    table = dict(jobs=entries,review=REVIEW,source=REV,conflicts=[],unresolved=[],status="reviewed-static",
                 acceptance=False,execution=False)
    report = dict(schema="theseus.b1-barrier/2",status="projection-outer-only",review=REVIEW,acceptance=False,
                  historicalCredits=0,newBodyCredits=0,policy=key(["policy",n]),events=key(["events",phase]),
                  run=key("run"),clock=key("time"),stamps=stamps,stops=[],pilotRequired=True,
                  missingKeys=[k for k,r in routes.items() if r["wave"]>routes[cut]["wave"]],
                  total={},idleNs=0,spanNs=stamps[cut]["endNs"])
    pilot = [stamps[k]["sha256"] for k in (entries[0]["owner"],"a5-check")]
    for entry in entries:
        name, keys = entry["owner"], entry["keys"]
        if name not in slots or name not in stamps:
            continue
        rows, children = [], []
        result=dict(status="checked-observations",rows=rows)
        if entry["handler"]=="overlap":
            result.update(schema="theseus.b1-overlap/1",receipts=pilot,revision=REV,review=REVIEW,
                          arms=[{"arm":slots[k]["arm"],"key":k,"status":"observed" if i<4 else "stopped"}
                                for i,k in enumerate(keys)])
        if entry["handler"]=="shadow":
            result.update(status="checked-shadow",a5=pilot,conditional=dict(skipped=keys,
                          witness=dict(condition="absent",triggered=False,credits=0,fallbackExecutions=0)))
        for i,k in enumerate(keys):
            state = "checked"
            if entry["handler"]=="overlap" and i==4:
                state = "not-started"
            if entry["handler"]=="shadow":
                state = "guard-not-triggered"
            rows.append(dict(key=k,control="negative",replay="module"))
            children.append(dict(key=k,policy=key(slots[k]),disposition=state,evidence=["rows",i],
                                 controls=[["wrong",["rows",i,"control"]]] if state=="checked" else [],
                                 replay=[["proof",["rows",i,"replay"]]] if state=="checked" else []))
        observations.append(j.Checked(name,dict(stamps[name]),entry["reader"],result,children))
    requests = j.requests(matrix,panel,expanded)
    items = [dict(key=[n,i],target=t,disposition="checked",evidence=key([n,i,t]))
             for n,v in requests.items() for i,t in enumerate(v)]
    scope = dict(review=REVIEW,run=report["run"],clock=report["clock"],checkpoint=phase,revision=REV,matrix=key(matrix))
    spec = dict(name=cut+"-separate",keys=[i["key"] for i in items],command=key(["cmd",phase]),
                output=cut+"-extra",reader="other.check",profile=key("profile"),visibility=key("isolated"),
                inputs=key("cases"))
    plan = dict(scope=scope,requests=requests,jobs=[spec])
    end = stamps[cut]["startNs"]
    record = dict(job=key(spec),stamp=dict(command=spec["command"],exit=0,startNs=end-8,endNs=end-2,
                                          sha256=key(["s",phase])),
                  result=dict(status="checked-observations",missing=[],failed=[],items=items),
                  startNs=end-9,endNs=end-1,costs=dict(elapsedNs=8,userUs=1,systemUs=2,peakKiB=4))
    supplement = dict(policy=plan,pin=key(plan),checked=[record])
    edits = maintenance(slots,stamps,report) if phase==11 else None
    context = j.Context(approved,table,report,observations,historical,supplement,previous,edits)
    evidence = dict(roots=[r["name"] for g in cp.companions(panel) for r in g["roots"]])
    return SRC, next(r["job"] for r in entries if r["owner"]==cut),matrix,panel,expanded,evidence,context


class Checkpoint(unittest.TestCase):
    def test_public_groups(self):
        import b1_controls
        _, matrix, panel = cp.c.policies()
        groups = cp.companions(panel)
        roots = [r["name"] for g in groups for r in g["roots"]]
        b1_controls.require_companions(matrix, {k:roots for k in cp.KEYS})
        self.assertEqual(cp.audit(groups).count(b"#print axioms "),29)
        choices = sorted(r["id"] for r in matrix["rows"] if r["protocol"] == "compare")
        for phase in cp.PHASES:
            initial = cp.expansion(matrix,phase,[])
            promoted = cp.expansion(matrix,phase,choices)
            rows = set(r["row"] for r in initial["slots"])
            self.assertEqual((len(rows),len(initial["slots"])),cp.TARGETS[phase])
            base = {r["slot"]:r for r in initial["slots"]}
            self.assertEqual([r for r in promoted["slots"] if r["slot"] in base],initial["slots"])
            self.assertEqual({r["row"] for r in promoted["slots"] if r["slot"] not in base},
                             rows.intersection(choices))

    def test_all_four(self):
        previous = None
        for phase in cp.PHASES:
            now = j.reconcile(*fixture(phase,previous))
            self.assertEqual(now["acceptance"],False)
            self.assertIsNone(now["freeze"])
            self.assertIsNone(now["economicCredit"])
            self.assertEqual(len(now["carried"]),len(previous["observations"]) if previous else 0)
            self.assertEqual(now["dispositions"]["not-started"],1)
            if phase>=7:
                self.assertEqual(now["dispositions"]["guard-not-triggered"],3)
            previous = now
        self.assertEqual(list(now["companions"]),cp.KEYS)
        self.assertEqual(len(now["comparison"]["joins"]),20)
        self.assertFalse(now["comparison"]["positiveMedians"])
        self.assertEqual(now["supplements"]["checkpoint-11"]["subjects"]["freeze-preparation"],14)

    def test_carry_proof_timeouts(self):
        # The stress reader itself has 80-slot fixtures. Here retain only
        # the four censored slots to exercise the cumulative checkpoints.
        matrix,panel = model()
        _, full, _ = cp.c.policies()
        row, = [r for r in full["rows"] if r["id"]=="stress-prefix"]
        matrix["rows"].append(dict(row,sizes=[16]))
        matrix["cases"]["failed-body"] = dict(cohort="public")
        self.enterContext(patch(__name__+".model", return_value=(matrix,panel)))
        previous = None
        for phase in cp.PHASES:
            args = fixture(phase,previous)
            if phase < 7:
                previous = j.reconcile(*args)
                continue
            ctx = args[-1]
            slots = {"slot/"+s["slot"]:s for s in args[4]["slots"] if s["row"]=="stress-prefix"}
            self.assertEqual(len(slots),4)
            stamps = ctx.barrier["stamps"]
            inner = [dict(stamps[k],exit=-9,status="proof-timeout") for k in slots]
            observations = [dict(key=k,status="proof-timeout",peakComplete=False,
                                 receipt=stamps[k]["sha256"],review=REVIEW) for k in slots]
            report = dict(observations=observations,complete=False,proofTimeouts=list(slots))
            with patch.object(j.stress,"check",return_value=report):
                _, readings = j.stress_readings(None,SRC,slots,[],REVIEW,inner,ctx.barrier)
            for entry in ctx.table["jobs"]:
                if entry["owner"] in slots:
                    entry.update(handler="stress",reader="b1_stress.check")
            ctx.observations[:] = [readings.get(o.owner,o) for o in ctx.observations]
            result = j.reconcile(*args)
            self.assertFalse(result["acceptance"])
            self.assertEqual(result["dispositions"]["stopped"],4)
            for k in slots:
                self.assertIn(k,result["firstObserved" if phase==7 else "carried"])
                item = result["observations"][k]
                self.assertEqual([item["status"],item["controls"],item["replay"]],["stopped",[],[]])
                self.assertEqual(item["outstanding"]["replay"],slots[k]["replay"])
            if phase==11:
                previous["observations"][next(iter(slots))]["outstanding"]["replay"] = []
                with self.assertRaisesRegex(ValueError,"stale carried obligations"):
                    j.reconcile(*args)
            previous = result

    def test_carry(self):
        previous = j.reconcile(*fixture())
        for prev in (None,dict(previous,clock=key("other")),dict(previous,companions={}),
                     dict(previous,observations={}),dict(previous,supplements={})):
            with self.assertRaises(ValueError):
                j.reconcile(*fixture(4,prev))
        args = fixture(4,previous)
        args[-1].observations[1].result["rows"][0]["control"]="different"
        with self.assertRaises(ValueError):
            j.reconcile(*args)

    def test_slots(self):
        for mutation in (
            lambda a:a[-1].observations.pop(),
            lambda a:a[-1].observations.reverse(),
            lambda a:a[-1].observations[0].result.update(receipts=[key("alien")]),
            lambda a:a[-1].observations[0].children[-1].update(disposition="checked"),
            lambda a:a[-1].observations[1].children[0].update(evidence=["rows",1]),
            lambda a:a[-1].observations[1].children[0].update(controls=[]),
            lambda a:a[-1].observations[1].children[0].update(policy=key("other")),
            lambda a:a[-1].observations[1].children[0].update(replay=[["proof",["rows",-1]]]),
            lambda a:a[-1].observations[1].result.update(status="proof-timeout"),
            lambda a:a[-1].observations[1].result.update(proofTimeouts=["stopped"],complete=False),
            lambda a:a[-1].observations[1].result.update(missingRoles=["replay"]),
            lambda a:a[-1].historical["receipts"].pop(),
            lambda a:a[-1].table["jobs"][0].update(reader="other.check"),
            lambda a:a[-1].approved["final"][1][1].update(ordinal=0),
            lambda a:a[-1].barrier["stamps"]["checkpoint-2"].update(exit=1),
            lambda a:a[-1].barrier["stamps"]["checkpoint-2"].update(sha256=key(["receipt","a5-check"])),
            lambda a:a[-1].barrier.update(missingKeys=[]),
            lambda a:a[-1].barrier.update(pilotRequired=False),
            lambda a:a[-2]["roots"].pop(),
        ):
            a = fixture()
            mutation(a)
            with self.subTest(line=mutation.__code__.co_firstlineno):
                with self.assertRaises(ValueError):
                    j.reconcile(*a)

    def test_non_alias(self):
        for mutation in (
            lambda r:r["result"]["items"].pop(),
            lambda r:r["result"]["items"][1].update(key=r["result"]["items"][0]["key"]),
            lambda r:r["result"]["items"][0].update(target="other"),
            lambda r:r["result"].update(failed=["unpaid"]),
            lambda r:r["result"]["items"][0].update(disposition="inapplicable", reason="arbitrary"),
            lambda r:r["stamp"].update(sha256=key(["receipt","a5-check"])),
            lambda r:r.update(job=key("alien")),
            lambda r:r.update(endNs=87654),
            lambda r:r["costs"].update(elapsedNs=9),
        ):
            a=fixture()
            mutation(a[-1].supplemental["checked"][0])
            with self.subTest(line=mutation.__code__.co_firstlineno):
                with self.assertRaises(ValueError):
                    j.reconcile(*a)

    def test_semantic_gate(self):
        prev=None
        for phase in (2,4,7):
            prev=j.reconcile(*fixture(phase,prev))
        args=fixture(11,prev)
        for mutation in (
            lambda ctx:ctx.edits["consumed"].pop(),
            lambda ctx:ctx.edits["series"]["semantic"][0].update(group={}),
            lambda ctx:ctx.edits["series"]["semantic"][0].update(extra=1),
            lambda ctx:ctx.edits["series"]["semantic"][0]["arms"].reverse(),
            lambda ctx:ctx.barrier["editLedger"]["joins"][0].update(receipt=key("changed")),
            lambda ctx:ctx.barrier.update(missingJoinCount=1),
            lambda ctx:ctx.supplemental["checked"][0]["result"]["items"].pop(),
        ):
            a=copy.deepcopy(args)
            mutation(a[-1])
            with self.subTest(line=mutation.__code__.co_firstlineno):
                with self.assertRaises(ValueError):
                    j.reconcile(*a)
        with self.assertRaises(ValueError):
            j.reconcile(*args[:-1],replace(args[-1],edits=None))

    def test_projection(self):
        matrix,panel=model()
        base = cp.expansion(matrix,2,[])
        self.assertEqual(len(cp.expansion(matrix,2,["diagnose"])["slots"])-len(base["slots"]),30)
        groups = cp.companions(panel)
        self.assertEqual(cp.audit(groups).count(b"#print axioms"),29)
        with patch.object(cp.build,"environment",return_value={}), patch.object(cp,"check_sources"), \
             patch.object(cp.c,"policies",return_value=({},matrix,panel)), \
             patch.object(cp,"TARGETS",{n:(len({s["row"] for s in cp.expansion(matrix,n,[])["slots"]}),
                                               len(cp.expansion(matrix,n,[])["slots"])) for n in cp.PHASES}):
            reserved={name:cp.reservation(SRC,matrix,name) for name in cp.KEYS}
            jobs=cp.jobs(HERE,SRC,reserved,[])
            self.assertEqual([x["keys"][0] for x in jobs],cp.KEYS)
            recipe,generated=cp.dispatch(HERE,SRC,jobs[0],[])
            self.assertEqual(recipe[0]["argv"],jobs[0]["argv"])
            self.assertEqual(generated["CheckpointRoots.lean"],cp.audit(groups))
            reserved[cp.KEYS[0]]["policy"]=key("wrong")
            with self.assertRaises(ValueError):
                cp.jobs(HERE,SRC,reserved,[])

    def test_archive(self):
        matrix,panel=model()
        expanded=cp.expansion(matrix,2,[])
        groups=cp.companions(panel)
        count={"attempted":16,"closed":13,"assisted":3}
        names=[r["name"] for g in groups if not g["local"] for r in g["roots"]]
        report="".join("'"+name+"' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n" for name in names)
        out = [encode(expanded)+b"\n",cp.COUNTED.encode()+b"\n",
               f"While checks {count} {count} {cp.REJECTIONS}\n".encode(),*[b""]*5,report.encode(),
               b"replaying CheckpointRoots with --fresh\n"]
        name="checkpoint-2"
        with TemporaryDirectory() as tmp,patch.object(cp.build,"environment",return_value={}):
            folder=Path(tmp).resolve()/name
            folder.mkdir()
            plan=cp.steps(folder.parent,name,expanded,groups)
            def save(rows):
                raw=encode(rows)+b"\n"
                (folder/"commands.json").write_bytes(raw)
                return dict(startNs=1,endNs=21,sha256=digest(raw))
            rows=[]
            for i,step in enumerate(plan):
                row=dict(**step,exit=0,startNs=2*i+1,endNs=2*i+2,userUs=1,systemUs=1,peakKiB=1024)
                for k in ("tmp","regressions"):
                    (folder/f"{k}-{i}").mkdir()
                for k,raw in (("stdout",out[i]),("stderr",b"")):
                    (folder/step[k]).write_bytes(raw)
                    row[k+"Sha256"]=digest(raw)
                if i==8:
                    for k,suffix,raw in (("source","lean",cp.audit(groups)),("module","olean",b"olean\x04\x014.37.1\0"+bytes(150))):
                        (folder/("CheckpointRoots."+suffix)).write_bytes(raw)
                        row[k]=digest(raw)
                rows.append(row)
            check=lambda r:cp.archive(folder,plan,expanded,groups,save(r))
            self.assertEqual(check(rows)["charges"]["commands"],10)
            for mutation in (lambda r:r[2].update(startNs=1),lambda r:r[3].update(exit=1),
                             lambda r:r.pop(),lambda r:r[4].update(argv=["alternate"])):
                changed=copy.deepcopy(rows)
                mutation(changed)
                with self.assertRaises(ValueError):
                    check(changed)
            for i,raw in [(0,b"{}\n"),(1,b""),(2,b""),(8,report.replace("Quot.sound","bad").encode()),
                          (8,report.split("\n",2)[2].encode()),(9,b"")]:
                changed=copy.deepcopy(rows)
                changed[i]["stdoutSha256"]=digest(raw)
                path=folder/rows[i]["stdout"]
                path.write_bytes(raw)
                with self.assertRaises(ValueError):
                    check(changed)
                path.write_bytes(out[i])


if __name__=="__main__":
    unittest.main()
