"""Static source checks and invented observations. Run from the project directory."""
from pathlib import Path
from copy import deepcopy
from unittest.mock import patch
import json
import re
import sys
import unittest
import tempfile


def deny(event, args):
    if event in ("subprocess.Popen","os.fork","os.system","os.exec","os.posix_spawn","socket.connect"):
        raise AssertionError("external action "+event)


sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),"verification/deterministic"]
import b1_wand as w
import b1_prune as q

PLAN=json.loads(Path("verification/deterministic/matrix/plan.json").read_bytes())
SYSTEM=dict(roots=["/synthetic/lib"],tools={k:dict(path="/synthetic/bin/"+k)
            for k in ("lean","checker","lake","clang","importer")})
REV=dict(commit="a"*40)


def dump(obj):
    return json.dumps(obj,ensure_ascii=False,sort_keys=True,separators=(",",":"))


def planner(root,laws,n,paths):
    leaves=[dict(origin=root+p,path=list(map(int,p.split(".")[1:]))) for p in paths.split()]
    body=leaves[0]
    for i,leaf in enumerate(leaves[1:]):
        body=dict(consume=body,restore=leaf) if i<n else dict(both=[body,leaf])
    if laws:
        body=dict(extract=w.m.NEUTRAL+"focus",input=body,constants=laws)
    return dict(version=1,backtrack=True,root=root,limit=256,tried=7,total=7,skipped=[],recipe=body,
                remaining="emp")


def wand_logs(case,slot,texts):
    logs=dict.fromkeys(case["order"],"")
    site,arm=slot["case"],slot["arm"]
    for mod,t in texts.items():
        names=re.findall(r"^#print axioms (\S+)$",t,re.M)
        logs[mod]="".join("'"+w.owner(site)+"."+n+"' depends on axioms: [propext]\n" for n in names)
    logs[w.INPUT]+="".join(dump(planner(*request))+"\n" for request in reversed(w.recipe(site,arm)))
    logs[w.AUDIT]="".join(f"{root} uses {c} {n} times\n" for root,c,n in w.references(site,arm))
    logs[w.AUDIT]+=f"checked return chain {site} {arm}\n"
    return logs


def synthetic_surface(site):
    rows=[dict(module=m,imports=[],declarations=[]) for m in q.p.PACKAGES[site] if m.startswith("Trial")]
    for group in q.ENDPOINTS[site].values():
        for name in group:
            rows[0]["declarations"].append(dict(name=name,typeHash="10",typeNodes=5,
                                                valueNodes=40,references=[]))
    if site=="unique":
        rows.extend(dict(registry=k,entries=v) for k,v in q.REGISTRY.items())
    trace=[]
    lines=list(map(dump,rows))
    if site=="scan":
        lines.append(q.SELECTED)
        names=("phase initiation footprint initialValue initialCost room guard body preservation "
               "frame progress result cost exit cleanup finalCost").split()
        trace=[dict(generated=16,rule="Theseus.Framework.VC.Plan.run"),{}]+[
            dict(attempt="while."+s) for s in names]
    return "\n".join(lines),"\n".join(map(dump,trace))


def prune_logs(d):
    logs={"compile-"+m:"" for m in d["inputs"]}
    if d["positive"]:
        surface,vc=synthetic_surface(d["site"])
        logs["compile-"+d["site"].title()+"Audit"]=surface
        if vc:
            logs["compile-TrialScan"]=vc
        logs["kernel"]="".join("replaying "+s+"\n" for s in d["budget"]["checked"])
    for m,cause in d["budget"]["expected"].items():
        logs["compile-"+m]="error: "+cause
    return logs


class Comparisons(unittest.TestCase):
    def test_routes(self):
        for handler,slots in ((w.assign,w.assign.base_slots(PLAN)),(q,q.row_slots(PLAN))):
            jobs,missing=handler.proposals(HERE,REV,slots,None,PLAN,SYSTEM)
            self.assertFalse(missing)
            self.assertEqual(len(set(j["output"] for j in jobs.values())),6)
            routes={k:dict(output=j["output"],command=q.key(j),ordinal=0,wave=i)
                    for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(handler.proposals(HERE,REV,slots,routes,PLAN,SYSTEM)[0],jobs)
            routes[next(iter(jobs))]["wave"]=3
            with self.assertRaises(ValueError):
                handler.proposals(HERE,REV,slots,routes,PLAN,SYSTEM)
            altered=deepcopy(slots)
            altered[next(iter(jobs))]["arm"]="holder"
            with self.assertRaises(ValueError):
                handler.proposals(HERE,REV,altered,None,PLAN,SYSTEM)

    def test_wand(self):
        deps=w.assign.support()
        first={}
        for s in w.assign.base_slots(PLAN).values():
            site,arm=s["case"],s["arm"]
            texts,case,files=w.assign.recipe(HERE,s,deps)
            split=w.sections(site,arm)
            spine={k:v for k,v in split.items() if k!="recovery"}
            self.assertEqual(first.setdefault(site,spine),spine)
            self.assertEqual(split["recovery"].count("cpp_reserve"),int(arm==w.AUTO))
            self.assertIn("theorem restore",split["recovery"])
            self.assertNotIn("ResourceLaw.storeThrough",texts[w.INPUT])
            raw=dict(wholeFiles={f:2 for f in files},generatedBytes={},
                     generated={m:w.b.n.lex(t,".lean") for m,t in texts.items()},
                     translated={k:1 for k in case["native"]})
            prices=w.assign.prices(case,s,texts,raw)
            self.assertGreater(prices["withinApplication"]["recovery"],1)
            logs=wand_logs(case,s,texts)
            got=w.assign.reports(case,s,texts,logs)
            self.assertEqual(len(got["recipes"]),int(site==w.GATE)+int(arm==w.AUTO))
            with self.assertRaises(ValueError):
                w.assign.reports(case,s,texts,dict(logs,**{w.AUDIT:""}))
            bad=logs.copy()
            if arm==w.AUTO:
                row=planner(*w.recipe(site,arm)[-1])
                row["recipe"]=dict(origin=row["root"]+"0.0",path=[0])
                bad[w.INPUT]="\n".join(dump(row) if line.startswith("{") and
                    json.loads(line)["root"]==row["root"] else line for line in bad[w.INPUT].splitlines())
            else:
                bad[w.INPUT]+=dump(planner(*w.recipe(site,w.AUTO)[-1]))
            with self.assertRaises(ValueError):
                w.assign.reports(case,s,texts,bad)

    def test_both_reductions(self):
        earlier={}
        count=0
        cuts=0
        for site in q.SITES:
            case=q.trials(site)
            self.assertEqual(len(case["native"]),4)
            for arm in q.ARMS:
                items=[]
                for label,edits in q.batches(site,arm):
                    d=q.design(site,label,edits)
                    steps=list(q.specs(HERE,d,case,SYSTEM))
                    self.assertEqual(len({t["name"] for t in steps}),len(steps))
                    self.assertEqual(4*int(arm=="original"),sum(t["name"].startswith("read-") for t in steps))
                    logs=prune_logs(d)
                    result=q.evidence(d,logs)
                    items.append(result)
                    count+=1
                    self.assertTrue(d["changed"]["message"].startswith("changed observable"))
                    self.assertEqual(d["positive"],steps[-1]["name"]=="kernel")
                    if not result["positive"]:
                        cuts+=1
                        self.assertTrue(result["blocked"])
                        self.assertFalse(result["endpoints"])
                        self.assertEqual(steps[-1]["reason"],result["reason"])
                        continue
                    self.assertEqual(d["budget"]["checked"],
                                     [m for m in d["inputs"] if m not in d["budget"]["expected"]])
                    for bad,datum in (("kernel",""),("compile-Smuggled",""),
                                      ("kernel",logs["kernel"].replace("replaying Layer\n","")),
                                      ("kernel",logs["kernel"]+"extra\n")):
                        with self.assertRaises(ValueError):
                            q.evidence(d,dict(logs,**{bad:datum}))
                q.reduction(site,arm,earlier,items)
                with self.assertRaises(ValueError):
                    q.reduction(site,arm,earlier,items[:-1])
                if arm=="retained-union":
                    for path in ("surface","prices"):
                        wrong=deepcopy(items)
                        if path=="prices":
                            wrong[0][path]["scope"]["U.tokens"]+=1
                        else:
                            wrong[0][path]["extra"]=True
                        with self.assertRaises(ValueError):
                            q.reduction(site,arm,earlier,wrong)
                earlier[site,arm]=items
        self.assertEqual((count,cuts),(12,4))

    def test_boundaries(self):
        for site in q.SITES:
            report,vc=synthetic_surface(site)
            for replacement in (report.replace(q.ENDPOINTS[site]["client"][0],"other"),
                                report.replace(q.SELECTED if site=="scan" else q.OW+".move","other")):
                with self.assertRaises(ValueError):
                    q.check_surface(site,replacement,vc)
            if vc:
                with self.assertRaises(ValueError):
                    q.check_surface(site,report,vc.replace("while.frame","while.other"))
        with patch.object(q.cov,"policies",return_value=(None,PLAN,None)):
            files=q.sources(list(q.row_slots(PLAN).values()))
        self.assertTrue(set(q.PINS)<=set(files))
        self.assertIn(q.SELF,files)

    def test_expected_failure(self):
        step=dict(name="compile-Body",reason="missing premise",output="Body.olean")
        event=dict(startNs=4,endNs=20,userUs=0,systemUs=1,exit=1,peakKiB=900)
        log="error: missing premise"
        q.stage(step,event,4,20,log,None)
        for change,msg,out in ((dict(exit=0),log,None),({},log,"c"*64),({},"error: other",None),
                               (dict(startNs=3),log,None),({},log+"\ntimeout",None),
                               (dict(endNs=10**12),log,None),(dict(peakKiB=10**12),log,None)):
            with self.assertRaises(ValueError):
                q.stage(step,dict(event,**change),4,10**12,msg,out)
        read=dict(name="read-Header",reason="",output="Header.lean")
        with self.assertRaises(ValueError):
            q.stage(read,dict(event,exit=0),4,20,"","c"*64,"a"*64)

    def test_static_leaf_reader(self):
        # Invented paths, bytes, clocks and messages. No executable callback or real support.
        d=q.design("scan","original",[])
        ctx=dict(case=dict(root="Prune",native={},graph={}),system=SYSTEM,pins={},files={})
        with tempfile.TemporaryDirectory(dir=HERE) as scratch, \
             patch.object(q.replay,"verify_support",return_value=None):
            folder=Path(scratch)
            arm=folder/d["label"]
            arm.mkdir()
            (arm/"objects").mkdir()
            for rel,t in q.payload(d,ctx["case"]).items():
                (arm/rel).write_bytes(t.encode())
            logs=prune_logs(d)
            for i,step in enumerate(q.specs(folder,d,ctx["case"],SYSTEM),1):
                stepname=step["name"]
                log=logs.get(stepname,"")
                (arm/(stepname+".log")).write_bytes(log.encode())
                if step["output"] and not step["reason"]:
                    Path(step["output"]).write_bytes(b"fixture")
                ev=dict(startNs=2*i,endNs=2*i+1,userUs=0,systemUs=0,peakKiB=1,exit=int(bool(step["reason"])))
                row=q.stage(step,ev,0,200,log,q.artifact(step))
                (arm/(stepname+".json")).write_bytes(q.cov.encode(row))
            got,_=q.detail(folder,d,ctx,1,200)
            self.assertEqual(got["surface"]["VC"][0]["generated"],16)
            target=arm/"objects"/"TrialScan.olean"
            target.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                q.detail(folder,d,ctx,1,200)
            target.write_bytes(b"fixture")
            (arm/"objects"/"Shadow.olean").write_bytes(b"fixture")
            with self.assertRaises(ValueError):
                q.detail(folder,d,ctx,1,200)

    def test_pair_binding(self):
        slots=q.row_slots(PLAN)
        stamps={}
        prefix={}
        for k,s in slots.items():
            stamps[k]=dict(ancestors=prefix.copy(),observation=q.key(s),
                           summary=dict(union=s["arm"]=="retained-union"))
            prefix[k]=q.key(s)
        with patch.object(q.cov,"policies",return_value=(None,PLAN,None)), \
             patch.object(q,"check",side_effect=lambda r,src,s,j,pin,before:before):
            got=q.combine(HERE,REV,slots,slots,"0"*64,stamps)
            self.assertEqual(prefix,got["roots"])
            stamps[next(iter(stamps))]["observation"]="b"*64
            with self.assertRaises(ValueError):
                q.combine(HERE,REV,slots,slots,"0"*64,stamps)


if __name__=="__main__":
    unittest.main()
