"""Synthetic fixtures only. No predecessor scripts, commands or project state."""
from copy import deepcopy
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

def no_process(event, args):
    if event.startswith(("subprocess.", "os.fork", "os.exec", "os.spawn", "os.posix_spawn", "os.system", "socket.")):
        raise AssertionError(event)


if __name__ == "__main__":
    sys.addaudithook(no_process)
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_tables as t


def put(path,obj):
    path.write_text(t.pretty(obj))


class Test(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.meter = SimpleNamespace(WORD=re.compile(r"\w+"),strip_comments=lambda s,_:s)

    def test_arms(self):
        rows = [{"id":str(i%21),"target":i,"sources":"S","shape":"sh","eligible":True,"attempt":0,
                 "class":"specifications","automatic":i!=25,"wall_s":1.5,"outcome":"complete proof",
                 "failure":None,"pass":phase} for i in range(27) for phase in ("fresh","repeat")]
        arms = {a:dict(rows=deepcopy(rows)) for a in t.ARMS}
        metrics = dict.fromkeys(["spans","replacement"],dict(matched=dict(tasks=sorted({r["id"] for r in rows}),family={})))
        samples = dict.fromkeys(t.CAMPAIGNS,dict(planned=1,sources=1,shapes=1,
                      totals=dict(automatic_clients=0,native=1),assisted_clients=1))
        text,n = t.comparison(arms,metrics,samples)
        self.assertEqual(n,21)
        self.assertIn("| 4 | 2 | no |",text)
        for col,val in [("target",9),("class",""),("eligible",1),("automatic",1),("pass","repeat"),
                        ("wall_s",False),("failure","audit"),("shape","other"),("sources","different")]:
            bad = deepcopy(arms)
            bad["legacy"]["rows"][0][col] = val
            with self.subTest(col=col),self.assertRaises(ValueError):
                t.paired(bad)
        duplicate = deepcopy(arms)
        for arm in duplicate.values():
            arm["rows"][2:4] = deepcopy(arm["rows"][:2])
        with self.assertRaisesRegex(ValueError, "denominator"):
            t.paired(duplicate)
        arms["legacy"]["rows"].pop()
        with self.assertRaises(ValueError):
            t.paired(arms)

    def trial(self,mode):
        folder = self.root/mode
        archive = folder/"archive"
        d = dict(groups={},proofs={})
        rows=[]
        for i in range(39):
            cid = f"case{i}"
            where = archive/"proofs"/cid
            where.mkdir(parents=True)
            group = d["groups"][cid] = {}
            for name,role in [("Call","client"),("Check","control")]:
                rel = f"{cid}/{name}.lean"
                file = where/(name+".lean")
                file.write_text(role+"\n")
                d["proofs"][rel]=dict(lines=1,tokens=1,sha256=t.digest(file))
                group[name]=dict(role=role,input="proofs/"+rel)
                status = ("matched control" if i else "blocked") if role=="control" else "pass"
                rows.append(dict(case=cid,module=name,status=status,role=role,complete_case=i!=0,wall_s=int(status!="blocked"),
                         automatic=bool(i and mode=="first" and role=="client"),peak_kib=None if status=="blocked" else 4))
        data = dict(round="v1-initial",mode=mode,planned=39,groups=78,records=rows,complete=38,automatic_bodies=0,
                    automatic_clients=38 if mode=="first" else 0,wall_s=77,outcomes={"matched control":38,"blocked":1,"pass":39})
        put(folder/"summary.json",data)
        put(folder/"inputs.json",{"attempt":d,"pass":mode})
        put(archive/"attempt.json",d)
        return folder,data

    def test_billing(self):
        a,data = self.trial("first")
        b,_ = self.trial("recheck")
        first = t.trial(a,1,"original","first",self.meter)
        retry = t.trial(b,1,"original","recheck",self.meter)
        self.assertEqual([first["open"],first["complete"],first["automatic"],retry["automatic"]],[39,38,38,0])
        with self.assertRaisesRegex(ValueError, "trial identity"):
            t.trial(b,1,"original","first",self.meter)
        controls = first["billing"]["control"]
        self.assertEqual([controls[k]["tokens"] for k in ("expanded","distinct")],[39,1])
        for i,k,v in [(0,"automatic",True),(1,"complete_case",True),(3,"role","client"),(5,"module","Call"),
                      (3,"wall_s",False),(0,"case","ghost"),(0,"peak_kib",-1)]:
            bad = deepcopy(data)
            bad["records"][i][k] = v
            put(a/"summary.json",bad)
            with self.subTest(k=k),self.assertRaises(ValueError):
                t.trial(a,1,"original","first",self.meter)
        put(a/"summary.json",data)
        (a/"archive/proofs/case0/Check.lean").write_text("changed\n")
        with self.assertRaises(ValueError):
            t.trial(a,1,"original","first",self.meter)

    def test_link(self):
        item = dict(stage=t.LAST,review="review",startNs=1,endNs=4)
        path = self.root/"receipt.json"
        put(path,item)
        stamp = dict(item,observation=t.digest(path),status="checked-observations",acceptance=False,newBodyCredits=0)
        scope = dict(stage=t.LAST,review="review")
        self.assertEqual(t.anchor(self.root,stamp,scope,4),stamp["observation"])
        for change in [dict(stage="other"),dict(endNs=5),dict(acceptance=True),dict(review="other"),dict(status="submitted")]:
            with self.assertRaises(ValueError):
                t.anchor(self.root,{**stamp,**change},scope,4)
        put(path,dict(item,startNs=3))
        with self.assertRaises(ValueError):
            t.anchor(self.root,stamp,scope,4)

    def test_controls(self):
        a = {"a":1}
        logs = ["","!! .lake/\n","..\n"+"-"*70+"\nRan 2 tests in 0.001s\n\nOK\n",t.CONTROL,t.pretty(a)]
        t.messages(logs,a)
        for i,v in enumerate(["warning"," M file\n","OK",t.CONTROL*2,t.pretty({"a":True})]):
            with self.assertRaises(ValueError):
                t.messages(logs[:i]+[v]+logs[i+1:],a)

    @patch.object(t.p,"steps",return_value=[dict(env={})])
    @patch.object(t,"require_inputs",return_value=dict(build="x",canonical="y",previous={}))
    @patch.object(t,"products",return_value=({n:n.encode() for n in t.PRODUCTS},dict(tasks=21)))
    def test_envelope(self,*_):
        job = dict(keys=t.KEYS)
        src = dict(commit="a",tree="b")
        out = t.r.out(self.root,t.NAME)
        (out/"tmp").mkdir(parents=True)
        steps = t.recipe(self.root)
        self.assertEqual(len(steps),5)
        self.assertEqual(steps[0]["argv"],["git","diff","--check",t.CANONICAL,"HEAD"])
        self.assertEqual(steps[3]["argv"][-1],str(self.root/"legacy-inputs/launch"))
        rows=[]
        for i,step in enumerate(steps):
            (out/f"regressions-{i}").mkdir()
            (out/step["log"]).write_text("")
            rows.append(dict(**step,startNs=i+1,endNs=i+2,peakKiB=10,userUs=0,systemUs=0,exit=0,sha256=t.sha(b"")))
        put(out/"commands.json",rows)
        args = (self.root,src,job,"review")
        for name,raw in t.render(*args,{},1,7).items():
            (out/name).write_bytes(raw)
        put(out/"receipt.json",t.supervisor(*args,{},1,8))
        before = dict(command=t.key(job),startNs=1,endNs=8,exit=0,sha256=t.digest(out/"receipt.json"))
        result = t.check(*args,before,{})
        self.assertIs(result["acceptance"],False)
        for change in [{"exit":1},{"argv":steps[2]["argv"]},{"startNs":1},{"peakKiB":0}]:
            put(out/"commands.json",rows[:3]+[{**rows[3],**change}]+rows[4:])
            with self.assertRaises(ValueError):
                t.check(*args,before,{})
        put(out/"commands.json",rows)
        (out/t.PRODUCTS[0]).write_text("wrong")
        with self.assertRaises(ValueError):
            t.check(*args,before,{})


if __name__=="__main__":
    unittest.main()
