"""Synthetic role, input, observation and control checks. No child processes or seed draws."""
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


def deny(event,_):
    if event.startswith(("subprocess.","os.system","os.exec","os.spawn","os.fork","os.posix_spawn","socket.")):
        raise AssertionError(event)


if __name__ == "__main__":
    sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
V=Path.cwd()/"verification/deterministic"
sys.path[:0]=[str(HERE),str(V)]
import b1_modes as b
from b1_modes import protocol as p, refinement as r


def text_reports(profile,role):
    ns,targets=profile.REPORTS.get(role,("",[]))
    return "".join(f"'{ns}.{n}' depends on axioms: [propext]\n" for n in targets)


def synthetic(profile,point,modify=None):
    """Supply invented stdout and test artifacts to the normal receipt reader."""
    value=profile.EDGES[point]
    fake_dir=HERE if HERE!=V else None
    with TemporaryDirectory(dir=fake_dir) as tmp:
        folder=Path(tmp).resolve()
        anchor=dict(env=dict(LEAN_PATH="forbidden"),argv=[str(b.LAKE),"env","printenv","LEAN_PATH"])
        def acquire(step,out,err):
            label,argv,cwd=step["name"],step["argv"],Path(step["cwd"])
            rc,diag=0,""
            tag=label.removeprefix("000-")
            if label=="resolver":
                result=b.SEARCH+"\n"
            elif tag=="write":
                data={f:(cwd/f).read_bytes() for f in ["case.cpp",*profile.LOCAL]}
                stub=b.translated_prefix(profile,data)+'-- "case.cpp:" "d0" LValueToRValue .lvalue .prvalue nonThrowing :=\n'
                (cwd/"Program.lean").write_text(stub)
                result=b.ACK
            elif tag=="read":
                result=b.ACK
            elif tag in ("stale-source","stale-header","changed-declaration"):
                rc,diag,result=1,b.STALE,""
            elif tag in profile.ORDER:
                Path(argv[-2]).write_text("synthetic object for "+tag)
                result=text_reports(profile,tag)
            elif profile is p:
                chosen,visible=p.monitor(value)
                if tag.startswith("schedule-"):
                    index=int(tag.split("-")[1])
                    assert argv[-1]==chosen[index][0]
                    result=chosen[index][1]+"\n"
                elif tag=="all":
                    result="complete\n"+"\n".join(reversed(visible))+"\n"
                else:
                    assert tag=="native" and argv[-2:]==["-pthread",p.RUNTIME]
                    replies=p.oracle(value)["allowed"]
                    result="".join(str(replies[i%len(replies)])+"\n" for i in range(4))
            else:
                z,=profile.oracle(value)["allowed"]
                result={"fixed":f"ok {z}\n","all":f"complete\nok {z}\n","native":f"{z}\n"*4}[tag]
            if modify is not None:
                result=modify(tag,result)
            out.write(result.encode())
            err.write(diag.encode())
            return dict(exit=rc,userUs=1,systemUs=1,peakKiB=128)
        with patch.object(b,"coordinates",return_value=[("edge-"+str(point),value)]):
            writer=b.Trace(folder,anchor,1,invoke=acquire,clock=iter(range(2,1000)).__next__)
            made=b.generate(writer,profile,"boundaries",None)
            files=writer.finish()
            (folder/"receipt.json").write_text("{}")
            reader=b.Trace(folder,anchor,1,record={"events":writer.events})
            seen=b.generate(reader,profile,"boundaries",None)
            b.same(made,seen,"regenerated report")
            b.same(files,reader.finish(),"reconstructed files")
        return made[0],{step["name"].removeprefix("000-"):step for step in writer.events}


class Modes(unittest.TestCase):
    def test_properties(self):
        data=json.loads((V/"matrix/plan.json").read_text())
        table=b.catalog(data)
        self.assertEqual(list(b.PROFILES),[n for n,row in table.items() if row["registration"]])
        self.assertEqual(len(set(b.keys(r.MODE)+b.keys(p.MODE))),10)
        self.assertEqual(set(b.PARTS),{"boundaries","fixed","fresh","fixed-check","fresh-check"})
        self.assertEqual(len({pr.SEED for pr in b.PROFILES.values()}),len(b.PROFILES))
        for m in (p,r):
            self.assertIs(b.PROFILES[m.MODE],m)
            self.assertTrue(set(m.FILES)<=set(b.inputs()))
            self.assertEqual(m.ORDER["Witness"],["Program"] if m is r else ["Program","FifoContract","FifoOpen"])
            self.assertNotIn("Witness",m.ORDER["Link"])
            self.assertEqual(set(m.ORDER),set(b.replay.TARGETS[m.FAMILY].split()))
            core=set()
            for v in m.EDGES:
                case,src,roles=m.generate(v)
                self.assertNotIn(src,core)
                core.add(src)
                self.assertEqual([case["shape"],case["n"],case["k"]],list(v))
                self.assertEqual(list(roles),list(m.ORDER)[1:])
                for role,text in roles.items():
                    local=set(re.findall(r"^import (\S+)$",text,re.M))
                    self.assertFalse(local-set(m.SDK)-set(m.ORDER[role])-{"Lean"})
                    b.reports(m,role,text,text_reports(m,role))
                self.assertTrue(set(m.CHECKS[3:])<={name for ns,names in m.REPORTS.values() for name in names})
                self.assertNotIn("Witness",roles["Link"])
                self.assertNotIn("import Link",roles["Witness"])
                self.assertNotIn("caller",roles["Witness"])
            for bad in [(0,-1,1),(False,1,1),(1,2,8),(123,1,3),(1,1,True)]:
                with self.assertRaises(ValueError):
                    m.generate(bad)

    def test_unique(self):
        for s in r.SHAPES:
            for x in (0,1,40,240):
                for k in range(8):
                    sample=r.oracle((s,x,k))
                    self.assertEqual(sample["allowed"],[x+k])
                    self.assertEqual(sample,r.library().campaign.Case(r.FAMILY,s,x,k).spec())
        row,steps=synthetic(r,2)
        self.assertEqual(row["spec"]["inputs"],[30,30,30])
        self.assertEqual(row["spec"]["inventory"][-2:],[["release",2],["release",1]])
        self.assertEqual(row["observations"]["complete"],[30])
        self.assertIn("stale-header",steps)
        self.assertNotIn("stale-selector",steps)
        self.assertNotIn("/Link",steps["Open"]["env"]["LEAN_PATH"])
        self.assertEqual(steps["all"]["argv"][3],str(r.NODES))
        rules=r.generate(r.EDGES[2])[2]
        self.assertIn("readRule raw.get",rules["Link"])
        self.assertIn("transferRule raw.assign,selfRule raw.self",rules["Link"])
        self.assertIn("Operation.Checked.synthesize",rules["Checks"])
        self.assertIn("term.appArg!",rules["Checks"])

    def test_fifo(self):
        points=[(x,y,n) for x in range(84) for y in (0,1,2,4,19,20,41,83) for n in (1,2,3)]
        p.diversity(points)
        for v in points:
            spec=p.oracle(v)
            self.assertEqual(spec["allowed"],p.library().campaign.Case(p.FAMILY,*v).spec()["allowed"])
        p.shrink([(3,0,3),(83,80,2)])
        for broken in [[],[(2,0,2)],[(3,0,3),(83,81,1)],[(3,0,3),p.SHRINK]]:
            with self.assertRaises(ValueError):
                p.shrink(broken)
        with self.assertRaises(ValueError):
            p.diversity([(0,1,1)]*84)
        row,steps=synthetic(p,2)
        self.assertEqual(row["spec"]["allowed"],[0,1])
        self.assertEqual(row["observations"]["native"],[0,1,0,1])
        self.assertEqual(len(row["observations"]["complete"]),10)
        self.assertEqual([s["picks"] for s in row["observations"]["fixed"]],["01111000","01000111"])
        self.assertEqual(steps["schedule-1"]["argv"][-1],"01000111")
        self.assertNotIn("/Link",steps["all"]["env"]["LEAN_PATH"])
        self.assertIn("/Witness",steps["all"]["env"]["LEAN_PATH"])
        self.assertEqual(steps["write"]["argv"][-len(p.FLAGS)-1:-1],list(p.FLAGS))
        self.assertNotIn("import Theseus.Library.Concurrent.FifoRun",p.runner())
        self.assertIn("Scheduler.run program c .all",p.runner())
        self.assertIn("import Witness",p.runner())
        row,steps=synthetic(p,5)
        self.assertEqual(row["spec"]["allowed"],[0,1,2,3])
        self.assertEqual(row["spec"]["slots"],9)
        self.assertIsNone(row["observations"]["complete"])
        self.assertNotIn("all",steps)
        self.assertEqual(len([k for k in steps if k.startswith("schedule-")]),4)
        roles=p.generate(p.EDGES[0])[2]
        self.assertIn("Protocol.Plan",roles["FifoUse"])
        self.assertIn("plan.all path",roles["Link"])
        self.assertIn("Protocol.prefixLaw",roles["Audit"])
        self.assertIn("(.popped false 123) 123 false",roles["Audit"])

    def test_bad_outputs(self):
        for v in ["0\n"*3,"0\n"*5,"2\n"*4,"00\n"*4,"1 \n"*4]:
            with self.assertRaises(ValueError):
                p.read_native(v,[0,1])
        for t,field,corrupt in [
                (p,"schedule-1",lambda s:s.replace(":123",":124",1)),
                (p,"all",lambda s:s+s.splitlines()[1]+"\n"),
                (p,"native",lambda _:"3\n"*4),
                (p,"FifoUse",lambda s:s.replace("propext","unauthorized",1)),
                (p,"Audit",lambda s:"\n".join(s.splitlines()[1:])+"\n"),
                (r,"Checks",lambda s:s+s),
                (r,"Link",lambda s:s.replace("Campaign.readRule","Campaign.other")),
                (r,"all",lambda s:s.replace("complete","unknown"))]:
            with self.subTest(field=field),self.assertRaises(ValueError):
                synthetic(t,2,lambda k,x:corrupt(x) if k==field else x)


if __name__=="__main__":
    unittest.main()
