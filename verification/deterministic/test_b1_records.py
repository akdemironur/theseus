"""Process-free comparisons. Only the matrix and pinned source texts are public inputs."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
from tempfile import TemporaryDirectory
import json
import re
import sys
import unittest


def deny(event,_):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(deny)
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_records as r
import b1_record_map as ma
import b1_record_reuse as ru
b=r.b
SYSTEM=dict(roots=["/synthetic/lib"],tools={n:dict(path="/synthetic/bin/"+n)
            for n in ("lean","checker","importer","lake","clang")})


class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.matrix=json.loads((b.ROOT/b.BASE/"matrix/plan.json").read_text())
        cls.examples={}
        cls.slots={}
        for adapter in [ma.assign,ru.assign]:
            cls.slots[adapter]=adapter.base_slots(cls.matrix)
            deps=adapter.support()
            for s in cls.slots[adapter].values():
                cls.examples[s["case"],s["arm"]]=adapter.recipe(HERE,s,deps)

    def test_routes(self):
        outputs=set()
        for controller,slots in self.slots.items():
            def plan(rows,table=None):
                return controller.proposals(HERE,dict(commit="c"*40),rows,table,self.matrix,SYSTEM)
            jobs,missing=plan(slots)
            self.assertEqual(len(jobs),4)
            self.assertFalse(missing)
            outputs.update(j["output"] for j in jobs.values())
            routes={k:dict(command=b.key(j),ordinal=0,output=j["output"],wave=i)
                    for i,(k,j) in enumerate(jobs.items(),1)}
            self.assertEqual(plan(slots,routes)[0],jobs)
            x,y,*_=jobs
            for field in ["wave","command","output","ordinal"]:
                bad=deepcopy(routes)
                bad[y][field]=1 if field=="ordinal" else routes[x][field]
                with self.assertRaises(ValueError):
                    plan(slots,bad)
            for field in ["case","cohort","arm","replay","controls"]:
                bad=deepcopy(slots)
                bad[y][field]=None
                with self.assertRaises(ValueError):
                    plan(bad)
            with self.assertRaises(ValueError):
                plan(dict(reversed(slots.items())))
        self.assertEqual(len(outputs),8)

    def test_cases(self):
        for (site,arm),(texts,case,files) in self.examples.items():
            shared=arm=="shared"
            graph=case["graph"]
            self.assertEqual(r.D in graph,shared)
            self.assertFalse(set(graph) & {"ReuseCount","ReuseReset","Shared","Direct","ReuseChecks"})
            self.assertEqual(list(texts),[m for m in case["order"] if m in texts])
            self.assertIn(r.SELF,files)
            self.assertIn(r.EDIT+"Shared.lean",files)
            self.assertEqual("EditB" in graph,site.startswith("edit"))
            self.assertIn("checkPass env",texts[r.AUDIT])
            self.assertIn("checkParts env",texts[r.AUDIT])
            if site.startswith("api"):
                self.assertIn("Transported.",texts[r.MEASURE])
                self.assertIn("checked.link",texts[r.MEASURE])
                self.assertEqual(".binding," in texts[r.MEASURE],shared)
                self.assertIn("change 2 = 1",texts[r.NEG])
                self.assertEqual("changedDestructor" in texts[r.NEG],site=="api-b")
                self.assertIn("source"+site[-1].upper(),texts[r.SOURCE])
            else:
                self.assertIn("old.use current",texts[r.MEASURE])
                self.assertIn("wrong match supplier",texts[r.AUDIT])
                self.assertIn("¬ Plan.Matches changed",texts[r.NEG])
                self.assertIn("plan.resolve changed ≠",texts[r.NEG])
                self.assertIn("negativeLookup",texts[r.AUDIT])
                self.assertEqual(".matches" in texts[r.MEASURE],shared)
                self.assertIn("changed parent judgment",texts[r.AUDIT])
                self.assertIn("dropSaved" if site=="edit-b" else "c.assign",texts[r.MEASURE])
            if site=="edit-b":
                api=self.examples["api-b",arm][0]
                self.assertEqual(texts[r.SOURCE],api[r.SOURCE])
                self.assertEqual(texts[r.PEER],api[r.MEASURE])
                self.assertEqual(texts[r.MEASURE].count("ReadRole.sourceB.refresh"),2 if shared else 0)
                self.assertEqual("destructor mismatch" in texts[r.AUDIT],shared)
            other=self.examples[site,"specialized" if shared else "shared"][0]
            def goal(text):
                stem="mapped" if site.startswith("api") else "currentParent"
                return text.split("theorem "+stem,1)[1].split(":=",1)[0]
            self.assertEqual(goal(texts[r.MEASURE]),goal(other[r.MEASURE]))
            self.assertNotEqual(texts[r.MEASURE],other[r.MEASURE])

    def test_reject_leaked_support(self):
        slot=next(iter(self.slots[ma.assign].values()))
        original=ma.assign.body(slot["case"],slot["arm"])
        bad=dict(original)
        bad[r.MEASURE]="import "+r.D+"\n"+bad[r.MEASURE]
        with patch.object(ma.assign,"body",return_value=bad),self.assertRaisesRegex(ValueError,"ablation"):
            ma.assign.design(HERE,slot,ma.assign.support())

    def test_clocks_and_costs(self):
        for adapter,slots in self.slots.items():
            for slot in slots.values():
                site=slot["case"]
                texts,case,files=self.examples[site,slot["arm"]]
                steps=list(adapter.steps(HERE,dict(case=case,system=SYSTEM,limits=adapter.LIMITS)))
                self.assertEqual(steps[-3]["argv"][2:],case["order"])
                self.assertEqual([s["name"] for s in steps[-2:]],["fresh","fresh-input"])
                self.assertEqual([s["argv"][-1] for s in steps[-2:]],[r.AUDIT,r.MEASURE])
                self.assertEqual([s["name"] for s in steps if s["cwd"]!=str(b.ROOT)],
                    ["write-EditA","read-EditA","write-EditB","read-EditB"] if site.startswith("edit") else [])
                self.assertTrue(all(s["cwd"] in (str(b.ROOT),str(HERE/"edited")) for s in steps))
                raw=dict(wholeFiles={f:1 for f in files if Path(f).suffix in (".lean",".cpp",".hpp",".py")},
                         translated={m:2 for m in case["native"]},generatedBytes={m:3 for m in texts},
                         generated={m:b.n.lex(x,".lean") for m,x in texts.items()})
                bill=adapter.prices(case,slot,texts,raw)
                self.assertEqual(sum(bill["tokens"].values()),bill["allTokens"])
                self.assertEqual(sum(bill["withinApplication"].values()),raw["generated"][r.MEASURE])
                if site.startswith("edit"):
                    self.assertEqual(len(bill["byStage"]["changedInputs"]),2)
                raw["generated"][r.MEASURE]+=1
                with self.assertRaises(ValueError):
                    adapter.prices(case,slot,texts,raw)

    def test_reports(self):
        for adapter,slots in self.slots.items():
            for s in slots.values():
                args=s["case"],s["arm"]
                texts,case,_=self.examples[args]
                log={m:"" for m in case["order"]}
                for m,src in texts.items():
                    log[m]="".join(f"'{n}' depends on axioms: [propext]\n" for n in
                          re.findall(r"^#print axioms (\S+)$",src,re.M))
                checks,types,_=adapter.evidence(*args)
                log[r.AUDIT]="\n".join(r.l.expectations(*args,checks,types))+"\n"
                self.assertTrue(adapter.reports(case,s,texts,log)["review"])
                for name,value in [(r.MEASURE,""),(r.AUDIT,""),(r.MEASURE,log[r.MEASURE].replace("propext","extra")),
                                   (r.AUDIT,log[r.AUDIT]+"duplicate\n")]:
                    with self.assertRaises(ValueError):
                        adapter.reports(case,s,texts,{**log,name:value})

    def test_native_receipts_share_source_labels(self):
        replay=b.replay
        native=self.examples["edit-a","shared"][1]["native"]
        origins=ru.overlay()[1]
        case=dict(root="Probe",graph={},native={m:native[m] for m in ("A","EditA","B","EditB")})
        ctx=dict(system=SYSTEM,files=r.PINS,limits=dict(fresh=False))
        with TemporaryDirectory() as td:
            root=Path(td)
            (root/"objects").mkdir()
            (root/"translations").mkdir()
            replay.publish(root/"environment.json",replay.environments(root,case,SYSTEM,False))
            commands=[]
            for m,unit in case["native"].items():
                path=root/"translations"/(m+".lean")
                stamps=origins.get(m,r.PINS)
                header="".join(f"-- {f} SHA256 {stamps[f]}\n" for f in unit["files"])
                name=unit["definition"]
                path.write_text(header+f"def {name} : Theseus.Program :=\ndef {name}_declarations :\n")
                for mode in ("write-","read-"):
                    tag=mode+m
                    commands.append((tag,[tag],str(path)))
                    log=root/(tag+".log")
                    log.write_text(f"Checked {unit['files'][0]} as {name} in {path}\n")
                    stamp=replay.digest(path)
                    replay.publish(root/(tag+".json"),dict(command=[tag],status=0,log=log.name,
                        log_sha256=replay.digest(log),wall_s=1,peak_kib=1,after=stamp,
                        before=stamp if mode=="read-" else None))
            with patch.object(replay,"commands",return_value=commands):
                self.assertEqual(len(replay.verify(root,case,ctx,native_origins=origins)["stages"]),8)
                with self.assertRaisesRegex(ValueError,"native include order"):
                    replay.verify(root,case,ctx)
                for m,stamps in origins.items():
                    with self.assertRaisesRegex(ValueError,"native include order"):
                        replay.verify(root,case,ctx,native_origins={**origins,m[-1]:stamps})
                    with self.assertRaisesRegex(ValueError,"per-module native sources"):
                        replay.verify(root,case,ctx,native_origins={**origins,m:{}})

    def test_isolated_material(self):
        # Temporary synthetic copies only. No translation is launched.
        data,origins=ru.overlay()
        self.assertEqual(origins["EditA"]["examples/deterministic/count.hpp"],
                         "67b4670bf5a9a359443bd72ef1b03e85f8fe93fd77dbb70826c568bd406c2c0d")
        self.assertEqual(origins["EditB"]["examples/deterministic/b/owner.hpp"],
                         "a16db175731ce206bfa9f9ed322c7d6abbb15b0c7e56cbd4afbf52c4c5a5fcaf")
        ctx=dict(case=self.examples["edit-a","shared"][1])
        with TemporaryDirectory() as td:
            folder=Path(td)
            self.assertEqual(ru.assign.material(folder,ctx,True),origins)
            self.assertEqual(ru.assign.material(folder,ctx,False),origins)
            bad=deepcopy(ctx)
            bad["case"]["native"]["EditA"]["files"].reverse()
            with self.assertRaises(ValueError):
                ru.assign.material(folder,bad,False)
            for module,stamps in origins.items():
                unit=ctx["case"]["native"][module]
                p=folder/"mock.lean"
                header="".join(f"-- {f} SHA256 {h}\n" for f,h in stamps.items())
                p.write_text(header+f"def {unit['definition']} : Theseus.Program :=\ndef {unit['definition']}_declarations :\n")
                b.replay.verify_native(unit,p,stamps)
                with self.assertRaises(ValueError):
                    b.replay.verify_native(unit,p,r.PINS)
                for rel,h in stamps.items():
                    if r.PINS[rel]==h:
                        continue
                    copy=folder/"edited"/rel
                    copy.write_bytes((b.ROOT/rel).read_bytes())
                    with self.assertRaises(ValueError):
                        ru.assign.material(folder,ctx,False)
                    copy.write_bytes(data[rel])
            (folder/"edited"/"shadow.hpp").write_text("")
            with self.assertRaises(ValueError):
                ru.assign.material(folder,ctx,False)


if __name__=="__main__":
    unittest.main()
