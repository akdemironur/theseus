"""Public spatial projections and invented diagnostics only. No child processes."""
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import unittest


def forbid(event, _):
    if event in {"subprocess.Popen","os.system","os.fork","os.exec","os.posix_spawn","socket.connect"}:
        raise AssertionError(event)


sys.addaudithook(forbid)
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import b1_match as a

FAKE = dict(roots=["/synthetic/lib"],tools={k:dict(path="/synthetic/bin/"+k)
            for k in ("lean","checker","importer","lake","clang")})


def packet(root, origins, back, laws=(), wands=0, prior=0):
    parts = [dict(origin=root+("" if root.endswith("/") else ".")+p,path=[]) for p in origins.split()]
    parts[0]["path"] = list(map(int,origins.split()[0].split(".")[1:]))
    if root==a.occurrence(a.BAD+".exactRemainder"):
        parts[1]["path"]=[1]
    recipe = parts.pop()
    for i,left in enumerate(reversed(parts)):
        if i<wands:
            recipe = dict(consume=left,restore=recipe)
        else:
            recipe = dict(both=[left,recipe])
    for n in laws:
        recipe = dict(extract=a.NEUTRAL+"focus",input=recipe,constants=[n])
    tried = len(origins.split())+len(laws)
    return dict(version=1,root=root,recipe=recipe,backtrack=back,limit=256,skipped=[],
                remaining="frame",tried=tried,total=prior+tried)


def rows(site, arm):
    laws,write = a.RECIPES[site]
    search = arm!="scan"
    back = arm=="bounded"
    if site in a.GUARDS:
        name = a.GUARDS[site]
        pop = name=="GuardPop"
        return [packet(a.occurrence(name+".extract"),"0.0 0.1" if pop else "0.0",back,laws),
                packet(a.occurrence(name+".restore"),"0.0.0 0.0.1 0.1.0 0.1.1" if pop else "0.0 0.1.0 0.1.1",
                       back,wands=2 if pop else 1)] if search else []
    bound = site=="borrow"
    out = [[dict(theorem=laws[0],type="loan",direction="forward",cost=1,rigid=[],
                 recover=list(range(6 if bound else 3)),conditions=[6] if bound else [])]]
    if not search:
        return out
    pre = packet(a.occurrence(a.NS+"."+write,"0"),"0.1.1",back,laws[:1])
    post = packet(a.occurrence(a.NS+"."+write,"1"),"0.0.0 0.0.1 0.1.0 0.1.1.0 0.1.1.1",
                  back,wands=1,prior=pre["total"])
    out += [packet(a.occurrence(a.NS+".extract"),"0.1.1",back,laws[:1]),
            dict(version=1,extract=pre,restore=post)]
    if bound:
        out += [packet(a.occurrence(a.NS+".restoreRange"),"0.0 0.1.0 0.1.1",back,laws[1:2]),
                packet(a.occurrence(a.NS+".lendRange"),"0.0 0.1 1.0.5",back,laws[2:])]
    return out


def probe(arm):
    cycle = packet(a.occurrence(a.BAD+".reuseAfterFailedAlternatives"),"0.0 0.1",True)
    cycle["skipped"]=["cycle localResource"]
    if arm=="scan":
        return [cycle]
    return [packet(a.occurrence(a.BAD+".exactRemainder"),"0.1.0 0.1.1",arm=="bounded"),cycle]


def logs(texts, site, arm):
    result = {}
    for mod,src in texts.items():
        if mod==a.AUDIT:
            lines = [f"{k} uses {v} {n} times" for k,v,n in a.references(site)]
            lines.append("checked spatial "+site+" "+arm)
        else:
            namespace = a.BAD if mod==a.CTRL else a.GUARDS.get(site,a.NS)
            data = rows(site,arm) if mod==a.INPUT else probe(arm) if mod==a.CTRL else []
            lines = [json.dumps(r,sort_keys=True,separators=(",",":")) for r in data]
            lines += [f"'{namespace}.{x}' depends on axioms: [propext]" for x in
                      re.findall(r"^#print axioms (\S+)$",src,re.M)]
        result[mod] = "\n".join(lines)+"\n"
    return result


class Spatial(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reader=a.assign
        cls.matrix=json.loads((a.ROOT/a.b.BASE/"matrix/plan.json").read_text())
        cls.slots=cls.reader.base_slots(cls.matrix)
        cls.support=cls.reader.support()
        cls.projections={(s["case"],s["arm"]):cls.reader.recipe(HERE,s,cls.support)
                         for s in cls.slots.values()}

    def propose(self, slots=None, routes=None):
        return self.reader.proposals(HERE,{"commit":"a"*40},slots or self.slots,routes,self.matrix,FAKE)

    def test_serial(self):
        jobs,missing = self.propose()
        self.assertEqual(list(jobs),list(self.slots))
        self.assertEqual(len(set(j["output"] for j in jobs.values())),12)
        self.assertFalse(missing)
        routes = {k:dict(command=a.b.key(j),output=j["output"],wave=w,ordinal=0)
                  for w,(k,j) in enumerate(jobs.items(),1)}
        self.assertEqual(self.propose(routes=routes)[0],jobs)
        k,h = list(jobs)[:2]
        for f in ("command","output","wave","ordinal"):
            wrong = deepcopy(routes)
            wrong[h][f] = 1 if f=="ordinal" else wrong[k][f]
            with self.assertRaises(ValueError):
                self.propose(routes=wrong)
        for f in ("replay","controls"):
            wrong = deepcopy(self.slots)
            wrong[h][f].pop()
            with self.assertRaises(ValueError):
                self.propose(wrong)
        with self.assertRaises(ValueError):
            self.propose(dict(reversed(self.slots.items())))
        promo = dict(self.slots,extra=dict(self.slots[k],protocol="paired"))
        self.assertIn("extra",self.propose(promo)[1])

    def test_inputs(self):
        allfiles = self.reader.sources(list(self.slots.values()))
        self.assertEqual(allfiles, sorted({p for _,_,paths in self.projections.values() for p in paths}))
        self.assertTrue(set(a.PINS)<=set(allfiles))
        for p in (a.STORE,a.GUARD+"Witness.lean",a.PLAN):
            with patch.dict(a.PINS,{p:"0"*64}), self.assertRaises(ValueError):
                self.reader.sources(list(self.slots.values()))

    def test_anchor_and_replay(self):
        for k,job in self.propose()[0].items():
            slot = self.slots[k]
            site,arm = slot["case"],slot["arm"]
            folder = HERE/job["output"]
            texts,case,files = self.reader.recipe(folder,slot,self.support)
            steps=list(self.reader.steps(folder,dict(case=case,system=FAKE,limits=self.reader.LIMITS)))
            by={r["name"]:r for r in steps}
            self.assertEqual(len(steps),len(by))
            anchor=by["compile-"+a.INPUT]
            self.assertEqual([anchor[x] for x in ("argv","env")],[job["argv"],job["env"]])
            self.assertEqual(by["replay"]["argv"][2:],case["order"])
            for tag,m in (("fresh",a.AUDIT),("fresh-input",a.INPUT)):
                self.assertEqual(by[tag]["argv"][1:],["--fresh","-v",m])
            if site in a.GUARDS:
                name,definition,source,header,_=a.UNITS[a.GUARDS[site]]
                self.assertTrue({source,header}<=set(files))
                self.assertEqual(by["write-"+name]["argv"],by["read-"+name]["argv"]+["--write"])
                self.assertEqual(by["read-"+name]["argv"][4:],
                                 ["--name",definition,"--link",header,"--include",".","--declarations"])
                self.assertEqual(case["graph"][name]["imports"],["Theseus.Declarations"])
            else:
                self.assertFalse(any(t.startswith("write-") for t in by))

    def test_same_judgments(self):
        for site in a.RECIPES:
            seen = set()
            for arm in a.METHOD:
                texts,case,_ = self.projections[site,arm]
                actual = texts[a.INPUT]
                if site not in a.GUARDS:
                    original = a.checked(a.STORE)
                    for t in ([a.RECIPES[site][1]]+(["restoreRange","lendRange"] if site=="borrow" else [])):
                        self.assertEqual(a.sig(actual,t),a.sig(original,t))
                    actual = actual.replace(a.WRITE[arm],"WRITE")
                else:
                    self.assertIn("Take.rule",actual)
                    self.assertIn("routed ⟨extract,restore⟩ owners",actual)
                    self.assertIn("complete.verified",texts["SpatialLink"])
                    self.assertNotIn("manualLink",texts["SpatialLink"])
                    self.assertIn("initial_sound fixed",texts["SpatialWitness"])
                    self.assertIn("verified.only",texts["SpatialResult"])
                    self.assertIn("cases Outcome.normal.inj",texts["SpatialResult"])
                    self.assertIn("rejectCharged" if site=="owner-gate" else "Indexed.stale",texts["SpatialGuard"])
                self.assertIn(a.METHOD[arm],actual)
                retain = a.theorem(texts[a.CTRL],"retain")
                self.assertEqual(retain.count("fail_if_success"),3)
                self.assertEqual(retain.count(a.METHOD[arm]),4)
                self.assertIn("Take.first",texts[a.AUDIT])
                seen.add(actual.replace(a.METHOD[arm],"MATCH"))
            self.assertEqual(len(seen),1)

    def test_no_implementation_or_sibling(self):
        for site in a.GUARDS:
            originals,case,_ = self.projections[site,"scan"]
            for victim,wrong in [(a.INPUT,"SpatialLink"),(a.INPUT,"SpatialWitness"),
                                 ("SpatialWitness",a.INPUT),("SpatialLink","SpatialGuard")]:
                bad = deepcopy(case)
                bad["graph"][victim]["imports"].append(wrong)
                with self.assertRaises(ValueError):
                    a.boundaries(site,bad,originals)
            bad=deepcopy(case)
            next(iter(bad["native"].values()))["files"][0]="case.cpp"
            with self.assertRaises(ValueError):
                a.boundaries(site,bad,originals)

    def test_invented_observations(self):
        for slot in self.slots.values():
            site,arm = slot["case"],slot["arm"]
            texts,case,_ = self.projections[site,arm]
            data=logs(texts,site,arm)
            obs=self.reader.reports(case,slot,texts,data)
            self.assertIs(obs["attempts"] is None,arm=="scan")
            self.assertTrue(obs["controls"])
            for m in texts:
                bad = dict(data)
                bad[m] += bad[m].splitlines()[0]+"\n"
                with self.assertRaises(ValueError):
                    self.reader.reports(case,slot,texts,bad)

    def test_trace_mutations(self):
        site,arm = "borrow","bounded"
        accepted = rows(site,arm)
        price = a.traces(site,arm,accepted)
        self.assertEqual(price,sum(t["tried"] if "tried" in t else t["restore"]["total"] for t in accepted[1:]))
        for change in [
                lambda r:r[0][0].update(direction="reverse"),lambda r:r[0][0].update(conditions=[]),
                lambda r:r[1].update(backtrack=False),lambda r:r[1].update(limit=1),
                lambda r:r[1]["recipe"]["input"].update(path=[0]),
                lambda r:r[2]["restore"].update(total=r[2]["restore"]["tried"]),
                lambda r:r[2]["extract"].update(root=r[1]["root"]),
                lambda r:r[3]["recipe"].update(constants=[a.SLICE+"split"]),
                lambda r:r[4]["recipe"]["input"]["both"][0].update(origin=r[4]["root"]+"0.1"),
                lambda r:r.append(r[1]), lambda r:r.pop()]:
            bad=deepcopy(accepted)
            change(bad)
            with self.assertRaises(ValueError):
                a.traces(site,arm,bad)
        with self.assertRaises(ValueError):
            a.parse('{"version":1,"version":2}',[])
        with self.assertRaises(ValueError):
            a.parse("'x' depends on axioms: [foreign]",["x"])

    def test_distinct_occurrences_and_cycle(self):
        repeated,cycle=probe("bounded")
        with self.assertRaises(ValueError):
            a.probes("bounded",[repeated,dict(cycle,skipped=[])])
        stale = deepcopy(repeated)
        stale["recipe"]["both"][1]["path"] = [1,1]
        with self.assertRaises(ValueError):
            a.probes("bounded",[stale,cycle])
        repeated["recipe"]["both"][0] = repeated["recipe"]["both"][1]
        with self.assertRaises(ValueError):
            a.probes("bounded",[repeated,cycle])

    def test_partition(self):
        # A fabricated support cost is sufficient for the partition identities.
        path,groups=a.planner_costs()
        self.assertEqual({t[2] for t in groups},{"fuel","index","output-modes","recipes",
                                                "law-directions","store-bridge"})
        for slot in self.slots.values():
            site,arm=slot["case"],slot["arm"]
            texts,case,files=self.projections[site,arm]
            fake=dict(wholeFiles={f:1 for f in files},generated={m:a.n.lex(t,".lean") for m,t in texts.items()},
                      translated={m:2 for m in case["native"]},generatedBytes={m:3 for m in texts})
            fake["wholeFiles"][path]=a.n.lex(a.checked(path),".lean")
            bill=self.reader.prices(case,slot,texts,fake)
            self.assertEqual(bill["allTokens"],sum(bill["tokens"].values()))
            self.assertEqual(bill["tokens"]["application"],fake["generated"][a.INPUT])
            self.assertEqual(set(bill["byStage"]["archive"]),a.archives(site))
            fake["wholeFiles"][path]+=1
            with self.assertRaises(ValueError):
                self.reader.prices(case,slot,texts,fake)


if __name__=="__main__":
    unittest.main()
