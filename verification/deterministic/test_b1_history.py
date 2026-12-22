"""New synthetic data only. No historical archive, executable or driver input."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_history as h
from b1_history import recipes as r, snapshot as s, c


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if type(data) is bytes else c.encode(data))
    return h.digest(path)


def pin(project):
    sha = hashlib.sha256()
    def recurse(p):
        for f in sorted(q for q in p.iterdir() if q.is_file()):
            sha.update(json.dumps([str(f.relative_to(project)), f.stat().st_mode, h.digest(f)]).encode() + b"\n")
        for d in sorted(q for q in p.iterdir() if q.is_dir() and q.name != ".lake"):
            recurse(d)
    recurse(project)
    return sha.hexdigest()


class Fixtures(unittest.TestCase):
    def setUp(self):
        here = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = here / "work"
        self.review = "5"*64
        self.policy = dict(launch="1"*40, tree="2"*40, plan_sha256="9"*64)
        self.panel = {}
        self.src = dict(commit="3"*40, tree="4"*40, files={})
        self.enterContext(patch.object(r, "ROOT", here / "b1"))
        self.enterContext(patch.object(h.build, "environment", return_value={"LEAN_NUM_THREADS":"1"}))
        self.enterContext(patch.object(c, "policies", return_value=(self.policy, {}, self.panel)))
        self.enterContext(patch.object(h, "sources", return_value=None))
        self.enterContext(patch.object(h.launch, "external", return_value=None))

    def previous(self, name):
        label = dict((y,x) for x,y in h.orders())["legacy/"+name].split("/")[1]
        receipt = put(r.out(self.root,label)/"receipt.json", {"synthetic":label})
        obj = dict(status="checked-observations", acceptance=False, review=self.review, observation=receipt,
                   tree=self.src["tree"], revision=self.src["commit"], endNs=15)
        if label == "ordinary":
            step = h.public.steps(self.root,label)[0]
            job = dict(**h.public.reservation(self.src,label), output="legacy-ordinary", argv=step["argv"], env=step["env"])
            return dict(obj, schema=h.public.SCHEMA, stage=label, command=c.key(job))
        return dict(obj, key="legacy/"+label, command=c.key(r.bind(self.root,self.src,label)))

    def project(self, name):
        p = r.location(self.root,name)
        for n in h.build.PINS:
            (p/".lake/packages"/n).mkdir(parents=True)
        manifest = dict(packagesDir=".lake/packages", packages=[dict(name=n,rev=rev,subDir=None)
                        for n,rev in h.build.PINS.items()])
        records = {"Main.lean":b"fixture", h.build.snap.VERSION:b"fixture", "lake-manifest.json":manifest,
                   "lean-toolchain":h.build.LEAN.encode(),"fuzz/Cargo.lock":b"fixture",
                   "third_party/ring-span-lite/SHA256SUMS":b"one\ntwo\n"}
        return p, {k:put(p/k,v) for k,v in records.items()}

    def archive(self, name):
        p, files = self.project(name)
        seals = dict(endNs=12,pins={f:files[f] for f in h.launch.PINS},exports=[{}, {}, {}])
        seals["exports"][list(h.launch.EXPORTS).index(p.name)] = dict(sourceSha256=pin(p))
        return dict(previous=self.previous(name),preparation=seals)

    def products(self, p):
        exe = p/h.build.CLI
        put(exe,b"synthetic")
        exe.chmod(0o700)
        for d in [p,*(p/".lake/packages"/n for n in h.build.PINS)]:
            put(d/h.panel.LIB/"Main.olean",b"olean\x04\x014.37.1\0fixture")

    def observe(self, name, context):
        job = r.bind(self.root,self.src,name)
        out = r.out(self.root,name)
        args = (self.root,self.src,job,self.review)
        rows = []
        for i,item in enumerate(h.dispatch(*args,context,20)):
            for k in ("TMPDIR","EPHYRA_REGRESSIONS_DIR"):
                Path(item["env"][k]).mkdir(parents=True,exist_ok=True)
            log = (s.MATCH+"\n").encode() if name == r.V3 else b""
            rows.append(dict(item,startNs=21+2*i,endNs=22+2*i,peakKiB=1,userUs=2,systemUs=3,
                             sha256=put(out/item["log"],log),exit=0))
        put(out/"commands.json",rows)
        if name in r.BUILDS:
            self.products(r.location(self.root,name))
            put(out/"theseus",b"synthetic")
            (out/"theseus").chmod(0o700)
        body = h.supervisor(*args,context,20,30)
        before = dict(command=c.key(job),startNs=20,endNs=30,exit=0,sha256=put(out/"receipt.json",body))
        return (*args,before,context)

    def test_public_shape(self):
        counts = [len(r.steps(self.root,n)) for n in r.NAMES]
        self.assertEqual(counts,[3,4,8,6,3,5,6,11,5,1,2,2,5,3,8,9,11,3])
        previous = [a for a,b in h.orders()]
        self.assertEqual(previous,["legacy/ordinary",*r.KEYS])
        reservations = {h.build.KEY:h.build.reservation(self.src)}
        for k in h.KEYS:
            item = r.bind(self.root,self.src,k[7:])
            reservations[k] = {n:v for n,v in item.items() if n not in ("output","argv","env")}
        self.assertEqual([j["keys"] for j in h.jobs(self.root,self.src,reservations)],[[k] for k in h.KEYS])
        reservations[h.KEYS[0]]["revision"] = "d"*40
        with self.assertRaises(ValueError):
            h.jobs(self.root,self.src,reservations)

    def test_nested_locations(self):
        for label in ("v2-nested","v3-nested"):
            rows = r.steps(self.root,label)
            self.assertTrue(all(Path(x["argv"][2]).is_relative_to(r.ROOT) for x in rows))
            self.assertTrue(all(x["env"]["THESEUS_PROJECT"] == x["cwd"] for x in rows[1:]))
            self.assertEqual([("--repaired" in x["argv"]) for x in rows[1:]],[label=="v3-nested"]*4)
        args = r.steps(self.root,"v3-round1-assisted")[0]["argv"]
        self.assertIn(str(r.out(self.root,"v2-assisted")/"assisted-plan"),args)
        self.assertIn("--complete",args)
        self.assertIn("--recheck",args)
        self.assertFalse(r.inheritance(self.root,"v3-round1-assisted"))
        self.assertEqual(len(r.inheritance(self.root,"v3-round2-assisted")),3)

    def test_builds(self):
        for n in r.BUILDS:
            checked = h.check(*self.observe(n,self.archive(n)))
            self.assertFalse(checked["acceptance"])
            self.assertEqual(checked["sourceRevision"],h.launch.EXPORTS[n[:2]][0])
            self.assertEqual(checked["cli"],h.digest(r.location(self.root,n)/h.build.CLI))

    def test_guard(self):
        name = "v2-build"
        ctx = self.archive(name)
        job = r.bind(self.root,self.src,name)
        ctx["previous"]["status"] = "outer-only"
        with self.assertRaisesRegex(ValueError,"unchecked predecessor"):
            h.dispatch(self.root,self.src,job,self.review,ctx,20)
        ctx["previous"]["status"] = "checked-observations"
        ctx["previous"]["endNs"] = 25
        with self.assertRaisesRegex(ValueError,"clock"):
            h.dispatch(self.root,self.src,job,self.review,ctx,20)
        with self.assertRaisesRegex(ValueError,"no inner history reader"):
            h.dispatch(self.root,self.src,r.bind(self.root,self.src,"v1-controls"),self.review,ctx,20)

    def test_stale(self):
        name = "v1-build"
        args = self.observe(name,self.archive(name))
        put(r.location(self.root,name)/"Main.lean",b"changed")
        with self.assertRaisesRegex(ValueError,"source export"):
            h.check(*args)

    def split(self):
        p, files = self.project(r.V3)
        names = [*s.CORE,*s.PROTOCOL,*s.VERIFIER,"Theseus/Framework/A.lean","Theseus/Applications/B.lean"]
        for path in names:
            if path not in files:
                files[path] = put(p/path,b"generated")
        def report(group, n):
            return c.encode(dict(**s.fingerprints(s.buckets(group)),comparison_limits=s.LIMITS,
                                 public_invocations=n,direct_declarations=1,
                                 procedural_registrations={"a":[1]},application_registrations_and_labels={"a":["b"]}))
        original = report(files,2)
        frozen = files[s.V3] = put(p/s.V3,original)
        self.enterContext(patch.object(s,"V3_PIN",frozen))
        self.panel["all_sources"] = c.key(files)
        actual = {**files, "Theseus/Framework/A.lean":"b"*64,"Theseus/Framework/C.lean":"c"*64}
        self.src["files"] = {k:dict(sha256=v) for k,v in actual.items()}
        live = report(actual,3)
        current = dict(revision=self.src["commit"],tree=self.src["tree"],schema=h.build.SCHEMA,
                       observation="1"*64,review=self.review,status="checked-observations",acceptance=False,
                       planSha256="7"*64,build={"fixture":True},endNs=6)
        registry = dict(schema="theseus.b1-registry/1",exit=0,start=7,end=8,revision=current["revision"],
                        tree=current["tree"],context=dict(build=current["build"]),
                        expectedSha256=c.digest(live),planSha256=current["planSha256"])
        self.products(p)
        objects = c.key(h.build.objects(p/h.panel.LIB))
        view = dict(schema=h.SCHEMA+"/approved-b0-view",review=self.review,root=str(p),
                    revision=self.policy["launch"],tree=self.policy["tree"],sources=c.key(files),
                    cli=h.digest(p/h.build.CLI),objects=objects,dependencies=dict.fromkeys(h.build.PINS,objects),
                    preparation="e"*64,startNs=9,endNs=11)
        return dict(historicalJSON=original,currentJSON=live,current=current,registry=registry,
                    previous=self.previous(r.V3),view=view)

    def test_split(self):
        ctx = self.split()
        verdict = h.check(*self.observe(r.V3,ctx))
        result = verdict["comparison"]
        self.assertFalse(result["sameFullReport"] or result["completeOldSourceSubset"])
        self.assertEqual(result["changes"]["framework"]["changed"],["Theseus/Framework/A.lean"])
        self.assertEqual(result["changes"]["framework"]["added"],["Theseus/Framework/C.lean"])
        self.assertEqual(result["changedReportFields"],["public_invocations"])
        self.assertNotIn(r.KEYS[9],h.KEYS)

    def test_refuse_cross_snapshot(self):
        ctx = self.split()
        for changed in [dict(ctx,historicalJSON=ctx["currentJSON"]),dict(ctx,currentJSON=ctx["historicalJSON"]),
                        dict(ctx,view=dict(ctx["view"],revision=self.src["commit"])),
                        dict(ctx,registry=dict(ctx["registry"],end=21))]:
            with self.assertRaises(ValueError):
                h.compare_snapshot(self.root,self.src,self.review,20,changed)


if __name__ == "__main__":
    unittest.main()
