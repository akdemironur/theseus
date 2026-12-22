"""Synthetic descriptor and handoff tests. No driver, Git, proof or child execution."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_direct as d
from b1_direct import key, public


def wait(command, stdout, stderr):
    stdout.write(b"Checked sample.cpp as Test.symbol in Local.txt\n")
    return (dict(code=0, elapsedNs=5, usage=dict(outcome="passed", pid=9, userUs=2, systemUs=3,
                 startNs=31, endNs=36, utcNs=999, killed=False, peakKiB=10, loadMilli=[1, 1, 1])),
            d._identity(command, 9, 32))


class Direct(unittest.TestCase):
    def replace(self, target, attr, **kwargs):
        item = patch.object(target, attr, **kwargs)
        self.addCleanup(item.stop)
        return item.start()

    def setUp(self):
        self.replace(d.subprocess, "Popen", side_effect=AssertionError("no processes"))
        self.replace(d, "_sources", return_value=None)
        self.replace(d.os, "getpid", return_value=8)
        self.replace(d.public.b1_registry, "stage", side_effect=AssertionError("no registry"))
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        home = Path(temp.name)
        self.root, self.spool = home/"run", home/"watch"
        self.root.mkdir()
        self.spool.mkdir()
        self.replace(public.c, "ROOT", new=home)
        (home/"sample.cpp").write_text("synthetic")
        s = public.PARTIAL
        self.owner = "new/public-3-" + s
        self.specs = {s: dict(selector=dict(argv=["fixture","x","sample.cpp","Local.txt","x","Test.symbol"]),
                              files={"sample.cpp": public.digest(home/"sample.cpp")})}
        self.job = dict(argv=[sys.executable,"-IB","fixture"], env={"LANG":"C"}, revision="a"*40,
                        keys=[self.owner], lane="serial", condition=None, output=self.owner[4:])
        self.row = dict(owner=self.owner, keys=[self.owner], handler="public", job=self.job, wave=8,
                        digest=key(self.job))
        self.jobs = {s:self.job}
        self.replace(public, "prepare", return_value=(self.specs, self.jobs, 20, {}))
        self.options = dict(public=["fixture"])
        self.review = "1"*64
        self.dispatch = dict(binding=self.row, review=self.review, options=key(self.options), openPrerequisites={})
        self.replace(d.resolver, "dispatch", return_value=self.dispatch)
        self.limits = dict(name=self.owner, visibility="2"*64, profile="3"*64, reads=["registry"],
                           maxPeakKiB=64, maxWallNs=1000000000)
        self.policy = dict(schema=d.barrier.POLICY, review=self.review, owners=[self.limits])
        self.policy_path = home/"policy"
        opts = home/"options"
        self.args = [(None,None,None,None,self.review,self.root),self.owner,opts,d._write(opts,self.options),
                     self.policy_path,d._write(self.policy_path,self.policy),{},{"registry":dict(
                         receipt="4"*64,endNs=22)},self.spool]
        self.log = self.spool/self.job["output"]
        self.folder = self.root/self.job["output"]
        self.replace(d, "monotonic_ns", side_effect=iter(range(30,100,10)))
        self.child = self.replace(d, "_run", side_effect=wait)

    def produce(self):
        self.permit = key(d.prepare(*self.args))
        return d.produce(*self.args, permit=self.permit)

    def read(self, result):
        return d.check(*self.args, permit=self.permit, observation=result["observation"],
                       receipt=result["event"]["receipt"])

    def test_direct(self):
        result = self.produce()
        self.assertEqual(result, self.read(result))
        self.assertFalse(result["acceptance"])
        self.assertIsNone(result["nested"])
        event = result["event"]
        self.assertEqual((event["interval"], event["elapsedNs"], event["processes"]), ([31,36],10,1))
        self.assertEqual((event["userUs"], event["systemUs"], event["peakKiB"]), (2,3,10))
        self.assertRaises(ValueError, self.produce)
        self.assertEqual(self.child.call_count,1)

    def test_bad_admission(self):
        self.assertRaises(ValueError, d.produce, *self.args, permit="a"*64)
        for name,value in (("handler","score"), ("owner","new/other"), ("digest","f"*64),
                           ("keys",[self.owner,"second"])):
            with patch.dict(self.row,{name:value}):
                self.assertRaises(ValueError, d.prepare, *self.args)
        for blocked in (self.owner, "registry", "*"):
            with patch.dict(self.dispatch,openPrerequisites={"unknown":[blocked]}):
                self.assertRaisesRegex(ValueError,"unresolved predecessor",d.prepare,*self.args)
        shadow = self.args[2].with_name("shadow")
        alias = dict(self.options, joins=str(self.spool))
        self.args[2:4] = [shadow, d._write(shadow, alias)]
        self.assertRaisesRegex(ValueError,"aliases edit",d.prepare,*self.args)
        self.args[2:4] = [shadow.with_name("options"), key(self.options)]
        self.args[-2]["registry"]["endNs"] = 18
        self.assertRaises(ValueError,d.prepare,*self.args)
        self.child.assert_not_called()
        self.assertFalse(self.log.exists())

    def test_policy(self):
        for name,value in (("maxWallNs",None), ("maxPeakKiB",True), ("reads",[])):
            with patch.dict(self.limits,{name:value}):
                self.policy_path.unlink()
                self.args[5] = d._write(self.policy_path,self.policy)
                self.assertRaises(ValueError,d.prepare,*self.args)
        self.child.assert_not_called()

    def test_resealed(self):
        result = self.produce()
        path = self.log/"wait.json"
        original = path.read_bytes()
        for scope,field,bad in [("live","pid",8),("live","session",4),("live","atNs",40),
                                ("live","argv",key([])),("live","env",key({})),("live","cwd","/"),
                                ("usage","systemUs",True),("usage","peakKiB",65),("usage","killed",True),
                                ("wait","elapsedNs",10),("command","env",{}),("wait","code",False)]:
            with self.subTest(field=field):
                doc = json.loads(original)
                (doc["wait"]["usage"] if scope=="usage" else doc[scope])[field] = bad
                path.unlink()
                updated = dict(result, observation=d._write(path,doc))
                self.assertRaises(ValueError,self.read,updated)
        path.write_bytes(original)
        (self.folder/"stdout").write_text("other")
        self.assertRaises(ValueError,self.read,result)

    def test_bad_body_no_success(self):
        def wrong(cmd, out, err):
            value = wait(cmd,out,err)
            out.write(b"extra")
            return value
        self.child.side_effect = wrong
        self.assertRaisesRegex(ValueError,"streams",self.produce)
        self.assertTrue((self.log/"failed.json").exists())

    def test_failure_retained(self):
        def failure(cmd,out,err):
            row, live = wait(cmd,out,err)
            row["code"] = 5
            row["usage"]["outcome"] = "failed"
            return row, live
        self.child.side_effect = failure
        self.assertRaisesRegex(ValueError,"direct process failure",self.produce)
        self.assertEqual(json.loads((self.log/"wait.json").read_bytes())["wait"]["code"],5)
        self.assertFalse((self.folder/"receipt.json").exists())

    def dependent(self):
        previous = self.produce()["event"]
        self.args[-2][self.owner] = dict(receipt=previous["receipt"], endNs=previous["endNs"])
        self.limits["reads"].append(self.owner)
        self.owner = self.args[1] = self.limits["name"] = "new/public-3-second"
        self.policy_path.unlink()
        self.args[5] = d._write(self.policy_path, self.policy)
        self.job = dict(self.job, output=self.owner[4:], keys=[self.owner])
        self.specs["second"] = dict(name="second", partial=True, limits={}, manifest=dict(cases={}))
        self.jobs["second"] = self.job
        self.row.update(owner=self.owner, keys=[self.owner], job=self.job, digest=key(self.job), wave=9)
        self.folder = self.root/self.job["output"]
        self.log = self.spool/self.job["output"]

    def test_missing_proof_cannot_pass(self):
        self.dependent()
        def absent(cmd,out,err):
            row,live = wait(cmd,out,err)
            row["usage"].update(startNs=51,endNs=56)
            live.update(atNs=52)
            return row,live
        self.child.side_effect = absent
        self.assertRaisesRegex(ValueError, "manifest.json", self.produce)
        self.assertTrue((self.log/"failed.json").exists())
        self.assertFalse((self.folder/"receipt.json").exists())

    def test_partial_required(self):
        self.dependent()
        (self.root/self.jobs[public.PARTIAL]["output"]/"stdout").write_text("changed")
        self.assertRaises(ValueError,self.produce)
        self.assertEqual(self.child.call_count,1)

    def test_nested_display_only(self):
        self.dependent()
        nested = dict(case="second",modules=["Fixture"],stages=3,elapsed_s=1e-9,peak_kib=60)
        def synthetic(cmd,out,err):
            path = self.folder/"trial"
            path.mkdir()
            d._write(path/"manifest.json", {})
            d._write(path/"index.json", dict(rows=[nested]))
            row,live = wait(cmd,out,err)
            row["usage"].update(startNs=51,endNs=56)
            live.update(atNs=52)
            return row,live
        self.child.side_effect = synthetic
        with patch.object(public, "proof", return_value=b"Checked sample.cpp as Test.symbol in Local.txt\n"):
            result = self.produce()
            self.assertEqual(result["nested"],nested)
            self.assertEqual(result["event"]["processes"],1)
            self.assertEqual(result["event"]["peakKiB"],10)
            self.assertEqual(self.read(result),result)
        # A shell of two files with no actual driver journal must fail the real proof reader.
        with self.assertRaises((OSError,ValueError)):
            self.read(result)


if __name__ == "__main__":
    unittest.main(verbosity=2)
