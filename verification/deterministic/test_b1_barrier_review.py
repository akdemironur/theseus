"""Integrate the public reservation policy with synthetic clocks and empty command stubs."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_barrier as b
import test_b1_edit_review as review

c = b.c
write = review.fixture.write


class Bridge(unittest.TestCase):
    def test_join_projection(self):
        f = review.Review
        self.addCleanup(f.doClassCleanups)
        f.setUpClass()
        stub = f()
        stub.setUp()
        self.addCleanup(stub.doCleanups)
        release, snapshot, plan, lock = f.paths
        approved = c.check(release, snapshot, plan, lock, f.pin)
        launch, _, _ = c.policies()
        slots = f.prepared[1]
        jobs = b.schedule(approved, f.lock, f.plan, slots, launch["launch"])
        roles, joins = b.inserts(approved, f.lock, f.plan, slots, f.policy, f.approval)
        self.assertEqual(len(jobs), 1034)
        self.assertEqual(sum(len(j["keys"]) for j in jobs), 1068)
        group = next(j for j in jobs if j["scope"] == "matrix/invoke")
        self.assertEqual(len(group["keys"]), 10)
        next_wave = [j for j in jobs if j["wave"] == f.policy["beforeWave"]]
        self.assertEqual(len(next_wave), 1)
        measured = {r["key"]: r for r in roles}
        read = {k: ([] if r["owner"] == k else [r["owner"]]) for k,r in measured.items()}
        read.update({j["name"]:j["inputs"] for j in joins})
        ordered = []
        for j in jobs:
            if j["name"] in measured or j == group:
                ordered.append(j)
            if j["wave"] == f.policy["afterWave"]:
                ordered.extend(joins + next_wave)
        recorded = {e["name"]: e for e in stub.ledger["measured"] + stub.ledger["joins"]}
        policy = dict(schema=b.POLICY, mode="projection", review=f.pin, run=c.key("run"),
                      clock=c.key("clock"), owners=[], authorization=f.approval)
        records, receipts = [], {}
        for job in ordered:
            n = job["name"]
            spec = dict(name=n, profile=c.key(["limits",n]), visibility=c.key(["access",n]),
                        reads=read.get(n, []), maxWallNs=500, maxPeakKiB=200)
            policy["owners"].append(spec)
            if n in recorded:
                e = recorded[n]
                lo, hi, pin = e["startNs"], e["endNs"], e["receipt"]
            else:
                lo = 200*job["wave"] if job["wave"] < f.policy["afterWave"] else stub.ledger["nextWave"]["startNs"]
                if job["wave"] > f.policy["beforeWave"]:
                    lo += 200*(job["wave"] - f.policy["beforeWave"])
                hi, pin = lo+30, c.key(n)
            receipts[n] = pin
            records.append(dict(owner=b.shape(job), profile=spec["profile"], visibility=spec["visibility"],
                         reads=[[k,receipts[k]] for k in spec["reads"]], receipt=pin,
                         startNs=lo, endNs=hi, interval=[lo+1, hi-1], elapsedNs=hi-lo, exit=0, attempt=1,
                         processes=1, userUs=1, systemUs=2, peakKiB=50, stdout=pin, stderr=c.key("")))
        policy_path, events = plan.parent/"limits", plan.parent/"charges"
        pin = write(policy_path, policy)
        log = dict(schema=b.EVENTS, policy=pin, run=policy["run"], clock=policy["clock"],
                   startNs=1, endNs=records[-1]["endNs"]+1, attemptsClosed=True, records=records)
        result = b.check(approved, lock, plan, policy_path, pin, events, write(events, log), authorization=f.policy)
        self.assertFalse(result["acceptance"])
        self.assertEqual(result["editLedger"], stub.ledger)
        self.assertEqual(result["total"]["owners"], 122)
        self.assertEqual(result["total"]["reservationKeys"], 111)
        self.assertEqual(len(result["missingKeys"]), 957)
        self.assertEqual(result["total"]["simultaneousNs"], 0)
        self.assertEqual(result["scopes"]["matrix/invoke"]["elapsedNs"], 30)
        self.assertEqual(result["scopes"]["edit-join"]["elapsedNs"], 400)
        self.assertEqual(result["total"]["elapsedNs"], 13460)
        stub.ledger = result["editLedger"]
        self.assertEqual(len(stub.read()["semantic"]), 20)


if __name__ == "__main__":
    unittest.main()
