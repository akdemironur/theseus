"""Synthetic schedules only. No subprocess or actual coverage reader."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import os
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import b1_barrier as b
from b1_barrier import c, edit, key


def fixture(edits=False):
    plan = dict(schema="theseus.b1-plan/1", pending=[], commit="2"*40, stages=[])
    slots, routes = {}, []
    lock = dict(schema="theseus.coverage-review/1", launch=c.LAUNCH,
                ceiling=2, eligible=[], additional=[], snapshot=key("src"), decisions=[])
    launch = "1"*40
    wave = 0

    def job(row, keys, lane="serial", arm="B1"):
        if row:
            for k in keys:
                slots[k] = dict(row=row, arm=arm)
        if lane == "independent":
            lock["eligible"].extend(keys)
        return dict(keys=keys, lane=lane, output="test-" + key(keys), argv=["test", *keys],
                    revision=launch if arm == "B0a" else plan["commit"])

    def stage(*commands, after=False):
        nonlocal wave
        wave += 1
        if after:
            label = plan["stages"][-1]["name"]
            lock["additional"].append(dict(after=label, job=commands[0]))
        else:
            label = f"fake-{wave}"
            plan["stages"].append(dict(name=label, jobs=list(commands)))
        for j in commands:
            for i, name in enumerate(j["keys"]):
                routes.append([name, dict(wave=wave, command=key(j), output=j["output"], ordinal=i,
                                          stage=label, kind="additional" if after else "driver")])

    stage(job(None, ["driver-tests"]))
    stage(job(None, ["legacy/current-build"]))
    overlap = ["slot/arm" + str(i) for i in range(5)]
    stage(job("overlap", overlap, "A5"))
    stage(job(None, ["a5-check"]))
    stage(job("noise", ["slot/launch"], arm="B0a"), after=True)
    stage(job("substitution", [f"slot/sub-{i}" for i in range(6)]))
    stage(job("leaves", ["slot/left"], "independent"), job("leaves", ["slot/right"], "independent"))
    if edits:
        for row, arms in edit.ARMS.items():
            for case in edit.CASES:
                for trial in edit.TRIALS:
                    for i, arm in enumerate(arms if trial % 2 else reversed(arms)):
                        for output in edit.PASSES:
                            ident = dict(row=row, case=case, edit=None, history=None, size=None,
                                         trial=trial, protocol="paired", arm=arm, order=i, output=output)
                            k = "slot/" + key(ident)
                            slots[k] = dict(**ident, lane="serial", condition=None, slot=k[5:])
                            stage(job(None, [k]))
    stage(job(None, ["checkpoint-11"]))
    lock["plan"] = key(plan)
    review = key(lock)
    approved = dict(schema="theseus.static-coverage/1", review=review, final=routes,
                    historical={"preserve": "legacy-only"}, status="planning-only")
    pilot = dict(schema="theseus.b1-overlap/1", review=review, revision=plan["commit"],
                 status="checked-observations", acceptance=False, newBodyCredits=0,
                 arms=[dict(key=k) for k in overlap], ceiling=2, selected=2,
                 receipts=[key(["receipt", k]) for k in (overlap[0], "a5-check")])
    jobs = b.schedule(approved, lock, plan, slots, launch)
    auth, read = None, {"a5-check": [overlap[0]]}
    if edits:
        roles = edit.roles(slots, dict(routes))
        groups = {}
        for r in roles:
            if r["owner"] != r["key"]:
                read[r["key"]] = [r["owner"]]
            groups.setdefault((r["row"],r["trial"],r["output"]), []).append(r["key"])
        auth = dict(schema="theseus.b1-edit-authorization/1", review=review, snapshot=lock["snapshot"],
                    run="/synthetic/run", joins="/synthetic/joins", options=key("options"), groups=[],
                    beforeWave=wave, afterWave=wave-1, checkpoint11=wave)
        for i, ((row, trial, output), keys) in enumerate(groups.items()):
            group = dict(row=row, trial=trial, output=output)
            name = "join-" + key(group)
            read[name] = keys
            auth["groups"].append(dict(index=i, group=group, keys=keys, policy=key(["join",i]),
                                       folder="/synthetic/joins/"+name))
        jobs[-1:-1] = b.inserts(approved, lock, plan, slots, auth, key(auth))[1]

    policy = dict(schema=b.POLICY, mode="full" if edits else "projection",
                  review=review, run=key("run"), clock=key("clock"), owners=[],
                  authorization=key(auth) if auth else None)
    rows = []
    for i, j in enumerate(jobs, 1):
        name = j["name"]
        rule = dict(name=name, profile=key(["scope",j["scope"]]), visibility=key(["view",name]),
                    reads=read.get(name, []), maxWallNs=25, maxPeakKiB=100)
        policy["owners"].append(rule)
        # Opposite start order within an independent wave. Both end before the next.
        lo = 20*i - (25 if name == "slot/right" else 0)
        rows.append(dict(owner=b.shape(j), profile=rule["profile"], visibility=rule["visibility"],
                         reads=[[n, key(["receipt", n])] for n in rule["reads"]], receipt=key(["receipt", name]),
                         startNs=lo, endNs=lo+15, elapsedNs=15, exit=0, attempt=1, processes=2,
                         userUs=1, systemUs=0, peakKiB=80, stderr=key(""),
                         stdout=key(["receipt", name]) if name in slots and slots[name]["row"] in edit.ARMS else key(""),
                         interval=[lo+1, lo+14]))
    log = dict(schema=b.EVENTS, policy=key(policy), run=policy["run"], clock=policy["clock"],
               startNs=1, endNs=rows[-1]["endNs"] + 1, attemptsClosed=True, records=rows)
    return dict(approved=approved, lock=lock, plan=plan, slots=slots, launch=launch, policy=policy,
                log=log, authorization=auth, pilot=pilot)


def account(x):
    x["log"]["policy"] = key(x["policy"])
    return b.account(**x, policy_pin=key(x["policy"]), event_pin=key(x["log"]))


def recovered():
    data = fixture()
    name = "slot/left"
    data["policy"].update(schema=b.RECOVERY_POLICY, recovery={name:dict(attempts=3, retryKiB=200)})
    data["log"]["schema"] = b.RECOVERY_EVENTS
    rows = data["log"]["records"]
    first = rows[6]
    stops = []
    for i, reason in enumerate(["interrupted", "rss"], 1):
        start = first["startNs"] + (i-1)*4
        stop = dict(first, attempt=i, exit=-9, receipt=key(["attempt", i]), startNs=start,
                    endNs=start+3, interval=[start,start+3], elapsedNs=3, peakKiB=90 if i==1 else 115)
        stops.append(dict(record=stop, evidence=key(reason), outerKiB=100, status=reason))
    start = first["startNs"]+8
    rows[6] = dict(stops=stops, outerKiB=200, final=dict(first, startNs=start, interval=[start, start+7],
                   attempt=3, peakKiB=165, elapsedNs=7))
    return data


class Barrier(unittest.TestCase):
    def test_outer_recovery(self):
        fixture_data = recovered()
        result = account(fixture_data)
        self.assertEqual(result["stops"], fixture_data["log"]["records"][6]["stops"])
        total = result["scopes"]["matrix/leaves"]
        self.assertEqual([total[k] for k in ("owners","reservationKeys","attempts","processes")], [2,2,4,8])
        self.assertEqual(total["elapsedNs"], 28)
        self.assertEqual(total["userUs"], 4)
        self.assertEqual(total["maxOwnerPeakKiB"], 165)
        self.assertEqual(total["simultaneousNs"], 8)
        self.assertEqual(result["stamps"]["slot/left"]["sha256"], key(["receipt","slot/left"]))
        self.assertFalse(result["acceptance"])

    def test_recovery_mutations(self):
        for why, change in [
            ("raised on interruption", lambda s, t, f: t.update(outerKiB=200)),
            ("no RSS stop", lambda s, t, f: t["record"].update(peakKiB=99)),
            ("invented RSS", lambda s, t, f: t.update(status="interrupted")),
            ("proof failure", lambda s, t, f: s.update(status="failed")),
            ("heartbeat policy", lambda s, t, f: s["record"].update(profile=key("changed"))),
            ("visibility", lambda s, t, f: t["record"].update(visibility=key("changed"))),
            ("success", lambda s, t, f: s["record"].update(exit=0)),
            ("wrong count", lambda s, t, f: f["final"].update(attempt=1)),
            ("hidden stop", lambda s, t, f: f["stops"].pop()),
            ("terminal stop", lambda s, t, f: f["final"].update(exit=1)),
            ("receipt", lambda s, t, f: s["record"].update(receipt=t["record"]["receipt"])),
            ("clock", lambda s, t, f: t["record"].update(startNs=141,endNs=144,interval=[141,144])),
            ("over reservation", lambda s, t, f: f["final"].update(peakKiB=201)),
            ("outer cost", lambda s, t, f: s["record"].pop("processes")),
        ]:
            x = recovered()
            owner = x["log"]["records"][6]
            change(*owner["stops"], owner)
            with self.subTest(why=why), self.assertRaises(ValueError):
                account(x)
        for why in ("serial", "unapproved", "limit", "memory", "version"):
            x = recovered()
            controls = x["policy"]["recovery"]
            item = controls["slot/left"]
            if why == "serial":
                controls["driver-tests"] = item
            elif why == "unapproved":
                controls["unseen"] = item
            elif why == "limit":
                item.update(attempts=2)
            elif why == "memory":
                item.update(retryKiB=12288*1024+1)
            else:
                x["log"]["schema"] = b.EVENTS
            with self.subTest(why=why), self.assertRaises(ValueError):
                account(x)

    def test_ordered_full(self):
        x = fixture(True)
        result = account(x)
        total = result["total"]
        self.assertEqual(total["owners"], 129)
        self.assertEqual(total["reservationKeys"], len(x["approved"]["final"]))
        self.assertEqual(total["maxConcurrent"], 2)
        self.assertEqual(total["elapsedNs"], 129*15)
        self.assertEqual(total["extraConcurrentNs"], 10)
        self.assertEqual(result["scopes"]["matrix/substitution"]["elapsedNs"], 15)
        self.assertEqual(result["scopes"]["matrix/substitution"]["reservationKeys"], 6)
        self.assertEqual(result["scopes"]["launch-comparison/noise"]["owners"], 1)
        self.assertEqual(len(result["editLedger"]["measured"]), 100)
        self.assertEqual(len(result["editLedger"]["joins"]), 20)
        self.assertEqual(result["editLedger"]["nextWave"]["startNs"], x["log"]["records"][-1]["startNs"])
        self.assertFalse(result["acceptance"])
        self.assertEqual(result["historicalCredits"], 0)

    def test_three_way_duration(self):
        rows = [dict(owner=dict(name=str(i), keys=[str(i)]), startNs=u, endNs=v, elapsedNs=v-u,
                     userUs=1, systemUs=2, processes=1, peakKiB=20)
                for i, (u, v) in enumerate([(4, 10), (5, 12), (7, 10), (12, 15)])]
        actual = b.summed(rows)
        self.assertEqual(actual["activeOwnerNs"], {"1":6, "2":2, "3":3})
        self.assertEqual(actual["simultaneousNs"], 5)
        self.assertEqual(actual["extraConcurrentNs"], 8)
        self.assertEqual(actual["unionNs"], 11)
        self.assertEqual(actual["maxConcurrent"], 3)
        self.assertEqual(actual["elapsedNs"], 19)

    def test_projection(self):
        x = fixture()
        x["pilot"] = None
        x["policy"]["owners"] = x["policy"]["owners"][5:6]
        x["log"]["records"] = x["log"]["records"][5:6]
        result = account(x)
        self.assertEqual(result["total"]["owners"], 1)
        self.assertEqual(len(result["missingKeys"]), len(x["approved"]["final"])-6)
        self.assertEqual(result["missingJoinCount"], 20)
        self.assertIsNone(result["editLedger"])
        x["policy"]["mode"] = "full"
        with self.assertRaises(ValueError):
            account(x)

    def test_costs_and_visibility(self):
        for field, value in [("attempt", 2), ("attempt", True), ("exit", 1), ("processes", 0),
                             ("elapsedNs", 1), ("peakKiB", 101), ("userUs", -1), ("systemUs", False),
                             ("reads", []), ("profile", key("wrong")), ("visibility", key("wrong")),
                             ("receipt", key(["receipt", "driver-tests"])), ("interval", [5,12])]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                x = fixture()
                x["log"]["records"][3][field] = value
                account(x)

    def test_binding(self):
        def reject(f):
            x = fixture()
            f(x)
            with self.assertRaises(ValueError):
                account(x)
        reject(lambda x: x["log"].update(attemptsClosed=False))
        reject(lambda x: x["log"]["records"].pop())
        reject(lambda x: x["log"]["records"][0].pop("userUs"))
        reject(lambda x: x["log"]["records"][0].update(startNs=26,endNs=41,interval=[26,41]))
        reject(lambda x: x["log"]["records"][5]["owner"]["keys"].pop())
        reject(lambda x: x["plan"]["stages"][0]["jobs"][0].update(argv=["altered"]))
        reject(lambda x: x["policy"]["owners"][7].update(reads=["slot/left"]))
        reject(lambda x: x.update(pilot=None))
        reject(lambda x: x["pilot"].update(selected=1))
        reject(lambda x: x["pilot"].update(receipts=[key("unrelated")]*2))
        reject(lambda x: x["lock"]["eligible"].pop())
        reject(lambda x: x["log"].update(clock=key("changed")))

    def test_joins(self):
        for what in ("cross", "predecessor", "late", "future", "missing", "alias", "reorder", "stdout"):
            x = fixture(True)
            rows = x["log"]["records"]
            with self.subTest(what=what), self.assertRaises(ValueError):
                if what == "cross":
                    rows[-21]["reads"].reverse()
                elif what == "predecessor":
                    rows[-22]["endNs"] += 6
                    rows[-22]["elapsedNs"] += 6
                elif what == "late":
                    rows[-2]["endNs"] += 6
                    rows[-2]["elapsedNs"] += 6
                elif what == "future":
                    x["policy"]["owners"][-21]["reads"].append("checkpoint-11")
                elif what == "missing":
                    del rows[-4]
                elif what == "stdout":
                    rows[-22]["stdout"] = key("another observation")
                elif what == "alias":
                    rows[-2]["receipt"] = rows[-4]["receipt"]
                else:
                    x["authorization"]["groups"].reverse()
                    x["policy"]["authorization"] = key(x["authorization"])
                account(x)

    def test_capture(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            f = root / "e"
            f.write_bytes(c.encode({"a": 1}))
            pin = key({"a": 1})
            self.assertEqual(b.capture(f, pin), {"a": 1})
            with self.assertRaises(ValueError):
                b.capture(f, key("wrong"))
            (root/"indirect").symlink_to(f)
            with self.assertRaises(OSError):
                b.capture(root/"indirect", pin)
            (root/"alias").hardlink_to(f)
            with self.assertRaises(ValueError):
                b.capture(f, pin)
            (root/"alias").unlink()
            g = root/"g"
            g.write_bytes(b'{"a":1,"a":2}')
            with self.assertRaises(ValueError):
                b.capture(g, c.digest(g.read_bytes()))
            old = os.read
            def swap(fd, count):
                data = old(fd,count)
                if data:
                    os.replace(g, f)
                return data
            with patch.object(os, "read", side_effect=swap), self.assertRaisesRegex(ValueError, "unstable"):
                b.capture(f,pin)

    def test_file_boundary(self):
        with TemporaryDirectory() as directory, patch.object(c, "HERE", Path(directory)):
            root = Path(directory)
            def save(name, data):
                f = root/name
                f.parent.mkdir(exist_ok=True)
                f.write_bytes(c.encode(data))
                return f
            fake = {"launch":"1"*40, "preservation":{f:key({}) for f in (c.MATRIX, c.PANEL)}}
            for f in fake["preservation"]:
                save(f,{})
            save("baseline-policy.json",fake)
            with patch.object(c, "LAUNCH", key(fake)):
                x = fixture()
                with patch.object(c,"inventory",return_value=(x["slots"],{})):
                    args = (x["approved"], save("review",x["lock"]), save("plan",x["plan"]),
                            save("policy",x["policy"]), key(x["policy"]), save("log",x["log"]), key(x["log"]))
                    self.assertEqual(b.check(*args, pilot=x["pilot"]), account(x))
                    save("log",dict(x["log"],run=key("another run")))
                    with self.assertRaisesRegex(ValueError,"untrusted"):
                        b.check(*args, pilot=x["pilot"])


if __name__ == "__main__":
    unittest.main()
