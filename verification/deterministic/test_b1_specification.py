"""Public source bytes with invented approvals, objects, streams and clocks. No submitted commands are run."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
with patch.object(subprocess, "Popen", side_effect=AssertionError("launch")):
    import b1_specification as s
from b1_specification import cov, panel, w, digest, key


def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return digest(path)


def static_inputs():
    """Exercise only the public specification row under a miniature policy.
    No approved plan, previous issue of the checker or existing output is used.
    """
    suite = panel.SUITE
    original = {f"{suite}/{m}.lean" for _, seq, _ in panel.ARMS.values() for m in seq.split()}
    original.update(suite + "/" + n for n in ("DebitContract.lean","debit.cpp","equal.cpp","three.cpp",
                                             "status.expected","check.sh","replay.sh"))
    original.update(n.replace(".","/") + ".lean" for n in panel.ENGINE)
    original.update([panel.CPP,panel.HEADER,panel.UNIQUE,"lean-toolchain","tests/framework/KernelDeps.lean",
                     "tests/framework/AuditParts.lean","tests/framework/AuditModules.lean"])
    files = {p:(w.ROOT/p).read_bytes() for p in original}
    extra = {suite+"/"+p:(w.ROOT/suite/p).read_bytes() for p in s.EXTRA}
    if panel.digest(files) != panel.SOURCES or panel.digest(extra) != s.PINS or set(files) & set(extra):
        raise ValueError("changed public test inputs")
    matrix = json.loads((w.ROOT / s.BASE / "matrix/plan.json").read_bytes())
    mini = dict(rows=[r for r in matrix["rows"] if r["id"] == "specification"],
                cases={k:matrix["cases"][k] for k in ("debit","unique")},
                protocols={"single":matrix["protocols"]["single"]})
    return {**files,**extra},mini


def registrations():
    files,mini = static_inputs()
    with patch.object(s,"reviewed",return_value=files), patch.object(cov,"policies",return_value=(None,mini,None)):
        return s.inventory({})


def fixtures():
    table = [
        "inconsistent excluded permission ?unknownEquivalence ?unsupported ?timeout ?incompleteSearch "
        "?heuristicWarning witness unreachable",
        "counterexample", "counterexample", "equivalent survival",
        "permission witness", "counterexample"]
    entries = []
    for i, ((case, arm), tests) in enumerate(zip(s.ORDER[:6], table, strict=True)):
        slot = dict(case=case, arm=arm, slot=key(i), lane="independent")
        module = f"Sample{i}"
        contract = "change" if arm == "mutate-contract" else ("transfer" if case=="unique" else "base")
        q = [f"cpp_check_spec on source against {contract} reports .{t[1:]}" if t.startswith("?")
             else f"cpp_check_spec fact{n} on source against {contract} checks (.{t}) := evidence"
             for n, t in enumerate(tests.split())]
        selected = list(panel.queries("\n".join(q).encode(), module, "fn", "sample:1:1"))
        claims = [r["theorem"] for r in selected if r["checked"]] + [module + ".extra"]
        if not i:
            claims += ["Debit.noWrongObservation"]
        cpp = case + (arm if i % 4 > 1 else "") + ".cpp"
        code = [key(cpp)]
        native = f'-- Source SHA256 {code[0]}\natLoc := "sample:1:1"'.encode()
        kind = "mini" if i < 4 else None
        entries.append(dict(slot=slot, claims=claims, traces={module:selected}, selected=selected,
                       site="sample:1:1", code=code, native=cov.digest(native), fixture=native.decode(),
                       role="contract" if kind else "ownership", contract=[key(case), contract],
                       kind=kind, cpp=cpp, replay=(["DebitContract", "DebitProgram"] if kind else [])+[module]))
    changes = registrations()[6:]
    for e in changes:
        change = s.CHANGES[e["role"]]
        text = (f'-- {e["cpp"]} SHA256 {e["code"][0]}\n-- {panel.HEADER} SHA256 {e["code"][1]}\n'
                f'def {change["ns"]}.program : Theseus.Program :=\natLoc := "{e["site"]}"')
        # Tiny placeholder bytes for native artifacts. Never invoke an importer.
        e.update(native=cov.digest(text.encode()),fixture=text)
    for e in entries[4:]:
        e["code"].append(changes[0]["code"][1])
        e["contract"][0]=changes[0]["contract"][0]
    return entries + changes


class Logic(unittest.TestCase):
    def test_full_reservations(self):
        import test_b1_coverage as schedule
        f = schedule.Coverage
        f.setUpClass()
        self.addCleanup(f.doClassCleanups)
        root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(subprocess, "Popen", side_effect=AssertionError("launch")))
        self.enterContext(patch.object(cov, "policies", return_value=f.policy))
        self.enterContext(patch.object(w.c, "search_roots", return_value=[root / "sdk"]))
        self.enterContext(patch.object(w, "environment", return_value={"LEAN_NUM_THREADS":"1"}))
        src = deepcopy(f.source)
        for p in [*static_inputs()[0], s.SELF, s.READER, str(w.SELF), str(w.AUDIT/"check.py")]:
            src["files"][p] = dict(sha256=digest(w.ROOT/p))
        release, snapshot, plan, review = f.paths
        lock, proposed = deepcopy((f.lock, f.plan))
        lock["snapshot"] = schedule.write(snapshot, dict(schema="theseus.b1-source/1",
            kind="git-objects", source=src, count=len(src["files"]), checks={},
            sourceSha256=cov.digest(cov.encode(src) + b"\n")))
        commands = s.jobs(root,src,True)
        self.assertEqual([c["keys"][0] for c in commands], f.series["specification"])
        slots = {k: j for st in proposed["stages"] for j in st["jobs"] for k in j["keys"]}
        for c in commands:
            slots[c["keys"][0]].update(c)
        def approve():
            lock["plan"] = schedule.write(plan, proposed)
            pin = schedule.write(review, lock)
            return s.approved(release, snapshot, plan, review, pin, root)
        self.assertEqual(approve(), (src,commands))
        slots[f.series["specification"][-1]]["argv"] = ["unrelated"]
        with self.assertRaisesRegex(ValueError, "reviewed specification command"):
            approve()

    def test_ordered_sources(self):
        rows = registrations()
        self.assertEqual(len(static_inputs()[0]),41)
        self.assertEqual([len(e["selected"]) for e in rows],[10,1,1,2,2,1,1,1])
        self.assertEqual(rows[4]["traces"],rows[5]["traces"])
        self.assertEqual(rows[5]["selected"][0]["theorem"],"TransferCheck.wrongInventory")
        self.assertEqual([x["selected"][0]["query"] for x in rows[6:]],
                         ["Test.counterexample start leak","Test.equivalent observations"])
        self.assertEqual([cov.digest(s.line(e["selected"])) for e in rows[6:]],
                         ["c8477af89f8e437e98f7d88eb6b9245294b4d033635a81fa727b9cf3e7b7e4e5",
                          "38bcc172cc1cff6bb93d262fbaf83af0dab14832e858b789fc72f93a89cf9d1b"])
        self.assertEqual([len(e["replay"])+1 for e in rows],[13,6,5,8,4,4,9,9])
        self.assertEqual(s.adjudicate(rows)["checked"],14)
        self.assertEqual(s.line(q for e in rows[6:] for q in e["selected"]),
                         (w.ROOT/panel.SUITE/"changes.expected").read_bytes())
        self.assertEqual(len({q["slot"]["slot"] for q in rows}),8)

    def test_registration_coverage(self):
        src = dict(commit="e"*40)
        root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        with patch.object(w.c,"search_roots",return_value=[root/"sdk"]), \
             patch.object(w,"environment",return_value=dict(PATH="/fixture")):
            jobs, covered = [], set()
            for e in registrations():
                job=s.bind(root,src,e)
                jobs.append(job)
                self.assertEqual(job["keys"],["slot/"+e["slot"]["slot"]])
                self.assertEqual(job["lane"],"independent")
                steps=list(s.steps(root/job["output"],e))
                for row in steps:
                    args = row["argv"]
                    if args[0]=="lean" and not Path(args[-1]).is_absolute():
                        covered.add(args[-1])
                    elif args[0]==s.CLI:
                        covered.add(args[2])
                        if not Path(args[3]).is_absolute():
                            covered.add(args[3])
                        if "--link" in args:
                            covered.add(args[args.index("--link")+1])
                self.assertEqual(job["argv"],["leanchecker","-v",*e["replay"],"Payload"])
                self.assertEqual([d["name"] for d in steps][-2:],["Payload","replay"])
                if e["role"] in s.CHANGES:
                    names=[d["name"] for d in steps]
                    self.assertTrue(set(s.COMMON).issubset(names))
                    self.assertNotIn("UniqueChangesAudit",names)
                    self.assertNotIn("UniqueWitness",names)
                    self.assertLess(names.index("UniqueBehavior"),names.index("write"))
                    for m in s.OWNED:
                        self.assertEqual(steps[names.index(m)]["argv"][-1],panel.SUITE+"/owned/"+m+".lean")
                    self.assertEqual(steps[names.index("write")]["argv"][-5:],
                        ["--link",panel.HEADER,"--include","examples/library","--write"])
            self.assertEqual(len({key([j["argv"],j["env"]]) for j in jobs}),8)
            trust={p.replace(".","/")+".lean" for p in panel.ENGINE}
            trust.add("lean-toolchain")
            metadata={panel.SUITE+"/"+n for n in ("replay.sh","check.sh","status.expected")}
            self.assertEqual(covered | trust | metadata, set(static_inputs()[0]))
            self.assertFalse(covered & (trust | metadata))

    def test_changed_query(self):
        files,mini=static_inputs()
        p=panel.SUITE+"/UniqueBodyEdit.lean"
        files[p]=files[p].replace(b".counterexample start leak",b".counterexample start done")
        with patch.object(s,"reviewed",return_value=files), patch.object(cov,"policies",return_value=(None,mini,None)):
            with self.assertRaisesRegex(ValueError,"selected ownership query"):
                s.inventory({})

    def test_distinguish(self):
        items = fixtures()
        for i, field, value in [(1,"native",key("wrong")), (5,"code",["wrong",items[4]["code"][1]]),
                                (2,"contract",["x","new"]), (6,"code",items[4]["code"]),
                                (3,"contract",items[1]["contract"])]:
            with self.subTest(i=i,field=field), self.assertRaisesRegex(ValueError,"fixed side"):
                s.adjudicate([dict(e,**{field:value}) if i==n else e for n,e in enumerate(items)])

    def test_survival_notice_permission(self):
        for i,j,edit in [(0,3,dict(checked=True,theorem="A")),
                         (3,1,dict(status="contractCounterexample")),
                         (4,0,dict(status="executionWitness")), (4,1,dict(checked=1))]:
            a=fixtures()
            a[i]["selected"][j].update(edit)
            with self.subTest(i=i), self.assertRaises(ValueError):
                s.adjudicate(a)

    def test_controls(self):
        a = fixtures()
        a[0]["claims"].remove("Debit.noWrongObservation")
        with self.assertRaisesRegex(ValueError, "wrong observation"):
            s.adjudicate(a)
        a = fixtures()
        a[7]["selected"] = [deepcopy(a[0]["selected"][5])]
        with self.assertRaisesRegex(ValueError, "equivalent control"):
            s.adjudicate(a)


class Reader(unittest.TestCase):
    def setUp(self):
        def mock(*args,**kwargs):
            guard = patch.object(*args,**kwargs)
            guard.start()
            self.addCleanup(guard.stop)
        mock(subprocess, "Popen", side_effect=AssertionError("launch"))
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.entries = fixtures()
        mock(s, "inventory", return_value=self.entries)
        mock(w.c, "default_prefix", return_value="tools")
        mock(w.c, "search_roots", return_value=[self.root/"sdk"])
        mock(w, "environment", return_value=dict(PATH="/fixture"))
        self.src, self.pin = dict(commit="e"*40), "f"*64
        self.jobs, self.stamps, self.dirs, self.data = [], [], [], []
        previous = None
        for i,e in enumerate(self.entries):
            job = s.bind(self.root,self.src,e,True)
            folder = self.root/job["output"]
            put(folder/"work/Payload.lean",s.payload(e))
            put(folder/"status.jsonl",s.line(q for rows in e["traces"].values() for q in rows))
            lo = i*1000+1
            hi = lo+900
            rows = []
            for j,d in enumerate(s.steps(folder,e)):
                n, obj = d["name"], d["artifact"]
                text = s.line(e["traces"].get(n,[]))
                if n in ("write","read"):
                    change = s.CHANGES.get(e["role"])
                    dec = change["ns"]+".program" if change else "Debit.program"
                    text = f"Checked {e['cpp']} as {dec} in {folder/obj}\n".encode()
                if n=="base-read":
                    text = f"Checked {panel.CPP} as Theseus.Library.Unique.programA in {panel.UNIQUE}\n".encode()
                if n in s.OWNED:
                    text = "".join(f"'{a}' does not depend on any axioms\n"
                                   if a=="TransferCheck.legalStart" else
                                   f"'{a}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                                   for a in e["prints"][n]).encode()
                if n=="replay":
                    text = "".join(f"replaying {m}\n" for m in reversed([*e["replay"],"Payload"])).encode()
                pin = None
                if obj:
                    data = e["fixture"].encode() if obj.endswith(".lean") else b"olean\x04\x01" + b"4.37.1\0" + n.encode()
                    pin = put(folder/obj,data)
                out=put(folder/"logs"/n/"stdout",text)
                err=put(folder/"logs"/n/"stderr",b"")
                rows.append(dict(d,startNs=lo+j*10,endNs=lo+j*10+5,exit=0,sha256=pin,stdout=out,stderr=err))
            rec = s.record(folder,e,job,self.pin,previous,lo,hi,rows)
            previous = put(folder/"receipt.json",cov.encode(rec))
            self.data.append(rec)
            self.dirs.append(folder)
            self.jobs.append(job)
            self.stamps.append(dict(command=key(job),startNs=lo,endNs=hi,exit=0,sha256=previous))

    def check(self):
        for i,r in enumerate(self.data):
            self.stamps[i]["sha256"] = put(self.dirs[i]/"receipt.json",cov.encode(r))
        return s.check(self.root,self.src,self.jobs,self.pin,self.stamps)

    def test_producer(self):
        target = self.root / "observed"
        target.mkdir()
        jobs = s.jobs(target, self.src, True)
        before = []
        for i, old in enumerate(self.dirs):
            destination = target / jobs[i]["output"]
            def invoke(step, stdout, stderr):
                name, artifact = step["name"], step["artifact"]
                if artifact and name != "read":
                    put(destination/artifact, (old/artifact).read_bytes())
                data = (old / "logs" / name / "stdout").read_bytes()
                stdout.write(data.replace(str(old).encode(), str(destination).encode()))
                return 0
            prior = before[-1] if before else None
            if prior:
                with self.assertRaisesRegex(ValueError, "preceding specification stamp"):
                    s.produce(target, self.src, jobs, self.pin, i, dict(prior, sha256="0"*64), invoke)
            before.append(s.produce(target, self.src, jobs, self.pin, i, prior, invoke))
        answer = s.check(target, self.src, jobs, self.pin, before)
        self.assertEqual(len(answer["arms"]), 8)
        self.assertFalse(answer["acceptance"])
        with self.assertRaisesRegex(ValueError, "reused specification output"):
            s.produce(target, self.src, jobs, self.pin, 0, None, invoke)

    def test_reject_before_launch(self):
        target = self.root / "rejected"
        target.mkdir()
        commands = s.jobs(target, self.src, True)
        bad = deepcopy(commands)
        bad[-1]["argv"][0] = "substitution"
        with self.assertRaisesRegex(ValueError, "approved specification series"):
            s.produce(target, self.src, bad, self.pin, 0, None, lambda *_: self.fail("invocation"))
        self.assertFalse(list(target.iterdir()))
        def fail(step, stdout, stderr):
            stderr.write(b"first failure")
            return 7
        with self.assertRaisesRegex(ValueError, "failed specification child"):
            s.produce(target, self.src, commands, self.pin, 0, None, fail)
        out = target / commands[0]["output"]
        self.assertFalse((out / "receipt.json").exists())
        self.assertEqual(json.loads((out/"failed.json").read_bytes())["steps"][0]["exit"], 7)

    def test_interrupted(self):
        target = self.root / "timeout"
        target.mkdir()
        commands = s.jobs(target,self.src,True)
        def stop(step, stdout, stderr):
            stdout.write(b"partial output")
            raise TimeoutError()
        with self.assertRaises(TimeoutError):
            s.produce(target,self.src,commands,self.pin,0,None,stop)
        out = target / commands[0]["output"]
        self.assertFalse((out/"receipt.json").exists())
        note = json.loads((out/"failed.json").read_bytes())
        self.assertEqual(note["error"], "TimeoutError")
        self.assertEqual((out/"logs"/note["pending"]["name"]/"stdout").read_bytes(), b"partial output")

    def test_mini(self):
        ans=self.check()
        self.assertFalse(ans["acceptance"])
        self.assertEqual([len(ans["arms"]),ans["checked"],ans["notices"]],[8,14,5])

    def modify_log(self,i,n,change):
        path=self.dirs[i]/"logs"/n/"stdout"
        raw=path.read_bytes()
        edited=change(raw)
        self.assertNotEqual(edited,raw)
        row, = [r for r in self.data[i]["steps"] if r["name"]==n]
        row["stdout"]=put(path,edited)

    def test_named_reports(self):
        ans=self.check()
        for i in (6,7):
            a=ans["arms"][i]["assumptions"]
            self.assertEqual(sum(map(len,a.values())),16)
            self.assertEqual(a["OwnedCorrect"]["TransferCheck.legalStart"],[])
            self.assertNotIn(b"depends on axioms",(self.dirs[i]/"status.jsonl").read_bytes())

    def test_illegal_axiom(self):
        self.modify_log(6,"OwnedCover",lambda b:b.replace(b"propext",b"sorryAx"))
        with self.assertRaisesRegex(ValueError,"invalid assumptions"):
            self.check()

    def test_wrong_assumption_root(self):
        self.modify_log(7,"OwnedCorrect",lambda b:b.replace(b"legalStart",b"wrongOwner",1))
        with self.assertRaisesRegex(ValueError,"legal start"):
            self.check()

    def test_mixed_stdout(self):
        path=self.dirs[7]/"status.jsonl"
        put(path,path.read_bytes()+(self.dirs[7]/"logs/OwnedProgram/stdout").read_bytes())
        with self.assertRaisesRegex(ValueError,"aggregate query"):
            self.check()

    def test_cross_arm(self):
        f=self.dirs[6]/"work/Payload.lean"
        put(f,b"import UniqueChangesAudit\n"+f.read_bytes())
        with self.assertRaisesRegex(ValueError,"payload source"):
            self.check()

    def test_header(self):
        e=self.entries[6]
        dest=self.dirs[6]/"work/DropProgram.lean"
        raw=dest.read_bytes().replace(panel.HEADER.encode(),b"fake.hpp")
        pin=put(dest,raw)
        # Even with a re-signed synthetic native record the linked input must agree.
        e["native"]=pin
        for row in self.data[6]["steps"]:
            if row["name"] in ("write","read"):
                row["sha256"]=pin
        with self.assertRaisesRegex(ValueError,"linked program input"):
            self.check()

    def test_wrong_supplement(self):
        raw=(self.dirs[6]/"logs/UniqueBodyEdit/stdout").read_bytes()
        self.modify_log(7,"UniqueEquivalent",lambda _:raw)
        with self.assertRaisesRegex(ValueError,"query log"):
            self.check()

    def test_order(self):
        self.jobs[0],self.jobs[1] = self.jobs[1],self.jobs[0]
        with self.assertRaisesRegex(ValueError,"specification job"):
            self.check()

    def test_short(self):
        self.jobs.pop()
        with self.assertRaisesRegex(ValueError,"shorter"):
            self.check()

    def test_link(self):
        self.data[6]["previous"] = self.stamps[0]["sha256"]
        with self.assertRaisesRegex(ValueError,"receipt"):
            self.check()

    def test_alias(self):
        f = self.dirs[4]/"work/Sample4.olean"
        (self.root/"aliased").hardlink_to(f)
        with self.assertRaisesRegex(ValueError,"aliased"):
            self.check()

    def test_copy_trace(self):
        log = self.dirs[2]/"logs/Sample2/stdout"
        raw = (self.dirs[1]/"logs/Sample1/stdout").read_bytes()
        put(log,raw)
        put(self.dirs[2]/"status.jsonl",raw)
        row, = [r for r in self.data[2]["steps"] if r["name"]=="Sample2"]
        row["stdout"] = digest(log)
        with self.assertRaisesRegex(ValueError,"query log"):
            self.check()

    def test_replay(self):
        log = self.dirs[3]/"logs/replay/stdout"
        self.data[3]["steps"][-1]["stdout"] = put(log,b"replaying Payload\n")
        with self.assertRaisesRegex(ValueError,"replay acknowledgements"):
            self.check()

    def test_visibility(self):
        self.data[1]["steps"][0]["env"]["LEAN_PATH"] = "/foreign"
        with self.assertRaisesRegex(ValueError,"child"):
            self.check()

    def test_child_interval(self):
        self.data[2]["steps"][2]["startNs"] = self.data[2]["startNs"]
        with self.assertRaisesRegex(ValueError,"step order"):
            self.check()

    def test_swap_translation(self):
        e = self.entries[2]
        put(self.dirs[1]/"work/DebitProgram.lean", e["fixture"].encode())
        for row in self.data[1]["steps"]:
            if row["name"] in ("write","read"):
                row["sha256"] = e["native"]
        with self.assertRaisesRegex(ValueError,"fixed native translation"):
            self.check()


if __name__ == "__main__":
    unittest.main()
