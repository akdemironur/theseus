"""Static descriptors and small in-memory mutations only. No releases, builds or jobs."""
import copy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(Path.cwd() / "verification/deterministic")]
import b1_publicroots as r


def disallow_process(event, args):
    if event in {"subprocess.Popen", "os.system", "os.exec", "os.posix_spawn", "os.fork"}:
        raise AssertionError(event)


class Roots(unittest.TestCase):
    def setUp(self):
        self.out = Path("/fake/out")
        self.prefix = Path("/fake/prefix")
        self.enterContext(patch.object(r.b, "prefix", return_value=self.prefix))
        self.enterContext(patch.object(r.b, "environment", return_value={"LEAN_NUM_THREADS": "1"}))
        self.enterContext(patch.dict(r.os.environ, {"PATH": "/fake/bin"}, clear=True))

    def test_names(self):
        self.assertEqual(r.KEYS, ["legacy/"+n for n in ("translations", "tutorial", "ordinary", "central-replay",
                                                       "synthetic-replay", "differential")])
        recipes = [r.steps(self.out, name) for name in r.NAMES]
        self.assertEqual(list(map(len, recipes)), [27, 5, 1, 3, 1, 2])
        calls = recipes[0][1:-2]
        for write, check in zip(calls[::2], calls[1::2], strict=True):
            a, b = write["argv"], check["argv"]
            self.assertEqual(a[-1], "--write")
            self.assertEqual(a[:3]+a[4:-1], b[:3]+b[4:])
            self.assertTrue(Path(a[3]).is_relative_to(self.out / "legacy-translations"))
            self.assertTrue(Path(b[3]).is_relative_to(r.ROOT / "Theseus"))
        self.assertTrue(all(x["env"]["PATH"].endswith("legacy-tutorial/tools") for x in recipes[1][2:]))
        self.assertEqual(recipes[3][2]["env"]["LEAN_NUM_THREADS"], "2")
        self.assertEqual(recipes[3][2]["argv"][-3:], ["--fresh", "-v", "tests.Audit"])
        self.assertEqual(recipes[-1][0]["env"]["EPHYRA_SEED"], "20261218")
        self.assertEqual(recipes[-1][1]["argv"][-1], "/fake/out/legacy-differential/000.log")
        self.assertNotIn("EPHYRA_SEED", recipes[2][0]["env"])
        for bad in ("maintenance", "current-build", "launch-build", "ordinary/extra"):
            with self.assertRaises(ValueError):
                r.steps(self.out, bad)

    def test_keys(self):
        src = dict(commit="1"*40)
        self.enterContext(patch.object(r.c, "policies", return_value=({"plan_sha256":"a"*64},)))
        slots = [r.reservation(src, n) for n in r.NAMES]
        self.assertEqual(len({r.key(k) for k in slots}), 6)
        for stage, slot in zip(r.NAMES, slots):
            value = dict(policy=r.key(["a"*64, stage]), revision=src["commit"], lane="serial")
            self.assertEqual(slot, dict(keys=["legacy/"+stage], lane="serial", revision=src["commit"],
                                        condition=None, policy=r.key([value])))
        with self.assertRaises(ValueError):
            r.reservation(src, "maintenance")

    def test_jobs(self):
        files = {p: {"sha256":v} for p,v in {r.SELF:"a"*64, r.b.SELF:"b"*64, **r.RECIPES}.items()}
        src = dict(commit="1"*40, files=files)
        self.enterContext(patch.object(r.c, "policies", return_value=({"plan_sha256":"c"*64},)))
        self.enterContext(patch.object(r, "__file__", str(r.ROOT / r.SELF)))
        self.enterContext(patch.object(r, "digest", side_effect=lambda p: files[str(p.relative_to(r.ROOT))]["sha256"]))
        slots = {"legacy/"+n:r.reservation(src,n) for n in r.NAMES}
        slots[r.b.KEY] = r.b.reservation(src)
        # Leave unrelated slots unresolved, even if a caller supplies extra entries.
        slots["slot/maintenance"] = {}
        jobs = r.jobs(self.out, src, slots)
        self.assertEqual([j["keys"][0] for j in jobs], r.KEYS)
        self.assertEqual(len({j["output"] for j in jobs}), 6)
        self.assertEqual(len({r.key([j["argv"],j["env"]]) for j in jobs}), 6)
        for k, v in (("revision","2"*40), ("policy","0"*64), ("lane","independent"),
                     ("keys", r.KEYS[:2]), ("condition", "external")):
            changed = copy.deepcopy(slots)
            changed[r.KEYS[0]][k] = v
            with self.assertRaises(ValueError):
                r.jobs(self.out, src, changed)
        files["scripts/framework_accept_plan.py"]["sha256"]="f"*64
        with self.assertRaises(ValueError):
            r.jobs(self.out, src, slots)

    def test_changed_log_bytes(self):
        steps = r.steps(self.out, "ordinary")
        wanted = {"000.log":r.c.digest(b"first\n")}
        with patch.object(Path, "read_bytes", return_value=b"first\n"):
            self.assertEqual(r.read_logs(self.out, steps, wanted), ["first\n"])
        with patch.object(Path, "read_bytes", return_value=b"first\r\n"):
            with self.assertRaisesRegex(ValueError, "log during check"):
                r.read_logs(self.out, steps, wanted)

    def test_schedule(self):
        steps = r.steps(self.out, "differential")
        hashes = {s["log"]: r.key(s) for s in steps}
        rows = [dict(**s, exit=0, startNs=2+i*20, endNs=20+i*20, userUs=7, systemUs=3, peakKiB=50+i,
                     sha256=hashes[s["log"]]) for i,s in enumerate(steps)]
        def verify(candidate):
            return r.commands(steps, candidate, hashes, 1, 42)
        costs = verify(rows)
        self.assertEqual([costs[k] for k in ("elapsedNs", "childrenNs", "peakChildKiB", "userUs", "systemUs")],
                         [41,36,51,14,6])
        for bad in (rows[::-1], rows[:-1], rows*2):
            with self.assertRaises(ValueError):
                verify(bad)
        for k, v in (("argv", ["scripts/check.sh"]), ("sha256", "c"*64), ("startNs", 19),
                     ("endNs", 43), ("userUs", False), ("systemUs", -1), ("peakKiB", 0.5),
                     ("exit", 1), ("env", {}), ("log", "000.log"), ("cwd", "/cached")):
            bad = copy.deepcopy(rows)
            bad[1][k] = v
            with self.assertRaises(ValueError, msg=k):
                verify(bad)

    def test_ordinary(self):
        text = "\n".join(["Audited 2 declarations and 3 C++ proof scripts", *r.ORDINARY])+"\n"
        rust = "".join(f"test result: ok. {p} passed; 0 failed; {i} ignored; 0 measured; {f} filtered out;\n"
                       for p,i,f in r.RUST)
        self.assertEqual(r.suite(text, 2, False)["rust"], [])
        self.assertEqual(r.suite(text+rust, 2, True)["rust"], r.RUST)
        for t, n, fuzz in ((text*2,2,False),(text,3,False),(text,2,True),(text+rust,2,False),
                           (text+rust.replace("55 passed","54 passed"),2,True)):
            with self.assertRaises(ValueError):
                r.suite(t,n,fuzz)

    def test_closure(self):
        mod = "Theseus.Framework"
        x = str(r.ROOT / ".lake/build/lib/lean/Theseus/Framework.olean")
        text = f"tests.Audit\t{self.out}/tests/Audit.olean\n{mod}\t{x}\n"
        ack = "replaying tests.Audit with --fresh"
        self.assertEqual(r.closure(text, {mod}, self.out, ack)["modules"], 2)
        for e, t, m in (({mod},text*2,ack), ({mod},text.replace(x,"/old"),ack),
                        ({mod,"Theseus.Applications.Other"}, text,ack), ({mod},text,ack*2)):
            with self.assertRaises(ValueError):
                r.closure(t,e,self.out,m)

    def test_rust_trace(self):
        text = "\n".join(["Audited 2 declarations and 3 C++ proof scripts", *r.ORDINARY])+"\n"
        rust = "".join(f"test result: ok. {p} passed; 0 failed; {i} ignored; {f} filtered out;\n"
                       for p,i,f in r.RUST).replace("ignored; ", "ignored; 0 measured; ")
        audit = "#print axioms One\n#print axioms Two\n"
        self.enterContext(patch.object(Path, "read_text", return_value=audit))
        self.enterContext(patch.object(r, "digest", return_value="e"*64))
        src = dict(files={"tests/Audit.lean":{"sha256":"e"*64}})
        good = [text+rust, r.COVERAGE]
        self.assertEqual(r.outcome("differential", good, {}, src, self.out)["claims"], 2)
        for bad in (["",r.COVERAGE], [text+rust,""], [text+rust+"test result: FAILED",r.COVERAGE]):
            with self.assertRaises(ValueError):
                r.outcome("differential", bad, {}, src, self.out)

    def test_imports(self):
        msg = "Regenerated and checked 1 library translations"
        sources = {p+".lean":r.key(p) for p,*_ in r.extra_imports()}
        hashes = {p.replace("/", "-"):v for p,v in sources.items()}
        sources["Library/One.lean"] = "b"*64
        self.assertEqual(r.translated(msg, sources, hashes)["modules"], 13)
        with self.assertRaises(ValueError):
            r.translated(msg, dict(sources, Other="d"*64), hashes)
        with self.assertRaises(ValueError):
            r.translated(msg*2, sources, hashes)
        hashes[next(iter(hashes))] = "0"*64
        with self.assertRaises(ValueError):
            r.translated(msg, sources, hashes)

    def test_distinct_controls(self):
        logs = ["", str(self.prefix), "/x", r.EXTERNAL, "\n".join(k for k,n in r.TUTORIAL.items() for _ in range(n))]
        self.assertTrue(r.tutorial(logs, self.prefix)["customFrame"])
        for i in (1,2,3,4):
            bad = logs.copy()
            bad[i] = ""
            with self.assertRaises(ValueError):
                r.tutorial(bad, self.prefix)
        self.assertTrue(r.outcome("synthetic-replay", [r.SMOKE], {}, {}, self.out)["synthetic"])
        with self.assertRaises(ValueError):
            r.outcome("synthetic-replay", [r.SMOKE+"\n"+r.SMOKE], {}, {}, self.out)


if __name__ == "__main__":
    sys.addaudithook(disallow_process)
    unittest.main()
