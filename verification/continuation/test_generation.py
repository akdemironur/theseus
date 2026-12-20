"""Dynamic handoff, dependency and comparison controls. No generated inputs or builds."""
from argparse import Namespace
from copy import deepcopy
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import campaign_bench
import generation
import predecessor as p
import runner


class Campaigns(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()

    def test_boundaries(self):
        self.assertEqual(A.plan.STAGES[31], "stress")
        stages = {label: {} for label in A.plan.STAGES[p.EARLY:]}
        for stem, groups, n, m in [("", A.plan.REPLAY, 618, 3000), ("fresh-", A.plan.GROUPS, 96, 678)]:
            for i, group in enumerate(groups):
                qty = (n-len(groups)+1, m-len(groups)+1) if i == 0 else (1, 1)
                stages[stem+"replay-"+group] = dict(result=dict(cases=qty[0], modules=qty[1]))
            stages[stem+"aggregate"] = dict(result=dict(cases=n, modules=m))
        runner.coverage(A.plan, stages, p.EARLY)
        self.assertRaisesRegex(ValueError, "ineligible", runner.coverage, A.plan, stages, p.PILOT)
        self.assertRaises(ValueError, runner.coverage, A.plan, stages, 38)
        for k in A.plan.STAGES[32:38]:
            missing = dict(stages)
            del missing[k]
            self.assertRaises(ValueError, runner.coverage, A.plan, missing, 32)

    def test_order(self):
        journal = runner.Journal(self.work, {}, A.Tree(), writing=True)
        tasks = generation.leaves(A, journal, self.work, "ctx", "frozen")
        seeds = [generation.task(A, journal, self.work, "ctx", "proof-"+s, generation.SEED_MIB)
                 for s in A.plan.SEEDS]
        queue = generation.order([*tasks.values(), *seeds])
        self.assertEqual(queue[0].name, "proof-20261219")
        self.assertEqual(len({t.name for t in queue}), 16)
        self.assertTrue(all(t.mib >= 10240 for t in seeds))
        self.assertEqual(len({t.name for t in generation.leaves(A, journal, self.work,
                                                               "ctx", "fresh").values()}), 13)
        self.assertRaises(ValueError, generation.task, A, journal, self.work, "ctx", "frozen",
                          4096, {"missing-task": (Namespace(path=self.work), {})})

    def test_rss_retry(self):
        j = runner.Journal(self.work, {}, A.Tree(), writing=True)
        def sample():
            return generation.leaves(A, j, self.work, "ctx", "sample")
        tasks = sample()
        name = tasks["selected-list"].name
        j.finished[name, 0] = dict(kind="failed", result={"metrics": {"status": "rss"}})
        retry = {key: t.for_attempt(j) for key, t in sample().items()}
        self.assertEqual(retry["selected-list"].mib, 12288)
        self.assertEqual(retry["selected-list"].seconds, tasks["selected-list"].seconds)
        self.assertEqual(retry["guard"].mib, tasks["guard"].mib)

    def test_process_local_pages(self):
        for label in ("sample-reference", "sample-launch", "fresh", "frozen", "sample"):
            self.assertFalse(generation.base_pages(label))
        self.assertTrue(generation.base_pages("sample.selected-mini"))
        self.assertTrue(generation.base_pages("proof-20261218"))
        before = next(x for x in Path("/proc/self/status").read_text().splitlines()
                      if x.startswith("THP_enabled:"))
        cmd = """
import subprocess, sys
sys.path.insert(0, sys.argv[1])
import generation
generation.disable_huge_pages()
print(subprocess.check_output(["grep", "THP_enabled", "/proc/self/status"], text=True).split()[-1])
"""
        result = subprocess.check_output([sys.executable, "-I", "-B", "-c", cmd,
                                         str(generation.HERE.parent)], text=True)
        self.assertEqual(result.strip(), "0")
        self.assertIn(before, Path("/proc/self/status").read_text().splitlines())

    def test_reference_drift(self):
        folder = self.work/"previous"
        old = dict(revision="bebc6351b07ac5e609949b1abbfacaddd03a37f6", root="original", sha256={})
        ctx = dict(system="system", compatibility="ledger", output=str(self.work/"now"),
                   infrastructure=dict(old, revision="tuned"))
        previous = dict(ctx, infrastructure=old, output=str(folder))
        self.assertRaisesRegex(ValueError, "reference infrastructure",
                               campaign_bench.compatible, previous, ctx, folder)
        with patch.object(p, "key", return_value="71cb2aaa922615856bc2e122153bd9edf3287a71f1a874e5e4f4e549a58b31a4"):
            campaign_bench.compatible(previous, ctx, folder)
            for k in ("system", "compatibility", "output"):
                self.assertRaises(ValueError, campaign_bench.compatible,
                                  dict(previous, **{k: "changed"}), ctx, folder)
            for k in ("revision", "root"):
                broken = dict(previous, infrastructure=dict(old, **{k:"changed"}))
                self.assertRaises(ValueError, campaign_bench.compatible, broken, ctx, folder)

    def test_launch_changes(self):
        folders = [self.work/"before", self.work/"after"]
        base = [{"case": {"family": "fifo"}, "native": [0]*4, "controls": ["wrong"]}]
        def run(changed):
            for folder, rows in zip(folders, (base, changed)):
                folder.mkdir(exist_ok=True)
                (folder/"results.json").write_bytes(p.encode(rows))
            r = Namespace(case_plan=lambda _: ({"kind":"launch"}, list(range(16))),
                          files=lambda *_: {"files":{"Client":{"source_sha256":"pass", "olean_sha256":"OK"}}})
            with patch.object(A.plan, "legacy_run", lambda folder: folder), \
                    patch.object(campaign_bench.parts, "frozen", return_value=r):
                return campaign_bench.launch_comparison(A, self.work, *folders)
        self.assertEqual(run(base)["differing_objects"], 0)
        self.assertIn("fifo", run([dict(base[0], native=[1]*4)])["native_changes"])
        self.assertRaises(ValueError, run, [dict(base[0], controls=[])])
        self.assertRaises(ValueError, run, [dict(base[0], case={"family": "wrong"})])

    def test_graph(self):
        j = runner.Journal(self.work, {}, A.Tree(), writing=True)
        stages = []
        batches = []
        cli = self.work/"original"

        def record(journal, label, tasks, env, workers, lease):
            batches.append(label)
            result = {}
            for t in tasks:
                self.assertEqual(env, A.environment())
                trial, _ = j.lookup(t.name, t.inputs)
                row = dict(coverage=t.name)
                (trial.path/"test").write_text(t.name)
                j.finish(trial, "ok", row)
                result[t.name] = trial, row
                if label.startswith("combine-"):
                    self.assertEqual(len(t.inputs["dependencies"]), 13)
                    self.assertEqual(workers, 1)
                else:
                    self.assertFalse(t.inputs["dependencies"])
            return result

        def serial(name, deps):
            self.assertEqual(name, "proof-report")
            self.assertEqual(deps, stages)
            stages.append(name)

        def register(name, folder, coverage):
            self.assertEqual(name, coverage)
            stages.append(name)
        with patch.object(generation.dispatch, "dispatch", side_effect=record):
            generation.generate(A, j, cli, "test", 3, -1, register, serial)
        self.assertEqual(stages, A.plan.STAGES[32:38])
        self.assertEqual(batches, ["generation-fixed", "combine-frozen", "generation-fresh", "combine-fresh"])
        self.assertEqual(len(j.seen), 31)
        j.check_complete()

    def test_unapproved_job(self):
        for name in ("proof-unknown", "proof-report", "fresh.", "sample.", "frozen.missing",
                     "fresh.selected-wrong", "frozen", "launch"):
            self.assertRaises(ValueError, generation.driver, A, name, [])
        for seed in A.plan.SEEDS:
            label = "proof-" + seed
            self.assertEqual(generation.driver(A, label, [])(Namespace(execute=str)), label)
            self.assertRaises(ValueError, generation.driver, A, label, ["unexpected"])

    def test_bench_difference(self):
        original = ({"report": {"totals": {"controls": 4}}}, {"queue": {"Proof": "p"}},
                    {"queue": [1]*4, "fifo": [1]*4})

        def compare(new):
            with patch.object(campaign_bench, "comparison", side_effect=[original, new]):
                return campaign_bench.compare(A, self.work, self.work, self.work)
        self.assertFalse(compare(original)["native_changes"])
        changed = deepcopy(original)
        changed[0]["report"]["totals"]["controls"] -= 1
        self.assertRaises(ValueError, compare, changed)
        changed = deepcopy(original)
        changed[2]["queue"][0] = 2
        self.assertRaises(ValueError, compare, changed)
        changed = deepcopy(original)
        changed[2]["fifo"][0] = 2
        self.assertIn("fifo", compare(changed)["native_changes"])


if __name__ == "__main__":
    A = p.load(sys.argv.pop(1))
    unittest.main()
