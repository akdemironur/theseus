"""Small protocol tests. Synthetic commands never earn evidence in the runner."""
from argparse import Namespace
from contextlib import redirect_stdout
import io
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import framework_replay_parts as parts
import operations as ops
import predecessor as p
import replay_jobs as jobs
import runner
import test_framework_replay_parts as fixtures


class Operations(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()

    def journal(self, writing=False, retry=False):
        return runner.Journal(self.work, {"test": 1}, A.Tree(), writing=writing, repair=retry)

    def test_single(self):
        calls = []

        def produce(folder, writing):
            calls.append(writing)
            if writing:
                (folder / "artifact").write_text("correct")
            return dict(data=(folder / "artifact").read_text())

        def job(j):
            return ops.single(j, "resolver", dict(phase="test"), produce)
        root, last = job(self.journal(True))
        self.assertEqual((root, last), job(self.journal()))
        self.assertEqual(calls, [True, False, False])
        (root / "artifact").write_text("changed")
        self.assertRaisesRegex(ValueError, "stale artifact", job, self.journal())
        self.assertNotEqual(root, job(self.journal(True, True))[0])
        self.assertEqual(calls, [True, False, False, True, False])
        j = self.journal()
        self.assertEqual(last, job(j)[1])
        j.check_complete()

    def test_readback(self):
        j = self.journal(True)
        with self.assertRaisesRegex(ValueError, "independent readback"):
            ops.single(j, "bad", {}, lambda work, writing: dict(code=int(writing)))
        self.assertFalse(j.valid)
        self.assertEqual(self.journal().history["failed"], 1)

    def test_coverage(self):
        j = self.journal(True)
        ctx = dict(compatibility=dict(predecessor="test", inherited=38))
        stages = {label: {} for label in A.plan.STAGES[38:]}
        for stem, groups, n, m in [("", A.plan.REPLAY, 618, 3000), ("fresh-", A.plan.GROUPS, 96, 678)]:
            for i, group in enumerate(groups):
                qty = (n-len(groups)+1, m-len(groups)+1) if i == 0 else (1, 1)
                stages[stem+"replay-"+group] = dict(result=dict(cases=qty[0], modules=qty[1]))
            stages[stem+"aggregate"] = dict(result=dict(cases=n, modules=m))
        runner.coverage(A.plan, stages)
        with self.assertRaisesRegex(ValueError, "unverified dependency"):
            runner.completed(A, j, ctx, {k: dict(v, certificate="absent") for k, v in stages.items()})
        report = dict(complete=True, synthetic=True)
        with redirect_stdout(io.StringIO()):
            runner.finalize(self.work, j, report)
            runner.finalize(self.work, self.journal(), report)
            self.assertRaisesRegex(ValueError, "unrestricted", runner.finalize, self.work, self.journal(),
                                   dict(report, complete=False))
        for label in list(stages):
            missing = dict(stages)
            del missing[label]
            self.assertRaisesRegex(ValueError, "successor coverage", runner.coverage, A.plan, missing)
        stages["fresh-replay-guard"]["result"]["modules"] += 1
        self.assertRaisesRegex(ValueError, "modules", runner.coverage, A.plan, stages)

    def test_copy(self):
        src = self.work / "current"
        build = src / ".lake/build"
        build.mkdir(parents=True)
        (src/"header").write_text("source")
        (build/"library").write_text("binary")
        tree = A.Tree()
        state = dict(builds=[tree.snapshot(src)], sources=[tree.snapshot(src, sources=True)])
        other = self.work/"other"
        jobs.copy_source(A, self.work, other, tree, state, True)
        jobs.copy_source(A, self.work, other, tree, state, False)
        (other/".lake/build/library").write_text("stale")
        self.assertRaisesRegex(ValueError, "private build", jobs.copy_source,
                               A, self.work, other, tree, state, False)
        self.assertEqual((build/"library").read_text(), "binary")

    def test_replay_reservations(self):
        # Child high-water marks seen before imposing the extra outer watchdog.
        peaks = {"mini": 8571196, "guard": 1208280, "queue": 1209476, "list": 2739160,
                 "dynamic": 1215584, "ring": 1817824}
        tasks = []
        for family in reversed(peaks):
            reserved = jobs.replay_reservation(family)
            self.assertGreater(reserved*1024, peaks[family]+256*1024)
            tasks.append(Namespace(mib=reserved, inputs={"selection":{"family":family}}))
        order = [t.inputs["selection"]["family"] for t in sorted(tasks, key=jobs.replay_order)]
        self.assertEqual(order[:2], ["mini", "guard"])
        self.assertCountEqual(order, list(peaks))

    def test_aggregate(self):
        # Exercise the unmodified fresh root builder and validator. Only the
        # three Lean children are synthesized, with a two-case campaign.
        f = fixtures.Parts()
        self.addCleanup(f.doCleanups)
        f.setUp()
        f.run_parts()
        r = f.r
        (f.src/"verification").mkdir()
        shutil.copyfile("verification/draws.tsv", r.MANIFEST)
        base = Path(f.path)
        for mod in ["Init", "Theseus.Syntax"]:
            dest = base / Path(*mod.split(".")).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(mod)
        root = self.work/"checked"
        parts.merge(f.src, f.root, f.partial, root, 2.0, f.path)
        done = {"replay-dev": self.work}
        driver = Namespace(plan=Namespace(REPLAY=["dev"]))
        out = self.work/"fresh"
        out.mkdir()
        args = Namespace(out=out, reports=[root], require_launch=False, require_framework=False,
                         prepare_only=False)
        report = dict(parts.base(r, f.path), mode="fresh", seconds=1800)

        def mock(log, cmd, env, args, stages):
            scratch = args.out/"root"
            if log.name == "compile.log":
                (scratch/"GeneratedAudit.olean").write_text("sample")
                lines = []
            elif log.name == "closure.log":
                lines = [f"{file.stem}\t{file}" for file in scratch.glob("*.olean")]
                lines += [f"Init\t{base}/Init.olean", f"Theseus.Syntax\t{base}/Theseus/Syntax.olean"]
            else:
                lines = ["replaying GeneratedAudit with --fresh"]
            log.write_text("\n".join(lines)+"\n")
            stages.append(dict(log=log.name, log_sha256=r.digest(log), command=list(map(str, cmd)),
                               status=0, wall_s=0.1, peak_kib=8))
            return lines

        with patch.object(r, "invoke", mock):
            r.fresh(args, dict(LEAN_PATH=f.path), report)
        r.write(out/"summary.json", report)
        verify = lambda: jobs.aggregate_receipt(driver, f.src, "aggregate", done, out, f.path)
        self.assertGreater(verify()["closure"], 2)
        (out/"root/Shadow.olean").write_text("foreign")
        self.assertRaisesRegex(ValueError, "staged module", verify)
        (out/"root/Shadow.olean").unlink()
        for field, value in [("seconds", 1810), ("complete", False), ("closure", []), ("fresh", False)]:
            r.write(out/"summary.json", dict(report, **{field: value}))
            self.assertRaises(ValueError, verify)
        report["stages"][2]["command"].remove("--fresh")
        r.write(out/"summary.json", report)
        self.assertRaisesRegex(ValueError, "child receipt", verify)


if __name__ == "__main__":
    A = p.load(sys.argv.pop(1))
    unittest.main()
