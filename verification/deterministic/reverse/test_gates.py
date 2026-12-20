"""Synthetic records only. No checkout, generator, compiler or interpreter invocations."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2] / "scripts")]
import gates as g
from gates import b, digest
import framework_accept as driver

VERSIONS = {"g++": "gcc\ncopyright", "clang++-22": "clang\ntarget"}
DRAW, REPLAY = g.CASES


def sample(label):
    draws, generated = (8, 8) if label == DRAW else (0, 1)
    extra = "" if draws else "  replay point 20261218:0 passed\n"
    return f"""running 1 test
g++: gcc
clang++-22: clang
{g.CONTROL}
Reverse draws: {generated} distinct sources, 1 storage/call/extent combinations
ephyra: ok, {draws} tests passed ({draws} distinct, 0 discarded) in 123.4 ms, seed 20261218
{extra}
Lean incomplete node searches {generated}
Lean exact outcome sets 10
Lean rule hits {{"call": 20, "finish": {10+generated}}}
test reverse_slices ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 257 filtered out; finished in 1.23s
"""


class Reverse(unittest.TestCase):
    def test_reports(self):
        self.assertEqual(g.results(sample(DRAW), DRAW, VERSIONS)["native"], 72)
        report = sample(REPLAY).replace("test reverse_slices ... ", "").replace(
            "g++: gcc", "test reverse_slices ... g++: gcc")
        self.assertEqual(g.results(report, REPLAY, VERSIONS)["native"], 44)
        for old, new in [("point 20261218:0", "point 20261218:1"), ("  replay point", "  wrong"),
                         ("0 tests passed", "1 tests passed"), ("draws: 1", "draws: 0"),
                         ("0 discarded", "1 discarded"), ("seed 20261218", "seed 22"),
                         ("searches 1", "searches 2"), ('"finish": 11', '"finish": 10'),
                         ("1 passed;", "0 passed;"), ("identity reduction", "identity"),
                         ("reverse_slices", "returns"), ("clang", "other"),
                         ("  replay point", "  regressions: 1 stored input(s) replayed\n  replay point")]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                g.results(report.replace(old, new), REPLAY, VERSIONS)
        for text in (sample(DRAW) * 2, sample(REPLAY), sample(DRAW).split("Lean")[0]):
            with self.assertRaises(ValueError):
                g.results(text, DRAW, VERSIONS)

    def test_prerequisites(self):
        with TemporaryDirectory(dir=HERE) as tmp:
            src = Path(tmp)
            root, audit = src / "baseline", src / "audit"
            root.mkdir()
            audit.mkdir()
            plan = dict(stages=["current-build"]+[str(i) for i in range(65)], pending=[])
            hashes = {k: "pinned" for k in [*b.POLICY["pins"], b.DRIVER]}
            launch = b.POLICY["launch"]
            sources = [b.POLICY["sources"][launch], *b.POLICY["preservation"]["exported_sources"]]
            state = dict(plan=plan, pending=[], finished=True, machine={}, checkout=str(root),
                         revision=launch, launch=b.POLICY["canonical"], builds=[{}]*4,
                         sources=[dict(sha256=d) for d in sources],
                         pins={k: hashes[k] for k in b.POLICY["pins"]},
                         attempts=[dict(stage=s, path=f"{i:03}-{s}", status="ok", seal={}, result={},
                                        commands=[dict(code=0, wall_s=1)])
                                   for i, s in enumerate(plan["stages"])])
            b.save(root / "ledger.json", state)
            (audit / "check.log").write_text("Revalidated 66 previous stages, none counted as new runs.\n"
                "Validated 66/66 implemented stages.\nPending gates: none\n")
            receipt = dict(command=["python3", "-B", b.DRIVER, "check", str(root)],
                           cwd=str(src), environment=b.env(), ledger=digest(root / "ledger.json"),
                           check_ns=1, exit=0, log=digest(audit / "check.log"))
            args = src, root, audit, plan, hashes
            ctx = b.descriptor(state, hashes, plan, root, launch)
            proof = b.inventory(state, ctx, plan)
            analysis = {}
            for name in ("matched", "generated"):
                path = audit / (name + ".json")
                b.save(path, {})
                analysis[name] = digest(path)
            b.save(audit / "attempt.json", receipt)
            with self.assertRaises(ValueError):
                g.verified(*args)
            proof.update(receipt=receipt, analysis=analysis)
            b.save(audit / "verified.json", proof)
            self.assertEqual(g.verified(*args), state)
            for change in (dict(exit=1), dict(ledger="stale"),
                           dict(command=receipt["command"]+["--through", "tables"])):
                driver.write(audit / "attempt.json", dict(receipt, **change))
                with self.assertRaisesRegex(ValueError, "unrestricted check"):
                    g.verified(*args)
            driver.write(audit / "attempt.json", receipt)
            proof["gates"].pop()
            driver.write(audit / "verified.json", proof)
            with self.assertRaisesRegex(ValueError, "gates"):
                g.verified(*args)

    def test_step_readback(self):
        with TemporaryDirectory(dir=HERE) as tmp:
            dest = Path(tmp)
            folder = dest / DRAW
            for directory in ("target", "tmp", "regressions-0"):
                (folder / directory).mkdir(parents=True)
            binary = folder / "target/differential-test"
            binary.touch(mode=0o700)
            (folder / "000.log").write_text(f"     Running tests/differential.rs ({binary})\n"+sample(DRAW))
            ctx = dict(cwd=str(dest / "current"), cli=str(dest / "002-current-build/theseus"),
                       machine=dict(versions=VERSIONS))
            settings = dict(THESEUS=ctx["cli"], TMPDIR=str(folder / "tmp"),
                            EPHYRA_REGRESSIONS_DIR=str(folder / "regressions-0"),
                            CARGO_TARGET_DIR=str(folder / "target"), **g.CASES[DRAW])
            cmd = dict(argv=g.ARGV, cwd=ctx["cwd"], settings=settings, log="000.log",
                       code=0, started=1, wall_s=2, peak_kib=3)
            def check(command):
                driver.write(folder / "commands.json", [command])
                return g.execute(driver, ctx, dest, DRAW, False)
            self.assertEqual(check(cmd)["result"]["finished"], 18)
            for c in (dict(cmd, code=1), dict(cmd, argv=g.ARGV[:-1]), dict(cmd, cwd="elsewhere"),
                      *(dict(cmd, settings=dict(settings, **{k:"changed"})) for k in settings)):
                with self.assertRaises(ValueError):
                    check(c)
            (folder / "regressions-0/extra").touch()
            with self.assertRaisesRegex(ValueError, "regressions"):
                check(cmd)


if __name__ == "__main__":
    unittest.main()
