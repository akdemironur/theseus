"""Small synthetic controls for the B0 reader. No live runs or evidence writes."""
from pathlib import Path
from copy import deepcopy
import sys
import unittest
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
import baseline as b
import reconcile as r


class Baseline(unittest.TestCase):
    def setUp(self):
        self.stages = ["pins", "current-build", "tables"]
        self.attempts = [dict(path=f"{i:03}-{k}", stage=k, status="ok", commands=[dict(code=0)])
                         for i, k in enumerate(self.stages)]
        self.state = dict(finished=True, attempts=self.attempts)
        self.plan = dict(stages=self.stages)

    def test_public_policy(self):
        self.assertFalse(b.LOCATION_KEYS.intersection(b.load_policy()))
        with TemporaryDirectory() as tmp:
            fake = Path(tmp) / "record.json"
            fake.write_text("{}")
            with self.assertRaisesRegex(ValueError, "archived launch digest"):
                b.load_policy(fake)

    def test_replay_path_must_match_run_type(self):
        for continuation, path in [(True, None), (False, Path("/example"))]:
            with self.assertRaisesRegex(ValueError, "archived successor path"):
                r.analyze(None, {"continuation": continuation}, {}, None, successor=path)

    def test_missing_stage(self):
        b.accepted_prefix(self.state, self.stages, True)
        del self.attempts[1]
        with self.assertRaisesRegex(ValueError, "stage order"):
            b.accepted_prefix(self.state, self.stages, True)

    def test_prefix(self):
        self.attempts.pop()
        self.state["finished"] = False
        b.accepted_prefix(self.state, self.stages, False)
        with self.assertRaisesRegex(ValueError, "missing stages"):
            b.accepted_prefix(self.state, self.stages, True)

    def test_failed(self):
        self.attempts[0]["commands"][0]["code"] = 1
        with self.assertRaisesRegex(ValueError, "failed or unresolved"):
            b.accepted_prefix(self.state, self.stages, True)

    def test_pin(self):
        revision = b.POLICY["launch"]
        pins = {k: "valid" for k in b.POLICY["pins"]}
        sources = [b.POLICY["sources"][revision], *b.POLICY["preservation"]["exported_sources"]]
        header = dict(revision=revision, checkout="/example", launch=b.POLICY["canonical"],
                      pending=[], plan=self.plan, pins=pins.copy(), machine={},
                      sources=[dict(sha256=s) for s in sources], builds=[{}] * 4)
        args = (dict(pins, **{b.DRIVER: "driver"}), self.plan, Path("/example"), revision)
        b.descriptor(header, *args)
        header["pins"]["fuzz/Cargo.lock"] = "changed"
        with self.assertRaisesRegex(ValueError, "dependency pins"):
            b.descriptor(header, *args)
        header["pins"] = pins
        header["sources"][2]["sha256"] = "changed"
        with self.assertRaisesRegex(ValueError, "historical exports"):
            b.descriptor(header, *args)

    def test_stale_build(self):
        ctx = dict(builds=[{"sha256": "original"}])
        trial = b.execution(ctx, dict(stage="proof"), "a", [1], "ok", "seal")
        live = dict(gates=[trial], context=ctx, receipt=dict(check_ns=1, exit=0),
                    failures=[], continuation=None, analysis={})
        old = deepcopy(live)
        old["receipt"]["check_ns"] = 2
        b.compare(live, old)
        old["context"]["builds"][0]["sha256"] = "stale"
        with self.assertRaisesRegex(ValueError, "context"):
            b.compare(live, old)
        old["context"] = ctx
        old["receipt"]["exit"] = 1
        with self.assertRaisesRegex(ValueError, "check invocation"):
            b.compare(live, old)

    def test_duplicate(self):
        first = dict(stage="a", path="a", id="1")
        other = dict(stage="b", path="b", id="2")
        b.unique([first, other])
        for field in first:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "duplicate " + field):
                b.unique([first, dict(other, **{field:first[field]})])

    def test_generation_binding(self):
        case = dict(family="queue", n=4, k=1, shape=0)
        row = dict(point="1:0", family="queue", case=case, status="pass", source_sha256="cpp",
                   directory="000-queue", modules=["Open"], graph={}, files={}, record_sha256="data",
                   stages=[])
        case_plan = dict(case, source_sha256="cpp", spec_sha256="spec", structure_sha256="layout")
        wanted = {("queue", "1:0"): case_plan}
        record = dict(case_plan, automatic_client=True, point="1:0", audited=6, controls=1)
        def check(data):
            r.case_record(row, dict(id="case"), dict(kind="framework", input="/example"), data, wanted, 0)
        check(record)
        for field, value, reason in [("automatic_client", False, "client class"),
                                     ("source_sha256", "other", "generation/replay"),
                                     ("spec_sha256", "bad", "spec_sha256"),
                                     ("audited", 0, "missing audit")]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                check(dict(record, **{field:value}))


if __name__ == "__main__":
    unittest.main()
