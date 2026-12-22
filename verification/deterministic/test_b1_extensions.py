"""Only synthetic data. No reservation release, repository scans, old readers, or subprocesses."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(Path.cwd() / "verification/deterministic")]


def prohibit(event, args):
    if event in ("subprocess.Popen", "os.system", "os.posix_spawn", "socket.connect"):
        raise AssertionError("non-static activity " + event)
    if event == "open" and str(args[0]).endswith("framework_accept_plan.py"):
        raise AssertionError("real selectors")


if __name__ == "__main__":
    sys.addaudithook(prohibit)

import b1_extensions as x
from b1_extensions import v, p, key
from b1_current_build import digest

PUBLIC = "sources orders ownership conditions exceptions collections owners contracts growth workers".split()
DUMMY = "c" * 64


def recipe():
    # Opaque, invented operands. Never use the repository plan or read campaign/case files in these tests.
    groups = {}
    for group, specs in x.BATCHES.items():
        calls = []
        for cmd, stream, variants, modules, reports, reject in specs:
            vals = [cmd, stream, "1:2", 3, variants, modules, reports, reject]
            calls.append("extension(" + ", ".join(map(repr, vals)) + ")")
        groups[group] = "[" + ", ".join(calls) + "]"
    return ("EXTENSIONS = {" + ", ".join(f"{k!r}: {a}" for k, a in groups.items()) +
            "}\nSLOT_RUN = 'synthetic'\ndef extension_observations(point):\n"
            f"    return point == '1:2' and source == '{DUMMY}'\n")


def dump(f, data):
    f.write_text(json.dumps(data, sort_keys=True))


def internal(stdout, status=0):
    return dict(status=status, stdout=stdout, stderr="")


class Tests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.src = dict(commit="f"*40, tree="d"*40)
        patchers = [
            patch.object(p.c, "policies", return_value=[dict(plan_sha256=DUMMY)]),
            patch.object(p, "steps", return_value=[dict(env={"THESEUS": "/fixture/cli"}, argv=["fake"])]),
        ]
        for stub in patchers:
            stub.start()
            self.addCleanup(stub.stop)

    def test_reservations_without_release(self):
        keys = ["legacy/extension-" + g for g in PUBLIC]
        self.assertEqual(x.KEYS, keys)
        reserved = {k: x.reservation(self.src, k.split("/")[1]) for k in keys}
        reserved["legacy/ordinary"] = p.reservation(self.src, "ordinary")
        reserved[x.b.KEY] = x.b.reservation(self.src)
        with patch.object(x, "sources"), patch.object(x, "_selectors", side_effect=AssertionError):
            rows = x.jobs(self.root, self.src, reserved)
            self.assertEqual([z["keys"] for z in rows], [[k] for k in keys])
            self.assertEqual(rows[0]["argv"], ["cargo","build","--locked","--manifest-path","fuzz/Cargo.toml",
                                                 "--example","proofs","--example","source_views"])
            self.assertFalse(any("EPHYRA_SEED" in z["env"] for z in rows))
            reserved[keys[1]]["policy"] = "drift"
            with self.assertRaises(ValueError):
                x.jobs(self.root, self.src, reserved)

    def test_nonliteral_or_drift(self):
        src = recipe()
        for g in PUBLIC:
            entries, script, d1 = x._selectors(src, g)
            self.assertEqual(len(entries), len(x.BATCHES[g]))
            self.assertEqual(bool(script), g == "sources")
            self.assertEqual(bool(d1), g == "orders")
        for change in [src.replace("'1:2'", "malicious()"), src.replace("'Wrong'", "''"),
                       src.replace("argument_orders --report-d1", "argument_orders"),
                       src.replace("program", "module").replace("point == '1:2'", "point == '4:0'")]:
            with self.assertRaises(ValueError):
                x._selectors(change, "orders")

    def test_guard_before_operands(self):
        job = x.bind(self.root, self.src, "growth")
        with patch.object(x, "sources"), patch.object(x.b, "bind", return_value={}), \
                patch.object(x, "_selectors", side_effect=AssertionError):
            with self.assertRaisesRegex(ValueError, "predecessor"):
                next(x.dispatch(self.root, self.src, job, DUMMY, {"schema": "unreviewed"}, {}, 50))

    def test_totals(self):
        all_counts = []
        for group, batches in x.BATCHES.items():
            result = {}
            for e in batches:
                n, native, reports, refused = x.totals(x.public(*e))
                result[e[0]] = dict(cases=n, native=native, reports=reports, rejected=refused,
                                    observations={"synthetic": n})
            data = x.summary(group, result)
            all_counts.append([data[k] for k in ("cases", "native", "reports", "rejected")])
            result[batches[0][0]]["rejected"] += 1
            if len(batches) > 1:
                result[batches[1][0]]["rejected"] -= 1
            with self.assertRaises(ValueError):
                x.summary(group, result)
        self.assertEqual([sum(c) for c in zip(*all_counts)], [102, 392, 529, 102])

    def test_command_denominators(self):
        self.assertEqual(sum(x.COMMANDS.values()), 175)
        for group, data in x.BATCHES.items():
            n = 2 + int(group in ("ownership", "owners"))
            for row in data:
                e = x.public(*row)
                script = e["script"][0]
                if script in ("slot_sites", "mixed_locals"):
                    n += 3     # draw plus two moved headers or batch plus its independent report
                elif script == "while_vcs":
                    n += 7     # two draws, batch, report, tamper, two kernel inventories
                else:
                    n += 2 + sum(bool(v.variant_plan(e, i, a)[2]) for a in e["variants"] for i in (0, 1))
            self.assertEqual(x.COMMANDS[group], n)

    def test_changed_layout_and_vc(self):
        entry = x.public(*x.BATCHES["growth"][0])
        self.assertEqual(v.variant_plan(entry, 1, "increment")[2:],
                         ([], ["Theseus.Applications.Growth.Iteration"], 0))
        e = x.public(*x.BATCHES["conditions"][-1])
        self.assertEqual(v.variant_plan(e, 0, "paint")[-2], ["OneBranch", "Short", "Weak"])
        self.assertEqual(v.variant_plan(e, 1, "paint")[-2], [])
        with self.assertRaises(ValueError):
            v.totals(dict(Clearing="", SlotUpdate="", Releasing=""))
        with self.assertRaises(ValueError):
            v.check_axioms("#print axioms f", "'X.f' depends on axioms: [sorryAx]", "X")
        with self.assertRaises(ValueError):
            v.parse('{"status":1,"status":0}')
        with self.assertRaises(ValueError):
            v.transcript(internal("", False))

    def test_condition_attempts(self):
        logs = dict(Clearing="", Releasing="", SlotUpdate="")
        for module, prefix, rule, rows in v.EXPECTED:
            for suffix, category, solved in rows:
                logs[module] += json.dumps({"attempt": prefix+"."+suffix, "class": category,
                                            "rule":"Theseus.Framework.VC."+rule, "closed":solved})+"\n"
        self.assertEqual(sum(n for _, n in v.totals(logs).values()), 19)
        logs["Clearing"] = logs["Clearing"].replace("false", "true", 1)
        with self.assertRaisesRegex(ValueError, "obligation"):
            v.totals(logs)

    def test_slot_failure_evidence(self):
        row = x.public(*x.BATCHES["sources"][1])
        dump(self.root/"input.json", [7])
        for m in row["modules"]:
            for ext in (".lean", ".olean"):
                f = self.root/"good"/(m.replace(".", "/")+ext)
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text("synthetic" if m != "Inspect" else "#print axioms a\n#print axioms b\n")
        def refresh(label):
            return [("stale-"+label,internal("Missing or stale translation file", 1)),
                    ("write-"+label,internal("")), ("fresh-"+label,internal(""))]
        lib, sel, *_ = [m.replace(".", "/") for m in row["modules"]]
        events = refresh("library") + refresh("numbers") + [(m, internal("")) for m in (lib, sel, "Program")]
        events.append(("Inspect",internal("".join(f"'Probe.{k}' does not depend on any axioms\n" for k in "ab"))))
        events.append(("kernel",internal("".join("replaying "+m+"\n" for m in row["modules"]))))
        for why in ("Source.size", "C++ site mismatch missing expression"):
            events.extend(refresh("library")+[(lib,internal("")),(sel,internal(why,1))])
        def verify(rows):
            (self.root/"events.jsonl").write_text("\n".join(map(json.dumps, rows))+"\n")
            v.check_slot(self.root, [7], row)
        verify(events)
        with self.assertRaisesRegex(ValueError, "phases"):
            verify(events[:-5])
        with self.assertRaisesRegex(ValueError, "rejection"):
            verify(events[:-1]+[(sel,internal("error: Source.size",1))])

    def test_scoped_and_exception_arms(self):
        tags = ["CXX-O0", "CXX-O2", "CLANGXX-O0", "CLANGXX-O2"]
        record = dict(spec=dict(histories=[[[1,2]]],exit=0), commands={k:internal("1 2\n") for k in tags},
                      native=[[[1,2]]]*4, complete_companion=False)
        self.assertEqual(v.extension_observations("scoped_clients", record, self.root, ""), "schedules")
        record["commands"][tags[-1]] = internal("2 1\n")
        with self.assertRaisesRegex(ValueError, "worker history"):
            v.extension_observations("scoped_clients", record, self.root, "")
        cmd = dict(fixed=internal("stop\n",5), search=internal("complete\nstop\n"), native=internal("7\n"*4))
        record = dict(spec=dict(native=7, output="stop"), strict=True, commands=cmd)
        self.assertEqual(v.extension_observations("exception_boundary", record, self.root, ""), "complete")
        cmd["fixed"]["status"] = 0
        with self.assertRaisesRegex(ValueError, "status"):
            v.extension_observations("exception_boundary", record, self.root, "")

    def test_renewal_frame_and_mixed_types(self):
        mixed = ("theorem client (n : Nat) : True := by cpp_client\n"
                 "theorem folded (n : Nat) : True := by cpp_series storage start push test end Campaign")
        v.check_invocation(mixed, True)
        with self.assertRaisesRegex(ValueError, "series"):
            v.check_invocation(mixed.replace("folded (n : Nat", "folded (n : Int"), True)
        goal = {"id":"renew.restore", "class":"footprint", "span":{"first":"case.cpp:1:2"},
                "assumptions":["a"], "resources":["b"],
                "goal":"cell γ a (b.generation + 1) owner γ a.block Storage.auto Ty.int 1 ⊢ "
                       "cell γ a b.generation owner γ a.block Storage.auto Ty.int 1"}
        text = json.dumps(dict(obligations=[goal], schema=1, remaining=1))+"\nerror: unsolved goals\n"
        v.renewal_rejection("Stale", text)
        with self.assertRaisesRegex(ValueError, "frame"):
            v.renewal_rejection("WithoutOwner", text)

    def test_cost_change(self):
        self.archive()
        self.rows[1]["startNs"] = 11
        dump(self.out/"commands.json", self.rows)
        with self.assertRaisesRegex(ValueError, "clock"):
            self.verify()

    def make_case(self, folder, index):
        case_dir = folder / f"case-{index}"
        case_dir.mkdir()
        entry = x.public(*x.BATCHES["orders"][0])
        control = "case.cpp:1:10: error: unsolved goals\ncase checkRight\n⊢ synthetic"
        out = [188, 188, 153, 153] if index == 0 else [153, 172, 172, 153]
        (case_dir / "case.cpp").write_text(f"synthetic\n{index}\n")
        pin = digest(case_dir / "case.cpp")
        commands = dict(fixed=internal("ok 153\n"), all=internal("complete\nok 153\nok 172\n"),
                        native=internal("".join(f"{item}\n" for item in out)), Wrong=internal(control, 1))
        for mod in [*entry["modules"], "Wrong"]:
            data = pin if mod == "Program" else "synthetic"
            logs = ""
            if mod == "Audit":
                data = "".join(f"#print axioms thm{i}\n" for i in range(6))
                logs = "".join(f"'Orders.thm{i}' does not depend on any axioms\n" for i in range(6))
            (case_dir / f"{mod}.lean").write_text(data)
            if mod != "Wrong":
                commands[mod] = internal(logs)
                (case_dir / f"{mod}.olean").write_bytes(b"synthetic"*20)
        vals = [index, 1, 2, 3, 4]
        row = dict(commands=commands, spec={"allowed":[153,172]},
                   case=dict(zip(v.STREAMS["argument_orders"].split(), vals)), point=["1:2", "3:0"][index],
                   digest=pin, native=out, outside=[] if index else [[0,188],[1,188]], omitted_order="case.cpp:1:10",
                   proof_digest=digest(case_dir/"Body.lean"), translation=digest(case_dir/"Program.lean"),
                   complete=True, stage="complete")
        dump(case_dir/"manifest.json", row)
        return pin

    def archive(self):
        entry = x.public(*x.BATCHES["orders"][0])
        self.job = x.bind(self.root, self.src, "orders")
        self.out = self.root/self.job["output"]
        folder = self.out/"tmp"/"example"
        folder.mkdir(parents=True)
        (folder / "theseus").write_text("synthetic-cli")
        self.folder = folder
        pin = self.make_case(folder, 0)
        self.make_case(folder, 1)
        dump(folder/"summary.json", dict(failed=False, report_d1=True, planned=[["1:2"], ["3:0"]],
                                        native_mismatches={"case-0":[[0,188],[1,188]]}, recorded_d1=["case-0"],
                                        passed=["case-1"], proof_passed=["case-0", "case-1"]))
        self.release = ("orders", [dict(**entry, seed=3, replay="1:2")], None,
                        dict(point="1:2", source=pin), digest(folder/"theseus"))
        stub = patch.object(x, "_release", side_effect=lambda *args: self.release)
        stub.start()
        self.addCleanup(stub.stop)
        self.params = self.root, self.src, self.job, DUMMY, {}, {}
        checker = "".join("replaying " + s + "\n" for s in entry["modules"])
        logs = ["", str(x.ROOT/".lake/build/lib/lean"), "0 1 2 3 4\n1 1 2 3 4\n", f"{folder}\n", checker, checker]
        rows = []
        stream = x.dispatch(*self.params, 10)
        spec = next(stream)
        try:
            for i, output in enumerate(logs):
                (self.out / f"regressions-{i}").mkdir()
                log = self.out / spec["log"]
                log.write_text(output)
                row = dict(**spec, exit=0, sha256=digest(log), startNs=10+3*i, endNs=12+3*i,
                           peakKiB=44, userUs=23, systemUs=7)
                rows.append(row)
                spec = stream.send(row)
        except StopIteration as done:
            self.assertEqual(done.value["mismatchedCases"], 1)
        else:
            self.fail("did not consume the complete command sequence")
        self.assertEqual(len(rows), len(logs))
        self.rows = rows
        dump(self.out / "commands.json", rows)
        self.params = self.root, self.src, self.job, DUMMY, {"observation":DUMMY}, {"observation":"1"*64}
        receipt = x.supervisor(*self.params, 10, 40)
        dump(self.out/"receipt.json", receipt)
        self.before = dict(startNs=10, endNs=40, command=key(self.job), exit=0, sha256=digest(self.out/"receipt.json"))

    def verify(self):
        return x.check(*self.params[:4], self.before, *self.params[4:])

    def test_order_archive(self):
        self.archive()
        out = self.verify()
        self.assertFalse(out["acceptance"])
        self.assertEqual(out["costs"]["childrenNs"], 12)
        decisions = out["result"]["batches"]["argument_orders --report-d1"]["orderDecisions"]
        self.assertEqual([a["matched"] for a in decisions], [False, True])
        self.assertEqual(decisions[0]["outside"], [[0,188],[1,188]])
        self.release[3]["source"] = "b"*64
        with self.assertRaisesRegex(ValueError, "discrepancy"):
            self.verify()

    def test_mutated_decision(self):
        self.archive()
        file = self.folder/"summary.json"
        values = v.obj(file)
        values["passed"].insert(0, "case-0")
        dump(file, values)
        with self.assertRaisesRegex(ValueError, "discrepancy"):
            self.verify()

    def test_mutated_commands(self):
        self.archive()
        self.rows[-1]["argv"][-1] = "Other"
        dump(self.out/"commands.json", self.rows)
        with self.assertRaisesRegex(ValueError, "command"):
            self.verify()

    def test_deleted_negative(self):
        self.archive()
        file = self.folder/"case-0"/"manifest.json"
        data = v.obj(file)
        data["commands"]["Wrong"]["stdout"] = "error: elaborator aborted"
        dump(file, data)
        with self.assertRaisesRegex(ValueError, "omitted"):
            self.verify()

    def test_archive_alias(self):
        self.archive()
        (self.out/"tmp"/"link").symlink_to(self.out/"tmp"/"example")
        with self.assertRaisesRegex(ValueError, "link"):
            self.verify()


if __name__ == "__main__":
    unittest.main()
