"""Adversarial ledger edits on synthetic provider and caller records. No proof is executed."""
from collections import Counter
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import framework_transfer_report as T

CASES = {"X": dict(shape="shape", family="family")}
ROLES = dict(helper=1, body=1, client=1, link=1, control=1, safety=1, witness=1)


def sample(failure=False, mode="first"):
    plan = dict(groups={"X": {}})
    rows = []
    for mod, role, deps in (("Helper", "helper", []), ("Provider", "body", ["Helper"]),
                            ("Caller", "client", []), ("Link", "link", ["Provider", "Caller"]),
                            ("Wrong", "control", ["Caller"]), ("Witness", "witness", []),
                            ("Safe", "safety", ["Link"])):
        level = "contract" if role in ("client", "control") else "interactive"
        status = "matched control" if role == "control" else "pass"
        plan["groups"]["X"][mod] = dict(role=role, level=level, imports=deps)
        if failure:
            status = {"helper": "unresolved obligation", "body": "blocked",
                      "link": "blocked", "safety": "blocked"}.get(role, status)
        row = dict(case="X", module=mod, status=status, level=level, role=role, family="family",
                   shape="shape", ledger=None if status == "blocked" else "digest",
                   complete_case=not failure, direct=role == "client",
                   automatic=not failure and role == "client" and mode == "first")
        if status == "blocked":
            row["blocked"] = deps[:1]
        rows.append(row)
    report = dict(records=rows, roles=dict(ROLES), outcomes=dict(Counter(r["status"] for r in rows)),
                  mode=mode, automatic_clients=int(not failure and mode == "first"), automatic_bodies=0,
                  planned=1, complete=int(not failure), groups=len(rows))
    return plan, report


class Scoring(unittest.TestCase):
    def verify(self, data, mode="first"):
        return T.score(*data, CASES, mode, ROLES)["X"]

    def test_positive(self):
        self.assertTrue(self.verify(sample())["Caller"]["automatic"])
        self.assertFalse(self.verify(sample(True))["Caller"]["automatic"])
        for mode in ("assisted", "recheck"):
            self.assertFalse(self.verify(sample(mode=mode), mode)["Caller"]["automatic"])

    def test_totals(self):
        for key, bad in (("automatic_clients", True), ("planned", 0), ("automatic_bodies", 1),
                         ("complete", 0), ("roles", {}), ("outcomes", {}), ("groups", 1)):
            data = sample()
            data[1][key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify(data)

    def test_units(self):
        for name, field, value in (("Provider", "level", "contract"), ("Caller", "direct", False),
                                   ("Wrong", "status", "pass"), ("Caller", "role", "helper"),
                                   ("Helper", "ledger", None), ("Safe", "complete_case", 1),
                                   ("Witness", "module", "Caller"), ("Link", "automatic", True)):
            data = sample()
            self.verify(data)[name][field] = value
            with self.subTest(name=name, field=field), self.assertRaises(ValueError):
                self.verify(data)

    def test_propagation(self):
        for name, field, value in (("Provider", "blocked", []), ("Safe", "blocked", ["Caller"]),
                                   ("Caller", "automatic", True), ("Link", "ledger", "fake")):
            data = sample(True)
            self.verify(data)[name][field] = value
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.verify(data)

    def test_separate_trials(self):
        for version, helpers in ((2, 539), (3, 540)):
            self.assertEqual(T.trial(version), f"v{version}-initial")
            self.assertEqual(T.VERSIONS[version], dict(T.H.ROLES, helper=helpers))
        for key in (True, 1, 3.0, 4, None):
            with self.assertRaisesRegex(ValueError, "unknown transfer protocol"):
                T.trial(key)

    def test_shared_providers(self):
        files = dict(TicketObserve=1, LagFresh=2, LagIncoming=3)
        self.assertEqual(T.shared_files(files, "dynamic", 3), dict(LagFresh=2, LagIncoming=3))
        self.assertEqual(T.shared_files(files, "dynamic", 2), files)
        for version in (2, 3):
            self.assertEqual(T.shared_files(files, "lifetime", version), files)
            self.assertEqual(T.shared_files(files, "array", version), {})
            with self.assertRaisesRegex(ValueError, "unknown physical provider"):
                T.shared_files(files, "paired", version)

    def test_hidden_work(self):
        for name in ("Provider", "Caller"):
            data = sample()
            new = "contract" if name == "Provider" else "interactive"
            self.verify(data)[name]["level"] = new
            data[0]["groups"]["X"][name]["level"] = new
            with self.assertRaises(ValueError):
                self.verify(data)


if __name__ == "__main__":
    unittest.main()
