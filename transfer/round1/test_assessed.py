"""Deterministic attribution controls on the public sources. No proof or native campaign."""
from collections import Counter
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest

import assessed as A
from assist import write_case
from attempt import claims
from inputs import E, HERE, identifier, materialize, read, write


def fixture(root):
    initial, assisted = root / "first", root / "assisted"
    (initial / "proofs").mkdir(parents=True)
    (assisted / "proofs").mkdir(parents=True)
    materialize(initial / "sources")
    shutil.copytree(initial / "sources", assisted / "sources")
    cases = read(initial / "sources/cases.json")["cases"]
    plan, updated = {}, {}
    for case in cases:
        key = case["id"]
        folder = initial / "proofs" / key
        folder.mkdir()
        plan[key] = {}
        for mod, text in claims(case["family"], case["answer"]).items():
            (folder / (mod + ".lean")).write_text(text)
            role = case["groups"][mod]["role"]
            plan[key][mod] = E.DIRECT.get(role, "interactive")
        updated[key] = write_case(initial / "proofs", assisted / "proofs", case, plan[key])
    write(initial / "proofs/plan.json", plan)
    write(assisted / "proofs/plan.json", updated)
    old, new = E.inventory(initial), E.inventory(assisted)
    if {k: identifier(v) for k, v in old.items()} != read(HERE / "initial.json"):
        raise ValueError("fixture differs from the original round")
    return cases, old, new


def synthetic_rows(cases, attempt):
    # In-memory metadata for negative tests, never a stage ledger.
    rows = []
    for case in cases:
        key = case["id"]
        for mod, unit in attempt["groups"][key].items():
            role = unit["role"]
            control = role == "control"
            row = dict(case=key, family=case["family"], shape=case["shape"], module=mod,
                       direct=role == "client", automatic=False, complete_case=True, role=role,
                       level=unit.get("level"), ledger="synthetic", residuals=int(control),
                       status="matched control" if control else "pass")
            if control:
                row["stage"] = "proof"
            rows.append(row)
    return dict(records=rows, mode="assisted", complete=len(cases), planned=len(cases),
                groups=len(rows), round="v1-initial", automatic_clients=0, automatic_bodies=0,
                roles=dict(Counter(r["role"] for r in rows)),
                outcomes=dict(Counter(r["status"] for r in rows)))


class Attribution(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.cases, cls.old, cls.new = fixture(cls.root)
        cls.public = A.providers(HERE / "assisted")
        cls.sample = next(c for c in cls.cases if c["id"] == "PairedFixed")

    def compare(self, case, units):
        A.compare_case(case, self.old["groups"][case["id"]], units,
                       self.root / "first", self.root / "assisted", self.public)

    def test_public(self):
        for c in self.cases:
            self.compare(c, self.new["groups"][c["id"]])
        rows = synthetic_rows(self.cases, self.new)
        A.rows_for(self.cases, self.new, rows)
        stats = A.provider_costs(self.cases, self.new)
        files = [E.effort(p) for group in self.public.values() for p in group.values()]
        self.assertEqual(stats["case_files"]["byte_distinct"], A.charged(files)["byte_distinct"])
        for key in ("files", "tokens", "lines"):
            diff = stats["claim_files"]["expanded"][key] - stats["case_files"]["expanded"][key]
            common = A.charged([E.effort(p) for p in self.public["shared"].values()])
            self.assertEqual(diff, 9 * common["expanded"][key])

    def test_prior(self):
        receipt = {"inputs.json": "input", "summary.json": "output"}
        attempt = dict(self.new, previous=receipt)
        A.linked(self.old, attempt, receipt)
        for key in ("previous", "sources"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "prior or frozen"):
                A.linked(self.old, dict(attempt, **{key: {}}), receipt)

    def test_guardrails(self):
        for key, value in [("planned", 38), ("groups", 0), ("complete", 38),
                           ("automatic_clients", 1), ("mode", "first"), ("outcomes", {}),
                           ("roles", {})]:
            rows = synthetic_rows(self.cases, self.new)
            rows[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                A.rows_for(self.cases, self.new, rows)
        for role, key, value in [("body", "level", "specifications"), ("helper", "role", "contract"),
                                 ("client", "automatic", True), ("control", "status", "pass"),
                                 ("control", "stage", "audit"), ("control", "residuals", 2),
                                 ("link", "status", "blocked"), ("witness", "shape", "changed"),
                                 ("safety", "complete_case", False), ("body", "direct", True)]:
            rows = synthetic_rows(self.cases, self.new)
            row = next(r for r in rows["records"] if r["role"] == role)
            row[key] = value
            with self.subTest(role=role, key=key), self.assertRaises(ValueError):
                A.rows_for(self.cases, self.new, rows)
        rows = synthetic_rows(self.cases, self.new)
        rows["records"][-1] = rows["records"][0]
        with self.assertRaisesRegex(ValueError, "denominator"):
            A.rows_for(self.cases, self.new, rows)

    def test_plan_changes(self):
        units = self.new["groups"][self.sample["id"]]
        for module, key, value in [("Caller", "level", "interactive"), ("TicketBody", "role", "helper"),
                                   ("TicketBody", "type", "True"), ("LagBody", "level", "lemmas"),
                                   ("LagFresh", "level", "lemmas"), ("Wrong", "expect", []),
                                   ("Caller", "imports", ["TicketBody"])]:
            changed = deepcopy(units)
            changed[module][key] = value
            with self.subTest(module=module, key=key), self.assertRaises(ValueError):
                self.compare(self.sample, changed)
        changed = deepcopy(units)
        changed["TicketBody"]["imports"] = ["TicketModel", "Library"]
        changed["TicketBody"]["closure"] = ["Library", "TicketModel"]
        with self.assertRaisesRegex(ValueError, "unused helper"):
            self.compare(self.sample, changed)

    def test_source(self):
        units = self.new["groups"][self.sample["id"]]
        for mod in ("Caller", "Safety", "Link", "Witness", "LagFresh", "Wrong", "TicketModel"):
            path = self.root / "assisted" / units[mod]["input"]
            saved = path.read_bytes()
            try:
                path.write_bytes(saved.replace(b"(_testW :", b"(testW :") if mod == "Caller"
                                 else saved + b"\n")
                with self.subTest(mod=mod), self.assertRaisesRegex(ValueError, "source drift"):
                    self.compare(self.sample, units)
            finally:
                path.write_bytes(saved)


if __name__ == "__main__":
    unittest.main()
