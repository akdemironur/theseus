"""Invented metadata only. No provider files, proof environments or random inputs."""
from copy import deepcopy
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import Mock, patch

s = runpy.run_path(str(Path(__file__).with_name("selection.py")))
LIBS, LOOPS, SLOTS, CLIENT = (s[k] for k in ("LIBS", "LOOPS", "SLOTS", "CLIENT"))


def h(obj):
    return sha256(json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def bundle(label, fields):
    return {k: h([label, k]) for k in fields.split()}


def history():
    _, panel, public_cases = s["public"]()
    keys = {k: [f"{k}-{i}" for i in range(n)] for k, n in panel["historical_rows"].items()}
    keys.update(comparison=sorted({r[0] for r in panel["cases"]}), public=sorted(public_cases),
                generated=[f"row-{i}" for i in range(309)], predecessors=["old"], providers=["known"], otherSeen=[])
    prior = {pop: [dict(key=k, family="development", fingerprints=bundle(k, s["PRINTS"])) for k in names]
             for pop, names in keys.items()}
    prior["generated"][-1]["fingerprints"] = prior["generated"][0]["fingerprints"]
    return prior


PRIOR = history()


def proposal():
    contract = {k: h(k) for k in LIBS[:2]}
    people = dict(client="client", selector="selector", verifier="prover", team=["client", "prover", "selector"])
    pool = {k: dict(external=[h(k+"-origin")], fallback=h(k+"-self")) for k in SLOTS}
    pool[LIBS[0]]["external"].insert(0, h("earlier"))
    pool[LIBS[2]]["external"] = []
    p = dict(schema="theseus.transfer.selection/1", matrix=s["MATRIX"], panel=s["PANEL"], pool=pool,
             actors=people, contracts=contract, script=s["SCRIPT"], families=["a", "b"],
             exclusions=deepcopy(PRIOR), lock=bundle("lock", s["LOCK"]))
    events, cases = [], {}

    def add(kind, data):
        events.append(dict(kind=kind, evidence=h(len(events)), data=deepcopy(data)))

    script = dict(author="client", contracts=contract, script=p["script"], allowed=p["lock"]["visibleInputs"])
    add("contracts", contract)
    add("script", script)
    add("publication", h(p))
    add("public-score", dict(engine=p["lock"]["engine"], stack="miss"))
    for i, slot in enumerate(SLOTS):
        origins = pool[slot]["external"]
        for n, origin in enumerate(origins or [pool[slot]["fallback"]]):
            name = f"example-{i}-{n}"
            c = dict(id=name, slot=slot, ordinal=n, origin=origin, author="outside" if origins else "prover",
                     selfAuthored=not origins, family=slot if i < 3 else "aabb"[i-3],
                     fingerprints=bundle(name, s["PRINTS"]), contract=contract.get(slot, h(name)),
                     oracle=h(name+"-oracle"), oracleAuthor="oracle", specAuthor="model",
                     review=h(name+"-review"), checks=dict.fromkeys(s["CHECKS"].split(), True))
            if i == n == 0:
                c["fingerprints"]["normalized"] = PRIOR["predecessors"][0]["fingerprints"]["normalized"]
                add("inspect", c)
                add("reject", dict(candidate=h(c), reasons=["same-normalized"]))
            else:
                add("inspect" if origins else "author", c)
                add("select", dict(candidate=h(c), reasons=[]))
                cases[slot] = c
    cases[CLIENT] = dict(**script, id="joint", providers=[cases[k]["id"] for k in LIBS[:2]],
                         fingerprints=bundle("joint", s["PRINTS"]), oracle=h("joint-oracle"), oracleAuthor="oracle")
    add("instantiate", cases[CLIENT])
    for slot, case in cases.items():
        if slot in LIBS:
            role = "specification-only"
            extra = bundle(slot, "header consumer caller boundaryCaller")
        elif slot in LOOPS:
            role = "domain-assisted"
            extra = dict(laws=h(slot), author="prover", auditor="independent", audit=h(slot+"-audit"),
                         noInvariant=True, noTransition=True)
        else:
            role, extra = "contract-only", script
        add("inputs", dict(slot=slot, candidate=h(case), firstClass=role, frozen=bundle(slot, s["INPUTS"]),
                           extra=extra))
    add("retain", {k: v["id"] for k, v in cases.items()})
    add("failure", dict(slot=LIBS[0], id=cases[LIBS[0]]["id"], stage="import", record=h("failure")))
    return dict(policy=p, events=events)


def seals(doc):
    tail = policy = h(doc["policy"])
    for row in doc["events"]:
        row["previous"] = tail
        tail = h(row)
    return policy, tail


def validate(doc):
    return s["validate"](doc, *seals(doc))


class Selection(unittest.TestCase):
    def test_report(self):
        report = validate(proposal())
        self.assertEqual(report["transferCredit"], 0)
        self.assertEqual(list(report["denominator"]), SLOTS + [CLIENT])
        self.assertEqual(report["denominator"][LIBS[0]], report["failures"][0]["id"])
        self.assertEqual(report["rejected"], [dict(id="example-0-0", reasons=["same-normalized"])])
        self.assertEqual(report["selfAuthored"], ["example-2-0", "joint"])
        self.assertEqual(report["stackReport"], "miss")

    def test_lock_agreement(self):
        doc = proposal()
        pin = h(doc["policy"]["lock"])
        result = s["validate"](doc, *seals(doc), pin)
        self.assertEqual(result["lockSha256"], pin)
        # Recompute the policy and journal seals after changing one role.
        # The previously reviewed public Git lock must still reject it.
        doc["policy"]["lock"]["priority"] = h("different")
        doc["events"][2]["data"] = h(doc["policy"])
        self.assertNotEqual(validate(doc)["lockSha256"], pin)
        with self.assertRaisesRegex(ValueError, "public Git lock"):
            s["validate"](doc, *seals(doc), pin)

    def test_overlap(self):
        for pop in ["comparison", "preservation", "development", "generated", "public",
                    "predecessors", "providers", "selected", "rejected"]:
            for field in s["PRINTS"].split():
                with self.subTest(pop=pop, field=field):
                    doc = proposal()
                    events = doc["events"]
                    prior = events[6 if pop == "selected" else 4]["data"] if pop in ["selected", "rejected"] \
                        else PRIOR[pop][0]
                    c = events[12]["data"]  # first independent loop after three providers
                    c["fingerprints"][field] = prior["fingerprints"][field]
                    events[13]["data"]["candidate"] = h(c)
                    with self.assertRaisesRegex(ValueError, "order reject"):
                        validate(doc)

    def test_mutations(self):
        for why, mutate in [
            ("policy seal", lambda p,e: p.update(matrix=h("wrong"))),
            ("hash bundle", lambda p,e: p["lock"].pop("grammar")),
            ("historical coverage", lambda p,e: p["exclusions"]["comparison"].pop()),
            ("six development loops", lambda p,e:
                p["exclusions"].update(public=[r for r in PRIOR["public"] if r["key"] != "checksum"])),
            ("development coverage", lambda p,e:
                p["exclusions"].update(public=[r for r in PRIOR["public"] if r["key"] != "edit-a"])),
            ("generated coverage", lambda p,e: p["exclusions"]["generated"].pop()),
            ("population", lambda p,e: p["exclusions"]["predecessors"].clear()),
            ("family overlap", lambda p,e: p.update(families=["a","a"])),
            ("family overlap", lambda p,e: p.update(families=["a","development"])),
            ("order contracts", lambda p,e: e.pop(0)),
            ("order script", lambda p,e: e.insert(1,e.pop(4))),
            ("order public-score", lambda p,e: e.pop(3)),
            ("reused receipt", lambda p,e: e[1].update(evidence=e[0]["evidence"])),
            ("provenance order", lambda p,e: e[4]["data"].update(ordinal=False)),
            ("provenance order", lambda p,e: e.__delitem__(slice(4,6))),
            ("order select", lambda p,e: e[7].update(kind="reject")),
            ("order reject", lambda p,e: e[5].update(kind="select")),
            ("order reject", lambda p,e: e[6]["data"].update(contract=h("drift"))),
            ("order reject", lambda p,e: e[12]["data"].update(family="b")),
            ("order reject", lambda p,e: e[8]["data"].update(family=LIBS[0])),
            ("identifier", lambda p,e: e[6]["data"].update(specAuthor="")),
            ("identifier", lambda p,e: e[20]["data"].update(id="  ")),
            ("identifier", lambda p,e: e[24]["data"]["extra"].update(auditor="")),
            ("order reject", lambda p,e: e[8]["data"].update(id="old")),
            ("order reject", lambda p,e: e[8]["data"].update(oracleAuthor="outside")),
            ("order reject", lambda p,e: e[8]["data"]["checks"].update(material=False)),
            ("self-authorship", lambda p,e: e[10]["data"].update(selfAuthored=False)),
            ("client linkage", lambda p,e: e[20]["data"]["providers"].reverse()),
            ("client linkage", lambda p,e: e[20]["data"].update(script=h("changed"))),
            ("client overlap", lambda p,e: e[20]["data"].update(fingerprints=e[6]["data"]["fingerprints"])),
            ("input binding", lambda p,e: e[21]["data"].update(firstClass="interactive")),
            ("distinct clients", lambda p,e: e[21]["data"]["extra"].update(caller=e[21]["data"]["extra"]["boundaryCaller"])),
            ("law independence", lambda p,e: e[24]["data"]["extra"].update(auditor="prover")),
            ("law independence", lambda p,e: e[24]["data"]["extra"].update(noTransition=False)),
            ("law independence", lambda p,e: e[25]["data"]["extra"].update(noInvariant=1)),
            ("positive denominator", lambda p,e: e[-2]["data"].pop(LIBS[0])),
            ("failure identity", lambda p,e: e[-1]["data"].update(id="example-0-0")),
            ("order failure", lambda p,e: e[-1].update(kind="repair")),
        ]:
            with self.subTest(reason=why):
                doc = proposal()
                mutate(doc["policy"], doc["events"])
                with self.assertRaisesRegex(ValueError, why):
                    validate(doc)

    def test_script_policy(self):
        doc = proposal()
        for rec in (doc["policy"], doc["events"][1]["data"], doc["events"][20]["data"],
                    doc["events"][28]["data"]["extra"]):
            rec["script"] = h("replacement")
        doc["events"][2]["data"] = h(doc["policy"])
        doc["events"][28]["data"]["candidate"] = h(doc["events"][20]["data"])
        with self.assertRaisesRegex(ValueError, "public script pin"):
            validate(doc)
        proposal_data = proposal()
        with patch.object(Path, "read_bytes", return_value=b"synthetic change"):
            with self.assertRaisesRegex(ValueError, "public script bytes"):
                validate(proposal_data)

    def test_external_seals(self):
        doc = proposal()
        policy, original = seals(doc)
        doc["events"].pop()
        # A different custody history that never supplied this failure is
        # indistinguishable from a history without reported failures.
        self.assertEqual(validate(doc)["failures"], [])
        with self.assertRaisesRegex(ValueError, "journal seal"):
            s["validate"](doc, policy, original)
        doc["policy"]["script"] = h("changed")
        with self.assertRaisesRegex(ValueError, "policy seal"):
            s["validate"](doc, policy, original)

    def test_strict_data(self):
        for malformed in [b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":1.2}']:
            path = Mock()
            path.is_symlink.return_value = False
            path.open.return_value = BytesIO(malformed)
            with self.assertRaises(ValueError):
                s["read"](path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
