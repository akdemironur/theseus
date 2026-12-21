"""Read one additional arm alongside its original observation, without launching Lean."""
from copy import deepcopy
import argparse
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pair
import test_observe
from pair import c, obs, replay, require, object_path

STAGES = ["proof", "link", "audit", "same-Proof", "same-Link", "same-Audit", "terms", "imports", "kernel"]


def reconstruct(record, archive, args):
    prev, targets, other, roots, sample, objects, lines, imports, kernel = test_observe.read(archive)
    require(sample == args.out.resolve() and archive != record, "sample path")
    old = c.inventory(sample)
    key = c.expected(args)
    receipt = c.validate(old, key)
    primary = pair.previous(args, old, receipt, prev)
    require(c.encode(obs.scan(lines, roots, objects)) == c.encode([prev["terms"], prev["modules"]])
            and len(obs.resolve(imports, sample, targets + other)) == prev["resolved"], "previous terms")
    replay.replay_outputs(kernel, targets)
    sources = c.inventory(record)
    data = json.loads(sources["input.json"])
    recipe, src = pair.recipe_for(args, key[1])
    first = key[3]
    pair.match(first, recipe, old, src, key[4])
    require(data["previous"] == replay.digest(archive / "report.json")
            and data["folder"] == str(sample) and data["catalog"] == replay.digest(args.catalog)
            and c.encode(data["receipt"]) == c.encode(receipt)
            and c.encode(data["recipe"]) == c.encode(recipe), "inputs")
    for mod in pair.NEW:
        name = mod + ".lean"
        require(sources[name] == src[name].encode(), "changed " + name)
    common, owners = pair.inputs(args, old, recipe["arm"])
    require(roots == owners and data["common"] == {k: c.digest(v) for k, v in common.items()},
            "common inventory")
    require(sources["audit.log"] == old["audit.log"], "different assumptions")
    jobs = json.loads(sources["commands.json"])
    require(len(jobs) == len(STAGES), "stage set")
    for job, tag in zip(jobs, STAGES, strict=True):
        log = tag + ".log"
        require(job["log"] == log and job["status"] == 0 and job["wall_s"] > 0 and job["peak_kib"] > 0
                and "limit" not in job and job["log_sha256"] == c.digest(sources[log]), "stage " + tag)
    changed = {n: m for n, m in roots.items() if m in pair.NEW}
    objects = {m: object_path(record, m) for m in pair.NEW}
    terms, modules = obs.scan(sources["terms.log"].decode().splitlines(), changed, objects)
    pair.verify_local(record, common, {m: v["sha256"] for m, v in modules.items()})
    paths = obs.resolve(sources["imports.log"].decode().splitlines(), record, [*common, *pair.NEW])
    require(all(not p.is_relative_to(sample) for p in paths.values()), "previous path")
    replay.replay_outputs(sources["kernel.log"].decode().splitlines(), pair.NEW)
    for mod, job in zip(pair.NEW, jobs[3:6], strict=True):
        expected = [n for n in changed if changed[n] == mod]
        if mod == "Proof" and args.axis == "prefix":
            expected.append("Stress.expected")
        command = [str(c.LEAN), "-j1", "--run", str(c.HERE / "Judgments.lean"),
                   str(object_path(sample, mod)), str(objects[mod]), *expected]
        require(job["command"] == command and sources[job["log"]].decode().splitlines() == expected,
                "unmatched judgments")
    arms = {}
    for row, table, data in [(first, prev["terms"], old), (recipe, terms, sources)]:
        arms[row["arm"]] = dict(plan=len(row["nodes"]), tokens=row["counts"]["invocation_tokens"],
            term=table[primary]["body"], proof_bytes=len(data["Proof.olean"]), proof_hb=c.sampled(data["proof.json"]))
    expected = dict(schema="theseus.stress.pair/1", primary=primary, case=first["case"], arms=arms,
                    checked=pair.NEW, reused=sorted(common), terms=terms, modules=modules, roots=roots,
                    resolved=len(paths), added=recipe["arm"], stages=jobs, fresh=False, repeat=False, acceptance=False)
    return expected


def validate(result, expected):
    require(c.encode(result) == c.encode(expected), "comparison result")


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected = reconstruct(folder, prior, args)

    def test_archives(self):
        validate(result, self.expected)

    def test_bad_rows(self):
        for key, value in [
            ("checked", ["Audit", "Link"]), ("added", args.arm), ("reused", []),
            ("resolved", 0), ("acceptance", True), ("fresh", True), ("primary", "Stress.wrong")
        ]:
            with self.subTest(field=key), self.assertRaisesRegex(ValueError, "comparison result"):
                validate({**result, key: value}, self.expected)
        for arm in ("eager", "lazy"):
            for field in ("plan", "tokens", "proof_bytes", "proof_hb"):
                changed = deepcopy(result)
                changed["arms"][arm][field] += 1
                with self.subTest(arm=arm, field=field), self.assertRaisesRegex(ValueError, "comparison result"):
                    validate(changed, self.expected)

    def test_inputs(self):
        expected = c.expected(args)
        _, gen, _, first, header, _ = expected
        second, src = pair.recipe_for(args, gen)
        old = c.inventory(args.out.resolve())
        for field in ("statement", "case", "answer", "roots"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "different " + field):
                pair.match(first, {**second, field: None}, old, src, header)
        for field in (header, "Link.lean", "case.cpp", "Witness.lean"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "changed"):
                pair.match(first, second, old, {**src, field: ""}, header)
        with self.assertRaisesRegex(ValueError, "repeated strategy"):
            pair.match(first, first, old, src, header)
        with self.assertRaisesRegex(ValueError, "unchanged invocation"):
            pair.match(first, second, old, {**src, "Proof.lean": old["Proof.lean"].decode()}, header)
        receipt = c.validate(old, expected)
        previous = json.loads((prior / "report.json").read_bytes())
        for module in ("Proof", "Library", "Program", "Witness"):
            with self.subTest(mod=module), self.assertRaisesRegex(ValueError, "crossed object " + module):
                pair.previous(args, {**old, module + ".olean": b""}, receipt, previous)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, add_help=False)
    parser.add_argument("--record", required=True, type=Path)
    parser.add_argument("--observation", required=True, type=Path)
    params, rest = parser.parse_known_args()
    sys.argv[1:] = rest
    args = c.arguments()
    folder = params.record.resolve()
    if params.observation.name != "report.json":
        parser.error("supply the original report.json")
    prior = params.observation.resolve().parent
    result = json.loads((folder / "pair.json").read_bytes())
    unittest.main(argv=sys.argv[:1])
