"""Read one completed alternative alongside the original prefix sample."""
import argparse
from pathlib import Path
import json
import math
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import variant as v
from variant import c, obs, replay, object_path, require


def read(args, dest, strategy, stop=None):
    original = c.inventory(args.out.resolve())
    expectation = c.expected(args)
    _, gen, _, old, _, _ = expectation
    matched = "summary.json" in original
    receipt = (c.validate if matched else c.timeout)(original, expectation)
    grouped = strategy != "eager"
    require(args.axis == "prefix" and args.arm == "lazy" and (grouped or not matched), "wrong input")
    files = c.inventory(dest)
    meta = json.loads(files["input.json"])
    group = v.helpers(strategy)
    config = json.loads(original["input.json"])
    env = config["env"]
    env.update(LEAN_PATH=":".join([str(dest), *env["LEAN_PATH"].split(":")[1:]]), TMPDIR=str(dest))
    support = {k: p for k, p in config["support"].items() if grouped or k != "PrefixPlan"}
    base = ["Library", "Program", *support]
    common = {m.replace("/", "."): c.digest(original[m + ".olean"]) for m in base}
    recipe, source = v.arm(gen, args.size, strategy)
    require(old["statement"] == recipe["statement"], "changed statement")
    anchors = {n: text.encode() for n, text in source.items()}
    for name in group:
        anchors[name + ".lean"] = (v.HERE / (name + ".lean")).read_bytes()
    for name, data in anchors.items():
        require(files[name] == data, "changed " + name)
    for name in base:
        require(original[name + ".olean"] == files[name + ".olean"], "changed " + name)
    pins = {n: c.digest(data) for n, data in anchors.items() if n.endswith(".lean")}
    expected = dict(input=receipt, grouped=grouped, folder=str(args.out.resolve()), env=env,
                    support=support, common=common, sources=pins)
    require(c.encode(meta) == c.encode(expected) == files["input.json"], "source bindings")
    needed = set(anchors) | {m + ".olean" for m in base} | {"input.json", "records.json", "result.json"}
    logs = json.loads(files["records.json"])
    tasks = list(c.schedule(dest, "prefix.hpp", False))[6:]
    for m in reversed(group):
        name = "group" if m == "GroupedPrefix" else "split"
        cmd = ["/usr/bin/env", "-C", str(dest), str(c.LEAN), "-j1", "-DmaxHeartbeats=25000000",
               "-R", str(dest), "-o", m + ".olean", m + ".lean"]
        tasks.insert(0, (name, cmd, m + ".olean"))
    if stop:
        tasks = tasks[:len(group)+1]
        require(tasks[-1][0] == "proof" and logs["checks"] == [], "unexpected continuation")
        needed.remove("result.json")
    for row, (name, cmd, obj) in zip(logs["stages"], tasks, strict=True):
        raw = files[name + ".log"]
        needed.update([name + ".log", name + ".rss"])
        if stop and name == "proof":
            require(needed == files.keys(), "unexpected failed payload")
            return stopped(row, raw, files["proof.rss"], gen, cmd, stop)
        bad = name == "wrong"
        rss = ("Command exited with non-zero status 1\n" if bad else "") + str(row["peak_kib"]) + "\n"
        require(files[name + ".rss"] == rss.encode() and type(row["peak_kib"]) is int and row["peak_kib"] > 0
                and math.isfinite(row["wall_s"]) and row["wall_s"] > 0, "invalid profile")
        entry = dict(stage=name, command=cmd, wall_s=row["wall_s"], returncode=int(bad), timeout=False,
                     peak_kib=row["peak_kib"], log=c.digest(raw))
        if obj:
            needed.add(obj)
            entry.update(artifact=c.digest(files[obj]), bytes=len(files[obj]))
        if name in ("proof", "link"):
            needed.add(name + ".json")
            trace = files[name + ".json"]
            entry.update(sampled_hb=c.sampled(trace), self_seconds=gen.M.profile(raw.decode())["self_seconds"],
                         heartbeat_profile=c.digest(trace))
        if name == "audit":
            gen.check_axioms(source["Audit.lean"], raw.decode(), "Stress")
            names = [s.split("'")[1].removeprefix("Stress.") for s in raw.decode().splitlines()]
            require(names == old["roots"], "audit root list")
            entry.update(roots=names, removedRootRejected=True)
        if bad:
            c.wrong("prefix", raw.decode(), source["Wrong.lean"])
        require(c.encode(row) == c.encode(entry), "stage " + name)
    mods, extra, roots = obs.layout("prefix", "lazy" if grouped else "eager")
    mods.extend(group)
    objects = {m: object_path(dest, m) for m in mods}
    calls = []
    if matched:
        for m in ("Proof", "Link", "Witness", "Audit"):
            names = [k for k, owner in roots.items() if owner == m]
            if m == "Proof":
                names.append("Stress.expected")
            command = [c.LEAN, "-j1", "--run", c.HERE / "Judgments.lean",
                       object_path(args.out.resolve(), m), objects[m], *names]
            calls.append(("same-" + m, command))
            require(files["same-" + m + ".log"].decode().splitlines() == names, "judgments " + m)
    calls.extend([("terms", [c.LEAN, "-j1", "--run", c.HERE / "Terms.lean", *objects.values()]),
                  ("imports", [c.LEAN, "-j1", "--run", replay.INSPECTOR, "--closure", "Audit"]),
                  ("kernel", [c.LEAN.with_name("leanchecker"), "-v", *mods])])
    for record, (tag, cmd) in zip(logs["checks"], calls, strict=True):
        path = tag + ".log"
        needed.add(path)
        require(record["command"] == list(map(str, cmd)) and record["status"] == 0 and "limit" not in record
                and record["wall_s"] > 0 and record["peak_kib"] > 0 and record["log"] == path
                and record["log_sha256"] == c.digest(files[path]), "inspection " + tag)
    require(needed == files.keys(), "unexpected files")
    entries, modules = obs.scan(files["terms.log"].decode().splitlines(), roots, objects)
    paths = obs.resolve(files["imports.log"].decode().splitlines(), dest, mods + extra)
    require(all(not p.is_relative_to(args.out.resolve()) for p in paths.values()), "previous path")
    replay.replay_outputs(files["kernel.log"].decode().splitlines(), mods)
    return dict(case=old["case"], strategy=strategy, matched=matched, roots=roots, checked=mods,
                resolved=len(paths), terms=entries, modules=modules, replay="named", acceptance=False,
                fresh=False, proof_hb=c.sampled(files["proof.json"]))


def stopped(row, raw, rss, gen, command, kind):
    seconds = row["wall_s"]
    require(type(seconds) is float and math.isfinite(seconds) and seconds > 0, "proof time")
    text = raw.decode()
    errors = [line for line in text.splitlines() if "error:" in line]
    entry = dict(stage="proof", command=command, log=c.digest(raw), wall_s=seconds,
                 self_seconds=gen.M.profile(text)["self_seconds"])
    if kind == "timeout":
        require(not rss and not errors and seconds >= gen.M.SECONDS == 240, "proof cutoff")
        entry.update(timeout=True, returncode=-9, peak_kib=None)
    else:
        require(kind == "depth" and errors and all(
            e.startswith("Proof.lean:") and e.endswith("error: maximum recursion depth has been reached")
            for e in errors), "proof depth")
        peak = row["peak_kib"]
        require(type(peak) is int and peak > 0 and
                rss == f"Command exited with non-zero status 1\n{peak}\n".encode(), "stopped memory")
        entry.update(timeout=False, returncode=1, peak_kib=peak)
    require(c.encode(row) == c.encode(entry), "stopped record")
    return dict(stopped=kind, acceptance=False, completed=False)


def compare(actual, expected):
    require(actual == c.encode(expected), "result mismatch")


class Stopped(unittest.TestCase):
    def test_stopped(self):
        self.assertEqual(read(args, folder, args.strategy, args.stop),
                         dict(stopped=args.stop, acceptance=False, completed=False))

    def test_other_reason(self):
        wrong = "depth" if args.stop == "timeout" else "timeout"
        with self.assertRaisesRegex(ValueError, "proof cutoff|proof depth"):
            read(args, folder, args.strategy, wrong)


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected = read(args, folder, args.strategy)

    def test_valid(self):
        compare((folder / "result.json").read_bytes(), self.expected)

    def test_changes(self):
        row = self.expected
        for field, val in (("matched", not row["matched"]), ("checked", row["checked"][:-1]),
                           ("terms", {}), ("case", ""), ("proof_hb", 0), ("strategy", "other"),
                           ("fresh", True), ("acceptance", True)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "result mismatch"):
                compare(c.encode({**row, field: val}), row)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("size", type=int, choices=v.f.SIZES)
    parser.add_argument("strategy", choices=["grouped", "eager", "split"])
    parser.add_argument("--support", type=Path, required=True)
    parser.add_argument("--record", type=Path, required=True)
    parser.add_argument("--stop", choices=["timeout", "depth"])
    args = parser.parse_args()
    args.axis, args.arm = "prefix", "lazy"
    folder = args.record.resolve()
    unittest.main(argv=[sys.argv[0], "Stopped" if args.stop else "Review"])
