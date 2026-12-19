"""Check reverse, search or FIFO campaign directories against regenerated public inputs."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import asdict
import json
import math
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from unittest.mock import patch

from comparison_validation import (observations, read, regenerate, require, same,
                                   successful_lean, versions)
import fifo_launch as fifo
import range_clients as ranges
import search_launch as seek
import framework_range
from comparison_cases import DENOMINATORS, frozen, spec_hash
from framework_measure import explicit_invocation
from proof_campaign import ROOT, draws, translate
from proof_fifo import RUNTIME, tiny
from source_views import check_axioms, digest

DRIVERS = {"reverse": ranges, "search": seek, "fifo": fifo}


def selection(summary, family, seed, tests, replay):
    options = summary["selection"]
    require(family in DRIVERS, "unknown launch family")
    direct = options["direct"]
    require(type(direct) is bool and type(options["frozen"]) is bool and
            direct != options["frozen"], "expected a frozen or direct campaign")
    point = options["point"]
    require(point is None or (not direct and isinstance(point, str) and point), "bad point")
    if family == "reverse":
        same(options["fixture"], False, "range mode")
        paths = ("fuzz/range_clients.py", "fuzz/range_proofs.py", "fuzz/proof_reverse.py",
                 "fuzz/comparison_cases.py", "verification/draws.tsv",
                 "tests/framework_range.py", "scripts/framework_measure.py")
        same(summary["code"], {p: digest((ROOT / p).read_text()) for p in paths}, "range driver digests")
    else:
        same(summary["driver"], digest(Path(DRIVERS[family].__file__).read_text()), "driver digest")
    if family == "fifo":
        same(summary["modules"], {name: digest((fifo.HERE / f"{name}.lean").read_text())
                                  for name in fifo.SOURCES}, "worker proof modules")
    if direct:
        require(type(seed) is int and type(tests) is int and tests >= 0,
                "direct validation needs the original seed and draw count")
        same(len(summary["planned"]), tests + int(bool(replay)), "direct denominator")
        plan = draws(family)
    else:
        require(seed is None and tests is None and replay is None, "unexpected draw settings")
        plan = [("edge" if key.startswith("edge-") else "draw", key, c)
                for c, key in frozen(family, point)]
        same(len(plan), 1 if point else DENOMINATORS[family], "frozen denominator")
    require(plan, "empty campaign")
    expected = [(asdict(c), key, family) if family == "reverse" else (asdict(c), key)
                for _, key, c in plan]
    same(summary["planned"], expected, "selection, order or denominator")
    same(summary["passed"], len(plan), "passed count")
    same(summary["failures"], [], "failed comparisons")
    same(summary["shapes"], len({c.structure() for _, _, c in plan}), "shape count")
    same(summary["sources"], len({c.render("source") for _, _, c in plan}), "source count")
    return plan


class Evidence:
    """Validate the saved result of every original stage without executing any archived code."""

    def __init__(self, folder, record):
        self.folder = folder
        self.record = record
        self.seen = set()
        self.sources = set()
        self.objects = set()
        self.audited = 0

    def stage(self, name, status):
        require(name not in self.seen, f"duplicate stage {name}")
        self.seen.add(name)
        cmd = self.record["commands"][name]
        same(cmd["status"], status, f"{name} status")
        wall = cmd["wall_s"]
        require(type(wall) in (int, float) and math.isfinite(wall) and 0 < wall <= 240,
                f"{name} timing")
        return cmd

    def lean(self, name, text, *, expected=0, namespace="Campaign", reason=None, caller=None):
        self.sources.add(name)
        cmd = self.stage(name, int(reason is not None))
        if self.record["case"]["family"] == "search":
            args = ["lean", "-j1", "-R", ".", "-o", f"{name}.olean", f"{name}.lean"]
        else:
            initial = Path(cmd["cmd"][-1]).parent
            require(initial.is_absolute() and initial.name == self.folder.name,
                    f"{name}: mismatched directory")
            args = ["lake", "env", "lean", "-j1", "-DmaxHeartbeats=25000000", "-R", str(initial),
                    "-o", str(initial / f"{name}.olean"), str(initial / f"{name}.lean")]
        same(cmd["cmd"], args, f"{name} invocation")
        if reason is not None:
            require((self.folder / f"{name}.lean").read_bytes() == text.encode(),
                    f"{name}: wrong control")
            output = cmd["stdout"] + cmd["stderr"]
            require(reason in output and "case.cpp" in output and output.count("error:") == 1,
                    f"{name}: wrong rejection diagnostic")
            return output
        self.objects.add(name)
        output = successful_lean(self.folder, name, text, cmd)
        if self.record["case"]["family"] != "search":
            same(cmd["olean_bytes"], (self.folder / f"{name}.olean").stat().st_size,
                 f"{name} object bytes")
        if caller:
            require(explicit_invocation(text, caller, "client"), f"{name}: assisted caller")
        if expected:
            declared = re.findall(r"^#print axioms (\S+)", text, re.M)
            emitted = re.findall(r"^'" + re.escape(namespace) + r"\.(\S+)' ", output, re.M)
            same(emitted, declared, f"{name} printed roots")
            same(check_axioms(text, output, namespace), expected, f"{name} axiom count")
            self.audited += expected
        else:
            same(output, "", f"{name} diagnostics")
        return output

    def finish(self, roots):
        cmd = self.stage("kernel", 0)
        prefix = [] if self.record["case"]["family"] == "search" else ["lake", "env"]
        same(cmd["cmd"], [*prefix, "leanchecker", *roots], "kernel replay command")
        same(cmd["stdout"] + cmd["stderr"], "", "kernel diagnostics")
        same(sorted(roots), sorted(self.objects), "kernel module set")
        same(sorted(self.seen), sorted(self.record["commands"]), "checked stage count")
        same(sorted(f.stem for f in self.folder.glob("*.lean")), sorted(self.sources), "source set")
        same(sorted(f.stem for f in self.folder.glob("*.olean")), sorted(self.objects), "object set")
        elapsed = self.record["elapsed"]
        require(type(elapsed) in (int, float) and math.isfinite(elapsed) and
                elapsed >= sum(cmd["wall_s"] for cmd in self.record["commands"].values()),
                "invalid elapsed time")


def reverse(ev, c, source, scratch, negative):
    rec = ev.record
    observations(rec, c.spec()["allowed"], nodes=10000000)
    (scratch / "case.cpp").write_text(source)
    program = translate(scratch, negative)
    same(rec["program_sha256"], digest(program), "translation")
    same(rec["audited"], True, "body audit")
    answer, = c.spec()["allowed"]
    key = "_Z7reversePii"
    code = ranges.client("reverse", key, answer)
    ev.lean("Use", code, caller="Campaign.useRange")

    # Reuse the actual driver renderers and their diagnostic checks. These
    # helpers emit source straight to lean(). Intercept only that output
    # channel, check the exact source and retained log for each emitted
    # file, then validate the retained kernel command independently.
    def emitted(_, __, name, text=None, status=0):
        counts = {"Audit": 3, "LinkAudit": 3, "Comparison": 4}
        return ev.lean(name, program if name == "Program" else text,
                       expected=counts.get(name, 0), reason="unsolved goals" if status else None)

    recopy = {"spec": c.spec()}
    with patch.object(ranges, "lean", emitted), patch.object(framework_range, "lean", emitted), \
            patch.object(ranges, "run_command") as kernel:
        if negative:
            ranges.controls(ev.folder, recopy, code, key, answer)
        ranges.verify(ev.folder, recopy, "reverse", key, original=True)
        ranges.link(ev.folder, recopy, "reverse", answer, False, True)
        ranges.comparison(ev.folder, recopy)
        require(kernel.call_count == 1, "missing replay request")
        ev.finish(list(kernel.call_args.args[6:]))
    return ["wrong_cell_result", "wrong_callee"] + (
        ["missing", "duplicate", "stale_source", "edited_id"] if negative else [])


def search(ev, c, source, scratch, negative):
    spec = c.spec()
    observations(ev.record, spec["allowed"], nodes=10000000)
    fresh = {"controls": ["stale_selection"]}
    for name in (".lake", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        (scratch / name).symlink_to(ROOT / name)
    seek.translate(scratch, fresh, source)
    if negative:
        seek.stale(scratch, fresh)
    for name, expected in fresh["commands"].items():
        cmd = ev.stage(name, expected["status"])
        same(Path(cmd["cmd"][0]).name, "theseus", f"{name} importer")
        for field in ("stdout", "stderr", "cmd"):
            same(cmd[field][1:] if field == "cmd" else cmd[field],
                 expected[field][1:] if field == "cmd" else expected[field], f"{name} {field}")
    for name in fresh["inputs"]:
        require((ev.folder / name).read_bytes() == (scratch / name).read_bytes(), f"changed {name}")
    same(ev.record["inputs"], fresh["inputs"], "search header or selection")
    same(ev.record["program"], fresh["program"], "translation")
    ev.lean("Program", (scratch / "Program.lean").read_text())
    answer, = spec["allowed"]
    selection_name = spec["selection"]
    ev.lean("Caller", seek.caller(selection_name, answer), caller="Probe.caller")
    for name, text, count in (("Audit", seek.audit(spec["private_slots"]), 2),
                              ("Link", seek.link(selection_name, answer), 3),
                              ("Witness", seek.witness(answer), 1),
                              ("Final", seek.evidence(c, answer), 7)):
        ev.lean(name, text, expected=count, namespace="Probe")
    controls = fresh["controls"]
    if negative:
        other = seek.Search(c.shape ^ 2, c.n, c.k).selection
        for name, text, reason in (
            ("Wrong", seek.caller(selection_name, answer + 1), "case answer"),
            ("Capacity", seek.caller(other, answer), "no compatible dictionary"),
            ("Ambiguous", seek.caller(selection_name, answer, 2), "ambiguous dictionaries"),
        ):
            output = ev.lean(name, text, reason=reason)
            require("unsolved goals" in output, f"{name} did not leave an open goal")
            controls.append(name)
    ev.finish(["Program", "Caller", "Audit", "Link", "Witness", "Final"])
    return controls + ["wrong_capacity", "foreign_end", "wrong_result"]


def workers(ev, c, source, scratch, negative):
    record, spec = ev.record, c.spec()
    lib = c.library()
    (scratch / "case.cpp").write_text(source)
    (scratch / fifo.HEADER).parent.mkdir(parents=True)
    shutil.copy2(ROOT / fifo.HEADER, scratch / fifo.HEADER)
    program = translate(scratch, negative, ("--link", fifo.HEADER, *fifo.EXTERNAL))
    same(record["program"], digest(program), "translation")
    for source_path, field in ((fifo.HEADER, "header"), (RUNTIME, "runtime_sha256")):
        original = (ROOT / source_path).read_bytes()
        require((ev.folder / source_path).read_bytes() == original, f"changed {source_path}")
        same(record[field], digest(original.decode()), field)
    native = record["native"]
    require(isinstance(native, list) and len(native) == 4 and
            all(type(z) is int and z in spec["allowed"] for z in native), "FIFO native outcomes")
    same(record["fixed"], [schedule["visible"] + "\n" for schedule in spec["schedules"]],
         "scheduled histories")
    if all(len(s) == 1 for s in lib.scripts):
        expected = sorted(set(tiny(lib.scripts, lib.capacity)))
        lines = record["exhaustive"]
        require(lines[:1] == ["complete"] and sorted(lines[1:]) == expected,
                "incomplete small history set")
    else:
        require("exhaustive" not in record, "unsupported exhaustive claim")
    ev.lean("Program", program)
    for mod in fifo.SOURCES:
        code = (fifo.HERE / f"{mod}.lean").read_text()
        ev.lean(mod, code, expected=3 if mod == "FifoContract" else 0,
                namespace="QueueWorkers", caller="Campaign.caller" if mod == "FifoUse" else None)
    controls = []
    if negative:
        controls.extend(["stale_source", "stale_header", "edited_id"])
        contract = "(spec : Queue.CertifiedSpec program V)"
        for name, replacement, reason in [
            ("Missing", "", "missing certified queue contract"),
            ("Ambiguous", "(other : Queue.CertifiedSpec program V) " + contract,
             "ambiguous certified queue contracts"),
        ]:
            ev.lean(name, code.replace(contract, replacement), reason=reason)
            controls.append(name)
    link, witness = fifo.link_and_witness(lib)
    ev.lean("Link", link)
    ev.lean("Witness", witness)
    ev.lean("Audit", fifo.audit(lib), expected=15 + len(spec["schedules"]))
    ev.finish(["Program", *fifo.SOURCES, "Link", "Witness", "Audit"])
    return controls + list(lib.controls())


def check_row(folder, c, point, origin, scratch, negative):
    initial = dict(point=point, case=asdict(c), spec=c.spec(), source_sha256=digest(c.render("source")),
                   structure_sha256=digest(c.structure()), spec_sha256=spec_hash(c.spec()),
                   automatic_client=False, controls=[], stage="translation")
    if c.family == "reverse":
        initial.pop("controls")
        answer, = c.spec()["allowed"]
        key = "_Z7reversePii"
        initial.update(kind="reverse", key=key, shape=c.structure(), stage="prediction",
                       assisted_body=True, client_sha256=digest(ranges.client("reverse", key, answer)))
    if c.family == "search":
        initial["stage"] = "import"
    same(read(folder / "input.json"), initial, "input manifest")
    source = c.render("source")
    require((folder / "case.cpp").read_bytes() == source.encode(), "changed native source")
    record = read(folder / "result.json")
    require("error" not in record, "recorded failure")
    for key, value in dict(initial, stage="pass", automatic_client=True).items():
        if key != "controls":
            same(record[key], value, key)
    require("automatic_body" not in record, "unexpected automatic body credit")
    ev = Evidence(folder, record)
    check = {"reverse": reverse, "search": search, "fifo": workers}[c.family]
    controls = check(ev, c, source, scratch, negative)
    same(record["controls"], controls, "paired controls")
    return dict(point=point, family=c.family, origin=origin, controls=controls, audited=ev.audited,
                source_sha256=initial["source_sha256"], spec_sha256=initial["spec_sha256"],
                structure_sha256=initial["structure_sha256"], automatic_client=True,
                complete_search="search" in record or "exhaustive" in record,
                schedules=len(c.spec().get("schedules", [])), elapsed=record["elapsed"])


def validate(directory, family=None, *, seed=None, tests=None, replay=None):
    """Direct runs require caller-supplied draw settings, independent of stored point names."""
    root = Path(directory).resolve()
    where = root
    try:
        summary = read(root / "summary.json")
        versions(root)
        if family is None:
            family = summary["planned"][0][0]["family"]
        settings = {"EPHYRA_" + k: str(v) for k, v in
                    (("SEED", seed), ("TESTS", tests), ("REPLAY", replay)) if v is not None}
        direct = summary["selection"]["direct"]
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            with regenerate(work, settings, direct):
                plan = selection(summary, family, seed, tests, replay)
                names = [f"{idx:03d}" + ("-reverse" if family == "reverse" else "")
                         for idx in range(len(plan))]
                actual = [p.name for p in root.iterdir() if p.is_dir() and p.name != "regressions"]
                same(sorted(actual), sorted(names), "comparison directories")
                records = []
                for i, (origin, key, c) in enumerate(plan):
                    where = root / names[i]
                    require(not where.is_symlink(), "linked comparison folder")
                    scratch = work / names[i]
                    scratch.mkdir()
                    records.append(check_row(where, c, key, origin, scratch, i == 0 or key.endswith(":0")))
        return dict(selection=summary["selection"], family=family, planned=len(plan), passed=len(records),
                    complete_frozen=not direct and len(plan) == DENOMINATORS[family],
                    automatic_clients=len(records), automatic_bodies=0,
                    assisted_bodies=len(records) if family == "reverse" else 0,
                    controls=sum(len(r["controls"]) for r in records),
                    audited=sum(r["audited"] for r in records), native=4*len(records),
                    complete_searches=sum(r["complete_search"] for r in records),
                    schedules=sum(r["schedules"] for r in records),
                    origins=dict(Counter(r["origin"] for r in records)), records=records)
    except (OSError, TypeError, AttributeError, LookupError, ValueError, subprocess.SubprocessError) as error:
        raise ValueError(f"{where}: {error}") from error


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--family", choices=DRIVERS)
    cli.add_argument("--seed", type=int)
    cli.add_argument("--tests", type=int)
    cli.add_argument("--replay")
    cli.add_argument("--complete", action="store_true", help="expect all original rows")
    args = cli.parse_args()
    result = validate(args.directory, args.family, seed=args.seed, tests=args.tests, replay=args.replay)
    require(not args.complete or result["complete_frozen"], "missing original rows")
    print(json.dumps(result, sort_keys=True, indent=2))
