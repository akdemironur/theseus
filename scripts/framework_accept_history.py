"""Serial historical jobs and data-only validation of first-round outcomes."""
from collections import Counter
from functools import lru_cache
from hashlib import file_digest
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import json
from pathlib import Path
import shutil
import sys
from types import ModuleType

import framework_evaluate as E
from framework_measure import PROJECT, check

REVISION = "219eab18acf8d07e429b991679d97a9b548e19a6"
TREE = "07d18da8a01b191017e574344e16be325ffba184"
PUBLISHED = "441cbb4412b526166c01ad8975c6ffeaa9e1ae47ec10a7345f2cbf7e7563eb5c"
STAGES = ("v1-build", "evaluation-controls", "v1-transfer", "v1-controls")
ROUND = "transfer/round1"
OUTCOMES = {"blocked": 78, "matched control": 20, "pass": 182, "unclassified failure": 51,
            "unexpected control outcome": 19, "unresolved obligation": 19}
ROLES = dict(body=48, client=39, contract=48, control=39, header=39, link=39, program=39,
             safety=39, witness=39)
HELPERS = ("framework_measure.py", "framework_stress.py", "axiom_report.py")
SCRIPT_READERS = ["scripts/" + f for f in ("framework_evaluate.py", *HELPERS)]
# In dependency order. comparison_validation imports proof_campaign, which
# in turn imports each of these emitters, including proof_mini before proof_history.
FUZZ_READERS = [f"fuzz/proof_{m}.py" for m in
                ("dynamic", "fifo", "guard", "list", "loop", "mini", "history", "queue",
                 "refarray", "reverse", "ring", "scalar", "search", "unique", "campaign")]
FUZZ_READERS += ["fuzz/comparison_validation.py"]
ROUND_READERS = [f"{ROUND}/{m}/oracle.py" for m in ("record", "lag", "ticket", "paired")]
ROUND_READERS += [f"{ROUND}/{m}.py" for m in
                  ("streams", "predictions", "inputs", "attempt", "regression", "observations",
                   "evidence", "assessed")]
READERS = [*SCRIPT_READERS, *FUZZ_READERS, *ROUND_READERS, "fuzz/examples/transfer.rs",
           f"{ROUND}/selection.json", f"{ROUND}/initial.json", f"{ROUND}/initial-results.json"]


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def read(path):
    def unique(pairs):
        obj = dict(pairs)
        check(len(obj) == len(pairs), f"duplicate JSON key in {path}")
        return obj
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def same(actual, expected, label):
    check(json.dumps(actual, sort_keys=True, allow_nan=False) ==
          json.dumps(expected, sort_keys=True, allow_nan=False), f"changed {label}")


class ReaderLoader(SourceFileLoader):
    def get_code(self, fullname):
        # -B prevents writes, but a timestamp-matched pyc can still be read.
        return self.source_to_code(self.get_data(self.path), self.path)


def load_readers(project, files):
    """Load the listed project sources in order with temporary bare aliases.

    The serial driver can host different rounds with names like inputs,
    streams and paired.oracle. Never import from a run or a proof archive.
    """
    original, saved, missing, modules = sys.path[:], {}, object(), {}

    def bind(name, value):
        check(name not in saved, f"duplicate reader {name}")
        saved[name] = sys.modules.get(name, missing)
        sys.modules[name] = value

    try:
        for rel in files:
            path = project / rel
            check(path.is_relative_to(project) and path.suffix == ".py" and
                  path.resolve() == path and path.is_file(), f"unexpected reader {rel}")
            name = path.stem
            if name == "oracle":
                family = path.parent.name
                bind(family, ModuleType(family))
                name = family + ".oracle"
            loader = ReaderLoader(name, str(path))
            module = module_from_spec(spec_from_loader(name, loader))
            bind(name, module)
            if path.stem == "oracle":
                sys.modules[family].oracle = module
            loader.exec_module(module)
            modules[name] = module
            sys.path[:] = original
        return modules
    finally:
        sys.path[:] = original
        for name, value in saved.items():
            if value is missing:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = value


@lru_cache(maxsize=1)
def reader_modules():
    return load_readers(PROJECT, [*FUZZ_READERS, *ROUND_READERS])


def readers():
    loaded = reader_modules()
    return loaded["evidence"], loaded["regression"], loaded["streams"]


def engine(src, cli):
    """Reconstruct E.engine for a specified build without loading a module from it."""
    paths = [src / name for name in ("Theseus.lean", "lean-toolchain", "lake-manifest.json",
                                     "tests/LogicDependencies.lean")]
    paths += sorted((src / "Theseus").rglob("*.lean"))
    return dict(files={str(p.relative_to(src)): digest(p) for p in paths},
                driver=digest(src / "scripts/framework_evaluate.py"),
                helpers={name: digest(src / "scripts" / name) for name in HELPERS},
                cli=digest(cli), threads=1, heartbeats=25_000_000, timeout_s=240)


def traversal(src):
    text = (src / "tests/LogicDependencies.lean").read_text()
    return text[text.index("private def dependencies"):text.index("/-- Coverage follows")]


def exit_codes(stages, result):
    # E.unit validates the command and rejects timeouts on successful groups.
    # Initial elaboration failures must be ordinary Lean rejections too.
    failed = result["status"] not in ("pass", "blocked")
    same([(r["stage"], r["returncode"], r["timeout"]) for r in stages],
         [(r["stage"], int(failed and i == len(stages) - 1), False) for i, r in enumerate(stages)],
         "Lean exits")
    check(bool(stages) is (result["status"] != "blocked") and
          (not failed or stages[-1]["stage"] == result["stage"]), "incomplete result")


def evaluate(folder, src, cli, *, expected=None):
    """Regenerate each proof group, closure, audit, ledger and status without launching processes."""
    expected = expected or engine(src, cli)
    info = read(folder / "inputs.json")
    data = E.attempt_keys(folder / "archive")
    same(info["engine"], expected, "engine")
    same(info["traversal"], traversal(src), "audit traversal")
    same(info["attempt"], data, "attempt")
    mode = "recheck" if info["recheck"] else "assisted" if data["previous"] else "first"
    check(info["pass"] == mode and (mode == "recheck" or
          (info["recheck"] is None and data["engine"] == E.engine_id(expected))), "wrong pass")
    machine = read(folder / "machine.json")
    same([machine[key] for key in ("cli_sha256", "stage_timeout_s", "threads", "pins")],
         [expected["cli"], 240, 1, expected["files"]["lake-manifest.json"]], "machine")
    report = E.evaluate(folder, info)
    for row in report["records"]:
        base = folder / row["case"] / row["module"]
        exit_codes(read(base / "stages.json") if row["ledger"] else [], row)
    same(read(folder / "summary.json"), report, "proof summary")
    return report


def observed(work, expected, *, trial="v1-initial"):
    """Recheck the 429 original stages including commands and compiler artifacts, in read mode."""
    obs = readers()[0].observations
    folder = work / "observations"
    archive, frozen = folder / "archive", work / "frozen"
    for name in ("engine.json", "freeze.json"):
        same(digest(archive / name), digest(frozen / name), name)
    same(E.manifest(archive / "sources"), read(frozen / "freeze.json"), "observation sources")
    same(digest(folder / "theseus"), expected["cli"], "observation CLI")
    tools = {}
    for key, name in (("gcc", "g++"), ("clang", "clang++-22")):
        exe = shutil.which(name)
        check(exe, f"missing compiler {name}")
        tools[key] = str(Path(exe).absolute())
    versions = obs.toolchain(folder, tools, False)
    pins = dict(compilers=versions, cli=expected["cli"], engine=digest(archive / "engine.json"),
                manifest=digest(archive / "freeze.json"), driver=digest(Path(obs.__file__)),
                validator=digest(Path(obs.V.__file__)), options=dict(coalesced=True, fuel=10_000,
                nodes=1_000_000, timeout_s=240, threads=1, std="c++20",
                variants=["gcc-O0", "gcc-O2", "clang-O0", "clang-O2"]))
    same(read(folder / "pins.json"), pins, "observation pins")
    cases = read(archive / "sources/cases.json")["cases"]
    same(sorted(p.name for p in (folder / "cases").iterdir()),
         sorted(c["id"] for c in cases), "observation cases")
    rows = [obs.assess(folder / "cases" / c["id"], archive / "sources" / c["id"], c, tools, False)
            for c in cases]
    check(len(rows) == 39 and all(r["complete"] for r in rows)
          and Counter(s["status"] for r in rows for s in r["stages"].values()) == {"pass": 429},
          "incomplete observations")
    result = dict(round=trial, planned=39, complete=39, fixed=39, inventory=39,
                  complete_searches=39, native=156, failed_cases=[], outcomes={"pass": 429},
                  pins=digest(folder / "pins.json"), records=rows)
    same(read(folder / "summary.json"), result, "native summary")
    return result


def totals(report):
    expected = dict(round="v1-initial", mode="first", planned=39, complete=0, groups=369,
                    automatic_clients=0, automatic_bodies=0, outcomes=OUTCOMES, roles=ROLES)
    same({k: report[k] for k in expected}, expected, "first transfer outcome")
    rows = report["records"]
    check(len(rows) == len({(r["case"], r["module"]) for r in rows}) == 369 and
          Counter(r["role"] for r in rows) == ROLES and Counter(r["status"] for r in rows) == OUTCOMES,
          "changed proof groups")
    check(all(r["automatic"] is False and r["complete_case"] is False for r in rows),
          "unearned first-pass credit")
    check(Counter(r["role"] for r in rows if r["status"] == "pass") ==
          dict(header=39, program=39, contract=48, client=17, witness=39), "wrong passing groups")
    return expected


def verify_transfer(work, src, cli, expected):
    evidence = readers()[0]
    frozen = work / "frozen"
    document = src / ROUND
    published = document / "initial-results.json"
    same(digest(published), PUBLISHED, "published first results")
    pinned = read(document / "selection.json")
    same(evidence.receipts(frozen / "sources"), pinned, "selected inputs")
    same(read(frozen / "engine.json"), expected, "frozen engine")
    attempt = E.attempt_keys(work / "attempt")
    check(attempt["previous"] is None, "prior proof in first attempt")
    same({k: evidence.identifier(attempt[k]) for k in ("sources", "proofs", "groups")},
         read(document / "initial.json"), "initial invocation")
    same(read(frozen / "freeze.json"), attempt["sources"], "frozen files")
    same(E.files(work / "source"), attempt["sources"], "materialized sources")
    same(E.files(work / "proofs"), attempt["proofs"], "materialized attempts")
    same(read(work / "first/inputs.json")["attempt"], attempt, "evaluated attempt")
    report = evaluate(work / "first", src, cli, expected=expected)
    totals(report)
    observations = observed(work, expected)
    data = evidence.summarize(work, pinned, report, observations, attempt)
    same(read(work / "combined.json"), data, "joined evidence")
    same(evidence.comparable(data), evidence.comparable(read(published)), "published outcomes")
    return report, observations


def transfer(c):
    def run(script, *args):
        return c.call("python3", "-B", f"{ROUND}/{script}.py", *args)
    work = c.out
    run("inputs", work)
    run("attempt", work)
    proofs = [c.call("python3", "-B", "scripts/framework_evaluate.py", op, work / "attempt",
                     work / "first") for op in ("run", "check")]
    native = [run("observations", op, work / "frozen", work / "observations") for op in ("run", "check")]
    for extra in ([], ["--check"]):
        run("evidence", work, work / "combined.json", *extra)
    cli = c.done["v1-build"] / "theseus"
    report, observations = verify_transfer(work, c.src, cli, engine(c.src, cli))
    for paths, result in ((proofs, report), (native, observations)):
        for path in paths:
            same(read(path), {k: v for k, v in result.items() if k != "records"}, "command report")
    return dict(proofs=totals(report), open_callers=17,
                diagnoses=diagnostics(work / "first", report), observations={
        k: v for k, v in observations.items() if k != "records"}, combined=digest(work / "combined.json"))


def diagnostics(folder, report):
    kinds = Counter()
    for row in report["records"]:
        if row.get("stage") != "proof" or row["status"] == "matched control":
            continue
        text = (folder / row["case"] / row["module"] / "proof.log").read_text()
        if row["role"] == "body":
            check("error: Unexpected syntax" in text and "cpp_enter using link" in text, "provider failure")
            kinds["provider"] += 1
        elif row["role"] == "control":
            check("'change' tactic failed" in text, "unexpected negative diagnostic")
            kinds["change"] += 1
        elif "⊢ Expression book.provider.ledger" in text:
            kinds["literal"] += 1
        elif "⊢ Local book.provider.ledger" in text:
            kinds["local"] += 1
        elif "not explicitly referenced" in text:
            kinds["unused"] += 1
    same(kinds, dict(provider=48, literal=12, local=7, unused=3, change=19), "original diagnostics")
    return dict(kinds)


def replay_groups(folder, case, groups, src, skip=()):
    key = case["id"]
    info = {"attempt": {"groups": {key: groups}}}
    same(sorted(p.name for p in (folder / key).iterdir()), sorted(set(groups) - set(skip)),
         f"{key} module inventory")
    jobs = {}
    for mod, group in groups.items():
        if mod not in skip:
            # Only successful proof inputs have an archived Inspect.lean to reproduce.
            if group["input"] and group["role"] != "control" and "traversal" not in info:
                info["traversal"] = traversal(src)
            row = E.unit(folder / key / mod, mod, group, case, info, [], None)
            exit_codes(row["stages"], row)
            jobs[mod] = row
    return jobs


def reduced(folder, work, src, expected, *, repaired=False):
    evidence, regression, _ = readers()
    markers = {"LagA": 'atLoc := "lag_a.cpp:6:10" } 17', "LagB": "⊢ Local book.provider.ledger",
               "PairedStream24": "Variable name `testV` is not explicitly referenced"}
    same(sorted(regression.MINIMA), sorted(markers), "reduced set")
    archive = folder / "archive"
    inputs = work / "frozen/sources"
    template = read(inputs / "cases.json")
    same(read(archive / "sources/cases.json"), template, "minima template")
    results = {}
    for key, marker in markers.items():
        case, = [c for c in template["cases"] if c["id"] == key]
        base = archive / "sources" / key
        for path in (inputs / key).iterdir():
            if path.name == case["program"][2]:
                same((base / path.name).read_text(), regression.MINIMA[key], "reduced program")
            else:
                same(digest(base / path.name), digest(path), "reduced input")
        original = (work / "proofs" / key / "Caller.lean").read_bytes()
        target = regression.implicit_names(original.decode()).encode() if repaired else original
        check((archive / "proofs" / key / "Caller.lean").read_bytes() == target, "reduced caller")
        case["groups"] = {m: g for m, g in case["groups"].items()
                          if g["role"] in {"contract", "client", "control"}}
        groups = E.proof_files(archive, case, {"Caller": "contract"})
        jobs = replay_groups(folder, case, groups, src, skip=("Library",))
        lag = key.startswith("Lag")
        statuses = dict(Program="pass", LagModel="pass", Caller="unresolved obligation",
                        Wrong="unexpected control outcome")
        if not lag:
            statuses.update(TicketModel="pass", Caller="unclassified failure", Wrong="matched control")
        if repaired:
            statuses.update(Caller="pass", Wrong="matched control")
            check(jobs["Wrong"]["residuals"] == 1, "wrong repaired rejection")
        else:
            check(marker in (folder / key / "Caller/proof.log").read_text() and
                  (not lag or "'change' tactic failed" in (folder / key / "Wrong/proof.log").read_text()),
                  "reduced diagnostic")
        same({m: x["status"] for m, x in jobs.items()}, statuses, "reduced outcomes")
        results[key] = {m: [status, digest(folder / key / m / "stages.json")] for m, status in statuses.items()}
    same(read(folder / "summary.json"), dict(repaired=repaired, engine=evidence.identifier(expected),
                                            results=results), "natural minima")
    return len(results)


def synthetic(folder, work, src, expected):
    evidence, _, streams = readers()
    key = "RecordStream00"
    same(E.files(folder / "inputs"), read(work / "frozen/freeze.json"), "synthetic template")
    template = read(folder / "inputs/cases.json")
    case, = [c for c in template["cases"] if c["id"] == key]
    wanted = ("Caller", "Witness", "Wrong", "RecordModel")
    case["groups"] = {m: g for m, g in case["groups"].items() if m in wanted}
    draws = [[1, 1, 0, 21, 27], [1, 1, 0, 21, 0], [1, 1, 0, 0, 0]]
    rows = []
    for point, draw in zip(["0", "1", "2", "confirm"], [*draws, draws[-1]], strict=True):
        root = folder / point
        archive = root / "archive"
        target = archive / "sources" / key / case["program"][2]
        same(target.read_text(), streams.render("record", streams.Draw(*draw)), "synthetic shrink")
        for directory, names in [("sources", ["record_pair.hpp", "RecordModel.lean", "Wrong.lean"]),
                                 ("proofs", ["Caller.lean", "Witness.lean"])]:
            for name in names:
                same(digest(archive / directory / key / name),
                     digest(work / "attempt" / directory / key / name), "synthetic input")
        groups = E.proof_files(archive, case, {"Caller": "contract", "Witness": "interactive"})
        jobs = replay_groups(root, case, groups, src, skip=("Library",))
        results = {}
        for mod, item in jobs.items():
            status, stage = ("matched control", "proof") if mod == "Wrong" else ("pass", None)
            same([item["status"], item.get("stage"), item["residuals"]],
                 [status, stage, int(mod == "Wrong")], "synthetic proof")
            results[mod] = dict(status=status, stage=stage, log=digest(root / key / mod / "stages.json"))
        rows.append(dict(draw=draw, digest=digest(target), results=results))
    same(read(folder / "summary.json"), dict(kind="synthetic", point="83712503:0", minimum=draws[-1],
         rounds=rows[:-1], confirmation=rows[-1], engine=evidence.identifier(expected)), "shrink ledger")
    return len(rows)


def generators(work, log, replay):
    summary = json.loads(log.read_text().splitlines()[-1])
    same(summary, {family: dict(boundaries=2, replayed=6, sources=8, shapes=shapes, candidates=count)
                   for family, shapes, count in [("lag", 7, 66), ("paired", 8, 64),
                                                 ("record", 5, 68), ("ticket", 8, 66)]}, "generators")
    src = work / "frozen/sources/PairedStream25"
    prediction = read(src / "prediction.json")
    check(prediction.pop("selection")["point"] == "83712503:1" and prediction.pop("eligible") is True,
          "paired draw")
    expected = (src / "PairedStream25.cpp").read_text() + json.dumps(prediction, sort_keys=True) + "\n"
    check(replay.read_text().endswith(expected), "changed paired replay")
    return summary


def controls(c):
    def run(script, *args):
        return c.call("python3", "-B", f"{ROUND}/{script}.py", *args)
    work = c.done["v1-transfer"]
    counts = generators(work, run("generators"), run("generators", "--replay", "paired", "1"))
    for name, directory in (("regression", "minima"), ("shrink", "synthetic")):
        for op in ("run", "check"):
            run(name, op, c.out / directory)
    expected = read(work / "frozen/engine.json")  # already validated in v1-transfer
    return dict(generators=counts, replayed="paired 83712503:1",
                natural=reduced(c.out / "minima", work, c.src, expected),
                synthetic=synthetic(c.out / "synthetic", work, c.src, expected))
