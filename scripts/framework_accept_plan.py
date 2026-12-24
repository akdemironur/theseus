"""Final acceptance stages. Each branch revalidates the saved evidence on resume."""
from collections import Counter
import csv
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import shutil

import framework_accept_history as history
import framework_accept_round1 as round1
import framework_accept_round2 as round2
import framework_accept_round3 as round3
import framework_transfer_table as transfer_cost
import framework_vc_inventory as conditions

SEEDS = {"20261218": 6, "8731209": 6, "20261219": 3}
FRESH = 71849361
GROUPS = ["scalar", "guard", "reverse", "selected", "search", "fifo"]
ARMS = ["legacy", "framework"]
REPLAY = [*SEEDS, *GROUPS]
DENOMINATORS = {
    "reference": 17, "branch": 18, "framed": 17, "loop": 19, "guard": 17,
    "reverse": 20, "queue": 20, "dynamic": 21, "unique": 19, "list": 19,
    "mini": 19, "history": 19, "refarray": 20, "search": 23, "ring": 20, "fifo": 21,
}
# Each selector runs exactly one previous development draw and one reserved
# draw. The latter must remain unused until the clean acceptance run.
def extension(script, stream, point, seed, variants, modules, reports, reject=""):
    return dict(script=script.split(), stream=stream, replay=point, seed=seed,
                variants=variants.split(), modules=modules.split(), reports=reports,
                reject=reject.split())


OWNER = "Checks Program Open Link Witness"
CLIENT = "Program Use Audit Linked Witness"
HISTORY = "Program Caller Audit Link Witness"
EXTENSIONS = {
    "sources": [
        extension("source_views", "source_views", "376117:0", 71952101,
                  "original callee update", "Program Library Evidence Audit", 3),
        extension("slot_sites", "source_views", "376117:9", 71952102, "moved",
                  "Theseus.Library.RefArray.Library Theseus.Applications.Slots.Selected Program Inspect", 2),
        extension("integral_casts", "guard", "6042221:0", 71952103,
                  "reference method", "Program Header Body Link Witness Checks", 3)],
    "orders": [
        extension("argument_orders --report-d1", "argument_orders", "427007:1", 71952104,
                  "orders", "Program Body Evidence Audit", 6, "Wrong")],
    "ownership": [
        extension("disposal", "dynamic", "84025201:1", 71952128, "array",
                  "Library Body Program Link Witness Audit", 8, "Wrong MissingOwner OmittedRelease"),
        extension("effect_clients", "effect_clients", "549223:0", 71952105,
                  "effect", "Program Library Body Caller Link Evidence Audit", 7, "Limit"),
        extension("borrowed", "effect_clients", "489101:0", 71952106,
                  "borrow", "Program Library Body Link Evidence Audit", 4, "Duplicate"),
        extension("renewals", "effect_clients", "71024117:0", 71952107, "renew",
                  "Program Site Body Repair RenewalEntry Witness Audit", 5,
                  "Missing Reserved Stale WithoutOwner LostOwner Duplicate")],
    "conditions": [
        extension("condition_proofs", "reverse", "470327:0", 71952108, "conditions",
                  "Program Clearing SlotUpdate Releasing Check", 9, "Cost Incorrect Rank Replay Weak"),
        extension("branch_vcs", "effect_clients", "71024401:0", 71952109, "branch",
                  "Header BranchProof Program Caller Link Witness Audit Final", 7, "Weak Wrong"),
        extension("while_vcs", "search", "84025101:0", 71952129, "cursor clear",
                  "SearchImage SearchUse IntListImage IntListUse ScanSymbols WhileSearch WhileDrain "
                  "Concrete Witness Check", 8, "MissingRank ReplayRank"),
        extension("range_proofs", "reverse", "391021:0", 71952110,
                  "paint reverse", "Program Body Witness Audit", 3)],
    "exceptions": [
        extension("member_unwind", "guard", "6041214:0", 71952111,
                  "first between last", "Program Proof Witness Checks", 3),
        extension("exception_boundary", "guard", "470373:0", 71952112,
                  "call-catch call-stop ctor-catch ctor-stop", "Program Proof Result Witness Audit", 5)],
    "collections": [
        extension("range_clients", "reverse", "491221:0", 71952113, "paint reverse",
                  CLIENT + " Body LinkAudit", 6),
        extension("borrowed_clients", "queue", "591041:0", 71952114, "queue", CLIENT, 7),
        extension("circular_clients", "ring", "591157:0", 71952115, "direct", CLIENT, 7),
        extension("circular_clients --traversal", "ring", "591173:0", 71952116, "loop", CLIENT, 7)],
    "owners": [
        extension("automatic_owner --variant all", "unique", "20761529:0", 71952117,
                  "original base combined", OWNER, 4),
        extension("automatic_owner --variant gated", "unique", "71025907:0", 71952118,
                  "gated", OWNER + " Refute", 5, "Wrong"),
        extension("automatic_owner --family list", "list", "20761607:0", 71952119,
                  "original", OWNER, 4),
        extension("automatic_owner --family list --variant gated", "list", "71026023:0", 71952120,
                  "gated", OWNER + " Refute", 5, "Wrong"),
        extension("mixed_locals --returns", "source_views", "71026803:0", 71952130,
                  "list unique", "Program Open Link Witness Audit", 7),
        extension("mixed_locals --series", "source_views", "71026803:0", 71952131,
                  "list unique", "Program Open Link Witness Audit", 7),
        extension("mixed_locals", "source_views", "71026803:0", 71952121,
                  "list unique", "Program Open Link Witness Audit", 7)],
    "contracts": [
        extension("automatic_guard", "guard", "20761807:0", 71952122,
                  "original conditional", OWNER, 4),
        extension("search_clients --controls", "search", "470301:0", 71952123,
                  "direct guarded", "Program Caller Audit Link", 5, "Wrong Capacity Ambiguous"),
        extension("history_clients --controls", "history", "470387:0", 71952124,
                  "direct guarded", HISTORY, 8, "Wrong Missing Ambiguous"),
        extension("history_clients --controls --rollback", "mini", "470381:0", 71952125,
                  "direct", HISTORY, 8, "Wrong")],
    "growth": [
        extension("growth_body --control", "mini", "470241:0", 71952126,
                  "body increment", "Program Audit", 2)],
    "workers": [
        extension("scoped_clients", "scoped_clients", "470127:0", 71952127,
                  "workers", "Audit Body Caller Contract Evidence Job Library Link Program Safety ScopedRun",
                  8, "Reject")],
}

# Variant records, native observations, printed axiom inventories and required
# failed elaborations. The two moved headers and two changed increments do
# not run natively. D1 observations are retained as mismatches.
EXTENSION_TOTALS = {
    "sources": [12, 40, 40, 8], "orders": [2, 8, 12, 2], "ownership": [8, 32, 48, 22],
    "conditions": [12, 48, 61, 24], "exceptions": [14, 56, 58, 0],
    "collections": [10, 40, 66, 0], "owners": [24, 96, 140, 16],
    "contracts": [14, 56, 84, 26], "growth": [4, 8, 4, 2], "workers": [2, 8, 16, 2],
}

V3_SNAPSHOT = "514a3bfb442ff934dcedd732be72acefac11174e7c95dea5a766891b25bf851a"
REVISION_V2 = "822660225dd32b487c6615246e08671e1938f8b5"
TREE_V2 = "9c73ca68846a58001365549388e5660b2c7167c7"
V2_STAGES = ("v2-build", *round1.STAGES, *round2.STAGES)
STAGES = ["pins", "launch-build", "current-build", "translations", "tutorial", "ordinary",
          *history.STAGES, *V2_STAGES, "v3-snapshot", *round1.CURRENT_STAGES, *round2.CURRENT_STAGES,
          *round3.STAGES,
          "generator-checks", "central-replay", "synthetic-replay", "differential",
          "measurement-legacy", "measurement-framework", "effort", "stress",
          *["proof-" + s for s in SEEDS], "proof-report", "frozen", "fresh",
          *["replay-" + k for k in REPLAY], "aggregate",
          *["fresh-replay-" + k for k in GROUPS], "fresh-aggregate",
          *["extension-" + k for k in EXTENSIONS], "tables"]
# Future additions require real generation, independent report checks and closure
# assertions in execute(), with their stage names in STAGES. A pending gate can
# never produce a green full run.
PENDING = []
RUST = [[1, 0, 5], [5, 1, 0], [55, 0, 203], [168, 90, 0]]
# Explicit launch inventories guard against a zero-test run or a changed
# case replacing another while preserving the aggregate count.
ORDINARY = (
    "frontend: 46 translation checks, 1 low-fuel check, 9 lifetime executions, "
    "4 rollback histories, 334 object and exception executions, 12 template, constant and "
    "floating executions, 4 library executions, 177 rejection checks passed",
    "CLI passed 67 single-file examples, 1 module example, 131 saved regressions, "
    "18 trace/fuel checks and 207 other probes",
    "Exploration passed 222 CLI checks",
)
CONTROL_NAMES = {
    "reference": "stale_source edited_id return cell range",
    "branch": "",
    "framed": "stale alias",
    "loop": "wrong_invariant",
    "guard": "omitted_outcome",
    "reverse": "stale_source edited_id wrong_cell_result wrong_callee",
    "queue": "stale_source edited_id stale_header wrong_fifo_result changed_receiver",
    "dynamic": "stale_source edited_id stale_header wrong_result wrong_extent",
    "unique": "stale_source edited_id stale_header wrong_result extra_release",
    "list": "stale_source edited_id stale_header wrong_result aliased_output",
    "search": "stale_source edited_id stale_header stale_selection wrong_result wrong_capacity foreign_end",
    "ring": "stale_source edited_id stale_header stale_selection reject_on_full stale_element",
    "refarray": "stale_source edited_id stale_header stale_ref_array stale_mini_vector "
                "wrong_result wrong_capacity foreign_dictionary",
    "mini": "stale_source edited_id stale_header wrong_result no_copy_failure stale_borrow",
    "history": "stale_source edited_id stale_header wrong_result uncaught_limit edited_handler",
    "fifo": "stale_source edited_id stale_header wrong_size aliased_output",
}
PY = ["python3", "-B"]
METER = "scripts/framework_measure.py"
CHECKER = "scripts/framework_replay.py"


def inventory():
    return dict(stages=STAGES, pending=PENDING, families=DENOMINATORS,
                extensions=EXTENSIONS, extension_totals=EXTENSION_TOTALS,
                historical=dict(revision=history.REVISION, snapshot=V1_SNAPSHOT,
                                outcomes=history.OUTCOMES, roles=history.ROLES, cases=39, native=156),
                transfer_trials=transfer_cost.TRIALS,
                snapshot_v3=V3_SNAPSHOT,
                historical_v2=dict(revision=REVISION_V2, tree=TREE_V2, stages=list(V2_STAGES)),
                round_three=dict(selection=round3.SELECTION, initial=round3.INITIAL,
                                 generators=round3.GENERATED, stages=list(round3.STAGES),
                                 audits=round3.history_audit.COUNTS),
                round_two=dict(selection=round2.SELECTION, initial=round2.INITIAL, generators=round2.GENERATED,
                               current=list(round2.CURRENT_STAGES), fresh_paired=round2.paired.EXPECTED,
                               reruns=round2.RESULTS, outcomes=round2.fix.STATUSES),
                round_one=dict(snapshot=round1.SNAPSHOT, current=list(round1.CURRENT_STAGES),
                               recheck=round1.RECHECK,
                               assisted=round1.ASSISTED, recheck_open=36, assisted_open=39),
                launch=SEEDS, boundaries=69, proof_inputs=309, fresh_seed=FRESH,
                fresh_per_family=6, fresh_inputs=96, rust_pass_ignore_filtered=RUST,
                arms=ARMS, tasks=21, targets=27, repetitions=["fresh", "repeat"],
                stress=40, generated_replay=[618, 96], ordinary=list(ORDINARY), controls=CONTROL_NAMES)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def obj(p):
    return json.loads(p.read_bytes())


def hash_text(text):
    return sha256(text.encode()).hexdigest()


def manifest(src):
    with (src / "verification/draws.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require(Counter(r["family"] for r in rows) == DENOMINATORS
            and len({r["source_sha256"] for r in rows}) == 308
            and len({(r["family"], r["structure_sha256"]) for r in rows}) == 138
            and Counter((r["seed"], r["kind"]) for r in rows)
            == {("20261218", "draw"): 96, ("8731209", "draw"): 96,
                ("20261219", "draw"): 48, ("20261219", "edge"): 69}, "frozen inventory")
    return rows


def build(c, src):
    for args in (["Iris"], ["theseus", "Theseus"]):
        c.call("lake", "--no-cache", "build", *args, cwd=src)
    c.call("sha256sum", "-c", "--quiet", "docs/LogicVersion.sha256", cwd=src)
    exe, pin = src / ".lake/build/bin/theseus", c.out / "theseus"
    if not c.replay:
        shutil.copy2(exe, pin)
    value = digest(pin)
    require(value == digest(exe) and os.access(pin, os.X_OK), "CLI mismatch")
    return dict(cli_sha256=value, version_sha256=digest(src / "docs/LogicVersion.sha256"))


def digest(file):
    with file.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def extra_imports():
    yield "Trial/Program", "Theseus/Trial/penalty.cpp", "Trial.program", []
    yield "Trial/Tariff/Program", "Theseus/Trial/Tariff/meter.cpp", "Trial.Tariff.program", []
    yield "Trial/Dial/Program", "Theseus/Trial/Dial/dial.cpp", "Trial.Dial.program", []
    def application(name, stem, key, *flags):
        return "Applications/" + name, "tests/framework/" + stem, "Applications." + key, list(flags)
    yield application("SignedProgram", "signed.cpp", "signedProgram")
    for key in ("strict", "permitted", "gate", "declined"):
        yield application("Stop" + key.capitalize(), key + ".cpp", "Stop." + key)
    yield application("HistoryGuard", "history_guard.cpp", "historyGuard",
                      "--link", "examples/library/mini_vector.hpp", "--include", "examples/library")
    yield application("SeekGuarded", "search_guarded.cpp", "SeekClient.guardedProgram",
                      "--link", "examples/library/search.hpp", "--include", "examples/library",
                      "--instantiate", "examples/library/search_selection.cpp")
    yield application("StrideHeader", "stride.hpp", "Stride.library", "--library")
    external = ("_Z10enter_roomv", "_Z9exit_roomv", "_Z11launch_tickRi", "_Z11launch_pairRi",
                "_Z9wait_tickv", "_Z9wait_pairv")
    yield application("StrideProgram", "stride.cpp", "Stride.program", "--link", "tests/framework/stride.hpp",
                      *(a for key in external for a in ("--external", key)))


def translations(c):
    folder = c.src / "Theseus"
    generated = {str(p.relative_to(folder)): digest(p) for p in folder.rglob("*.lean")
                 if "-- Generated by theseus import" in p.read_text().splitlines()[:5]}
    count = sum(p.startswith("Library/") for p in generated)
    log = c.call(*PY, "scripts/library_imports.py")
    require(f"Regenerated and checked {count} library translations" in log.read_text().splitlines(),
            "library manifest")
    remaining = {p for p in generated if not p.startswith("Library/")}
    cli = c.done["current-build"] / "theseus"
    for module, source, name, flags in extra_imports():
        key = module + ".lean"
        remaining.remove(key)
        target = c.out / key.replace("/", "-")
        options = ["--name", "Theseus." + name, *flags]
        c.call(cli, "import", source, target, *options, "--write")
        c.call(cli, "import", source, folder / key, *options)
        require(digest(target) == generated[key], f"regeneration mismatch for {key}")
    require(count > 0 and not remaining, f"unregenerated translations {remaining}")
    c.call(*PY, "tests/library_probes.py", "--native")
    c.call(*PY, "tests/framework_import.py")
    return generated


def tutorial(c):
    c.call(*PY, "scripts/logic_tutorial.py", "--clean")
    tools = c.mkdir("tools")
    names = ("bash", "printenv", "dirname", "cat", "cp", "mv", "mkdir", "grep", "sed", "wc", "timeout",
             "cmp", "mktemp", "rm", "git", "sha256sum", "clang++-22")
    for name in names:
        p = tools / name
        if not c.replay:
            p.symlink_to(shutil.which(name))
        require(os.readlink(p) == shutil.which(name), f"changed {name}")
    prefix = Path(c.call("lean", "--print-prefix").read_text().strip())
    path = os.pathsep.join(map(str, [prefix / "bin", tools]))
    require(not any(shutil.which(s, path=path) for s in ("python", "python3")), "Python on path")
    # The verifier runs lake env printenv LEAN_PATH from the repository.
    deps = c.call("lake", "env", "printenv", "LEAN_PATH", PATH=path)
    require(deps.read_text().strip() and shutil.which("printenv", path=path),
            "missing external verification dependencies")
    log = c.call("bash", "tests/framework_driver.sh", PATH=path)
    require("External driver checked both answers, stale inputs, reports and evidence controls"
            in log.read_text().splitlines(), "external driver")
    tutorial_log = c.call("bash", "examples/tutorial/check.sh", str(c.src), PATH=path)
    lines = tutorial_log.read_text().splitlines()
    for line, count in (
            ("Verified receipt.cpp with result 20, including link, safety, witness and dependency audit", 1),
            ("Verified checkout.cpp with result 14, including link, safety, witness and dependency audit", 2),
            ("Tutorial passed stale, bound and answer controls, two callers and custom framing.", 1)):
        require(lines.count(line) == count, f"missing or repeated tutorial check {line}")
    return dict(clean=True, external=True, python_on_user_path=False, tutorial_callers=2, custom_frame=True)


def suite(c, fuzz):
    opts = {"EPHYRA_SEED": "20261218"} if fuzz else {}
    log = c.call("scripts/check.sh", *(["--fuzz"] if fuzz else []), **opts)
    text = log.read_text()
    audits = re.findall(r"^Audited (\d+) declarations and (\d+) C\+\+ proof scripts$", text, re.M)
    claims = re.findall(r"^#print axioms (\S+)", (c.src / "tests/Audit.lean").read_text(), re.M)
    require(len(audits) == 1 and int(audits[0][0]) == len(set(claims)) > 0
            and int(audits[0][1]) > 0, "ordinary audit inventory")
    for marker, expected in zip(("frontend: ", "CLI passed ", "Exploration passed "), ORDINARY, strict=True):
        require([s for s in text.splitlines() if s.startswith(marker)] == [expected],
                f"changed ordinary inventory {marker}")
    result = dict(claims=len(set(claims)), scripts=int(audits[0][1]))
    if fuzz:
        rows = re.findall(r"^test result: ok\. (\d+) passed; 0 failed; (\d+) ignored; "
                          r"0 measured; (\d+) filtered out;", text, re.M)
        require([list(map(int, row)) for row in rows] == RUST, f"Rust inventory {rows}")
        result["rust"] = RUST
        c.call(*PY, "fuzz/coverage.py", "--check", log)
    return result


def central(c):
    c.mkdir("tests")
    target = c.out / "tests/Audit.olean"
    c.call("lake", "env", "lean", "-o", target, "tests/Audit.lean")
    env = dict(LEAN_PATH=c.out, LEAN_NUM_THREADS=2)
    log = c.call("lake", "env", "lean", "--run", "scripts/ReplayInventory.lean",
                 "--closure", "tests.Audit", **env)
    lines = log.read_text().splitlines()
    paths = dict(line.split("\t") for line in lines)
    require(len(paths) == len(lines) and Path(paths["tests.Audit"]) == target, "shadowed audit")
    expected = {"Theseus." + str(p.relative_to(c.src / "Theseus").with_suffix("")).replace("/", ".")
                for part in ("Framework", "Applications")
                for p in (c.src / "Theseus" / part).rglob("*.lean")}
    expected.add("Theseus.Framework")
    require(expected <= paths.keys(), f"unreplayed modules {sorted(expected - paths.keys())}")
    for mod in expected:
        target_file = c.src / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".olean")
        require(Path(paths[mod]).resolve() == target_file.resolve(), f"shadowed {mod}")
    replay = c.call("lake", "env", "leanchecker", "--fresh", "-v", "tests.Audit", **env)
    require(replay.read_text().splitlines() == ["replaying tests.Audit with --fresh"],
            "fresh replay acknowledgement")
    return dict(modules=len(paths), project=sum(m.startswith("Theseus.") for m in paths),
                scoped=len(expected), root_sha256=digest(target))


def measure(c, arm):
    src = c.launch if arm == "legacy" else c.src
    pinned = c.done["launch-build" if arm == "legacy" else "current-build"] / "theseus"
    env = dict(THESEUS_PROJECT=src, THESEUS=pinned, THESEUS_BASELINE=c.launch)
    plan = f"verification/measurement-{arm}.json"
    out = c.out / "runs"
    logs = [c.call(*PY, METER, action, plan, out, **env) for action in ("run", "report")]
    summary = obj(out / "summary.json")
    require(logs[0].read_bytes() == logs[1].read_bytes() and obj(logs[0]) == summary,
            "measurement report drift")
    cases = obj(c.src / plan)["cases"]
    expected = {(r["id"], r["target"], label) for r in cases for label in ("fresh", "repeat")}
    rows = summary["rows"]
    require(summary["scope"] == "comparison" and summary["eligible"]["completed_tasks"] == 21
            and len(expected) == len(rows) == 54 and expected ==
            {(r["id"], r["target"], r["pass"]) for r in rows}
            and all(r["outcome"] == "complete proof" and not r["failure"] for r in rows),
            f"incomplete {arm} trial")
    return summary["eligible"]


def effort(c):
    out = c.out / "cost"
    env = dict(THESEUS_BASELINE=c.launch)
    c.call(*PY, "scripts/framework_cost.py", "verification/measurement-framework.json", out,
           "--baseline-source", c.launch, **env)
    c.call(*PY, "tests/framework_cost.py", "--calibrate", out, **env)
    baseline = c.call(*PY, METER, "effort", "--baseline-source", c.launch, **env)
    require(baseline.read_bytes() == (c.src / "verification/baseline-effort.json").read_bytes(),
            "legacy cost mismatch")
    metrics = obj(out / "effort.json")
    for name in ("spans", "replacement"):
        log = c.call(*PY, METER, "effort", "--baseline-source", c.launch,
                     "--replacement", out / f"{name}.json", **env)
        require(obj(log) == metrics[name] and len(metrics[name]["matched"]["tasks"]) == 21,
                f"cost mismatch for {name}")
    c.call(*PY, "scripts/framework_shared.py", out, **env)
    return {key: {role: data["median"] for role, data in metrics[key]["matched"]["family"].items()}
            for key in ("spans", "replacement")}


def one_dir(folder):
    entries = [p for p in folder.iterdir() if p.is_dir()]
    require(len(entries) == 1 and not entries[0].is_symlink(), f"expected one result in {folder}")
    return entries[0]


def legacy_run(folder):
    path = Path((folder / "000.log").read_text().splitlines()[0])
    require(path.parent == folder / "tmp" and path.is_dir() and not path.is_symlink(), "redirected proof")
    return path


def launch_controls(row):
    if row["kind"] == "draw" and row["index"] == "0":
        return CONTROL_NAMES[row["family"]].split()
    return []


def validate_controls(expected, results):
    count = 0
    for row, result in zip(expected, results, strict=True):
        names = launch_controls(row)
        require(result["controls"] == names,
                f"launch controls changed for {row['family']} {row['kind']} {row['index']}")
        count += len(names)
    require(count == 71, "launch controls")
    return count


def proof_origin(src, build, folder, *, legacy=None):
    """Both generated arms use the current detached checkout, including the legacy scripts."""
    copy = folder / "theseus"
    revision = (src / ".git/HEAD").read_text().strip()
    require(re.fullmatch(r"[a-f0-9]{40}", revision), "expected detached generated campaign checkout")
    origin = dict(cli=digest(build / "theseus"), revision=revision, ephyra="0.0.1")
    require(copy.is_file() and not copy.is_symlink() and digest(copy) == origin["cli"],
            "generated campaign CLI differs from current build")
    if legacy is not None:
        origin["api"] = digest(src / "docs/LogicVersion.sha256")
        versions = [row["versions"] for row in legacy]
    else:
        versions = [obj(folder / "versions.json")]
    require(versions and all(v.get(k) == want for v in versions for k, want in origin.items()),
            "wrong generated campaign provenance")
    return origin


def launch(c, seed):
    c.call(*PY, "fuzz/proof_campaign.py", *(["--boundaries"] if seed == "20261219" else []),
           EPHYRA_SEED=seed, EPHYRA_TESTS=SEEDS[seed])
    folder = legacy_run(c.out)
    results = obj(folder / "results.json")
    origin = proof_origin(c.src, c.done["current-build"], folder, legacy=results)
    expected = [r for r in manifest(c.src) if r["seed"] == seed]
    for record, row in zip(results, expected, strict=True):
        case = record["case"]
        point = row["index"] if row["kind"] == "edge" else seed + ":" + row["index"]
        require(record["kind"] == row["kind"] and record["point"] == point
                and all(case[k] == int(row[k]) for k in ("shape", "n", "k"))
                and case["family"] == row["family"] and record["sha256"] == row["source_sha256"]
                and hash_text(json.dumps(record["spec"], sort_keys=True, separators=(",", ":")))
                == row["spec_sha256"] and hash_text(record["structure"]) == row["structure_sha256"]
                and record["stage"] == "complete" and record["after"] == "pass"
                and len(record["native"]) == 4 and "error" not in record, f"mismatch {row}")
    count = validate_controls(expected, results)
    return dict(cases=len(results), controls=count, origin=origin,
                witnesses=sum(r["witnesses"] for r in results))


def framework(c, fresh):
    out = c.out / "campaign"
    settings = ["--seed", str(FRESH), "--tests", "6"] if fresh else ["--frozen"]
    for action in ("run", "check"):
        c.call(*PY, "fuzz/framework_campaign.py", action, out, *settings)
    data = obj(out / "report.json")
    expected = {k: 6 for k in DENOMINATORS} if fresh else DENOMINATORS
    n = sum(expected.values())
    require(data["families"] == expected and set(data["parts"]) == set(GROUPS)
            and data["complete_frozen"] == (not fresh) and data["totals"]["passed"] == n
            and data["planned"] == n and data["totals"]["native"] == 4*n,
            "incomplete generated campaign")
    for group in GROUPS:
        proof_origin(c.src, c.done["current-build"], one_dir(out / group))
    return {k: v for k, v in data.items() if k != "parts"}


def replay(c, group, fresh):
    if group in SEEDS:
        folder = legacy_run(c.done["proof-" + group])
        n = len(obj(folder / "results.json"))
    else:
        campaign = c.done["fresh" if fresh else "frozen"] / "campaign"
        folder = one_dir(campaign / group)
        n = obj(campaign / group / "report.json")["passed"]
    out = c.out / "checked"
    c.call(*PY, CHECKER, "cases", folder, out)
    result = obj(out / "summary.json")
    require(result["planned"] == result["passed"] == len(result["rows"]) == n and
            result["complete"] and not result["failures"], "case replay incomplete")
    return dict(cases=n, modules=result["module_count"])


def replay_reports(data, paths, fresh):
    """Match the checked inputs by path and digest, including shared modules per case."""
    expected = {"framework": (96, 678)} if fresh else {"launch": (309, 856), "framework": (309, 2144)}
    cases, modules = Counter(), Counter()
    for d, item in zip(paths, data["reports"], strict=True):
        source = d / "summary.json"
        prior = obj(source)
        kind = prior["kind"]
        require(prior["complete"] and item == dict(
            path=str(d.resolve()), sha256=digest(source), kind=kind, input=prior["input"],
            count=prior["passed"], modules=prior["module_count"]), "wrong generated replay report")
        cases[kind] += item["count"]
        modules[kind] += item["modules"]
    require(dict(cases) == {k: n for k, (n, _) in expected.items()}
            and dict(modules) == {k: m for k, (_, m) in expected.items()}
            and data["module_count"] == sum(modules.values()), "generated replay inventory")


def emitter_cost(c, paths):
    controls = c.call(*PY, "tests/framework_emitter_cost.py")
    require(controls.read_text().strip() == "emitter controls passed", "emitter controls")
    output = c.out / "emitters.json"
    legacy = [legacy_run(c.done["proof-" + seed]) for seed in SEEDS]
    archives = ["--campaign", c.done["frozen"] / "campaign", "--legacy", *legacy, "--checked", *paths]
    cmd = [*PY, "scripts/framework_emitter_cost.py"]
    report = obj(c.call(*cmd, "write", output, *archives))
    require(report == obj(c.call(*cmd, "check", output, *archives)), "emitter summary changed")
    data = obj(output)
    require(report["replay_bound"] is True and data["replay_bound"] is True
            and data["combined_emitters"] == report["combined_emitters"]
            and data["additional_emitters"] == report["additional_emitters"], "unbound emitter summary")
    summary = {}
    for key, uses, files, imports in (("launch", 856, 842, 309), ("framework", 2144, 1952, 310)):
        arm = data[key]
        totals = arm["totals"]
        require(totals == report[key] and arm["coverage"]["full"] and arm["coverage"]["by_family"] == DENOMINATORS
                and totals["cases"] == len(arm["rows"]) == 309 and totals["distinct_cpp"] == 308
                and totals["uses"]["files"] == uses and totals["generated"]["files"] == len(arm["modules"]) == files
                and totals["translation_subset"]["files"] == imports and totals["emitters"]["tokens"] > 0
                and set(arm["families"]) == set(DENOMINATORS), f"incomplete {key} emitter accounting")
        summary[key] = {k: totals[k] for k in ("emitters", "generated", "translation_subset", "literal_copy_subset")}
    require(report["combined_emitters"]["tokens"] == summary["launch"]["emitters"]["tokens"]
            + report["additional_emitters"]["tokens"], "emitter overlap")
    return dict(**summary, sha256=digest(output), combined=report["combined_emitters"],
                additional=report["additional_emitters"])


def aggregate(c, fresh):
    groups = GROUPS if fresh else REPLAY
    paths = [c.done[("fresh-" if fresh else "") + "replay-" + g] / "checked" for g in groups]
    args = list(paths)
    if not fresh:
        args += ["--require-framework", "--require-launch"]
    out = c.out / "checked"
    c.call(*PY, CHECKER, "fresh", out, *args)
    data = obj(out / "summary.json")
    require(data["complete"] and data["fresh"] and not data["failures"]
            and data["passed"] == (96 if fresh else 618), "aggregate replay incomplete")
    replay_reports(data, paths, fresh)
    if fresh:
        expected = sorted((family, f"{FRESH}:{i}") for family in DENOMINATORS for i in range(6))
        actual = sorted((row["family"], row["point"]) for item in args
                        for row in obj(item / "summary.json")["rows"])
        require(expected == actual, "fresh seed replay key mismatch")
    else:
        require(all(data["coverage"][key]["full"] for key in ("framework", "launch")),
                "frozen replay key mismatch")
    summary = dict(cases=data["passed"], closure=len(data["closure"]), modules=data["module_count"])
    if not fresh:
        summary["emitter_cost"] = emitter_cost(c, paths)
    return summary


def tables(c):
    c.call("git", "diff", "--check", "509b0b64bfcbb5d89ede1c4fb648d653248736f8", "HEAD")
    c.call("git", "status", "--porcelain", "--ignored")
    arms = [obj(c.done["measurement-" + arm] / "runs/summary.json") for arm in ARMS]
    metrics = obj(c.done["effort"] / "cost/effort.json")
    lines = ["# Matched judgments", "",
             "Times sum all target rows in a task. Repeats use the same sources and warm dependencies.",
             "Automatic credit requires success on every target of the task.", "",
             "| Task | Targets | Automatic | Classes | Launch s | Repeat s | Current s | Repeat s |",
             "|---|---:|---|---|---:|---:|---:|---:|"]
    keys = ("id", "target", "pass", "sources", "shape", "eligible")
    for left, right in zip(arms[0]["rows"], arms[1]["rows"], strict=True):
        require(all(left[k] == right[k] for k in keys), f"arms differ at {left['target']}")
    tasks = sorted({row["id"] for row in arms[0]["rows"]})
    for task in tasks:
        current = [r for r in arms[1]["rows"] if r["id"] == task and r["pass"] == "fresh"]
        times = [sum(r["wall_s"] for r in arm["rows"] if r["id"] == task and r["pass"] == p)
                 for arm in arms for p in ("fresh", "repeat")]
        classes = ", ".join(sorted({r["class"] for r in current}))
        credit = "yes" if all(r["automatic"] for r in current) else "no"
        lines.append(f"| {task} | {len(current)} | {credit} | {classes} | "
                     + " | ".join(f"{t:.3f}" for t in times) + " |")
    for view, label in (("spans", "By declaration range"), ("replacement", "By full module")):
        table = metrics[view]["matched"]
        require(sorted(table["tasks"]) == tasks, "inconsistent cost denominator")
        lines += ["", "## " + label, "", "| Scope | Family | Mechanical tokens | Reduction | "
                  "All authored tokens | Reduction |", "|---|---|---:|---:|---:|---:|"]
        for kind, summary in sorted(table["family"].items()):
            for family, row in sorted(summary["rows"].items()):
                cells = [kind, family]
                for category in ("mechanical", "authored"):
                    x = row[category]
                    reduction = "n/a" if x["reduction"] is None else f"{x['reduction']:.1%}"
                    cells += [f"{x['before']} → {x['after']}", reduction]
                lines.append("| " + " | ".join(cells) + " |")
            med = summary["median"]
            lines.append(f"| {kind} | Median | | {med['mechanical']:.1%} | | {med['authored']:.1%} |")
    lines += ["", "## Generated inputs", "",
              "| Sample | Rows | Sources | Shapes | Automatic clients | Assisted clients | Native runs |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for phase in ("frozen", "fresh"):
        r = obj(c.done[phase] / "campaign/report.json")
        lines.append(f"| {phase} | {r['planned']} | {r['sources']} | {r['shapes']} | "
                     f"{r['totals']['automatic_clients']} | {r['assisted_clients']} | {r['totals']['native']} |")
    text = "\n".join(lines) + "\n"
    c.save("comparison.md", text)
    # Independent detail on the already counted annotations and timed stages.
    cost = c.done["effort"] / "cost"
    measured = [c.done["measurement-" + arm] / "runs" for arm in ARMS]
    reader = "tests/framework_overlay_read.py"
    c.call(*PY, reader)
    controls = c.call(*PY, reader, "--evidence", cost, *measured, c.launch)
    require(controls.read_text().splitlines() == [
        "Two serial arms, 750 stages and eight annotated ranges checked"], "supplement controls")
    extra = c.call(*PY, "scripts/framework_overlay.py", cost, *measured, "--launch", c.launch)
    detail = obj(extra)
    require(detail["schema"] == 1 and set(detail["timing"]) == set(ARMS), "measurement supplement")
    for arm, folder, expected in zip(ARMS, measured, (372, 378), strict=True):
        report = detail["timing"][arm]
        require(report["summary"] == digest(folder / "summary.json")
                and report["inputs"] == digest(folder / "inputs.json")
                and report["machine"] == digest(folder / "machine.json")
                and len(report["rows"]) == 54 and report["stages"] == expected
                and sum(len(r["stages"]) for r in report["rows"]) == expected,
                f"incomplete measurements for {arm}")
    guide = detail["guidance"]
    require(len(guide["rows"]) == 8 and guide["plan_hints"] == dict(lines=18, tokens=258)
            and guide["selected_union"] == dict(lines=62, tokens=862)
            and guide["invariant_union"] == metrics["spans"]["after"]["combined"]["invariant"]
            and detail["cost"]["effort.json"] == digest(cost / "effort.json"),
            "guided input accounting")
    c.save("supplement.json", extra.read_text())
    c.save("supplement.md", detail["markdown"])
    summaries, rendered = transfer_cost.render(c.done)
    c.save("transfer.md", rendered)
    c.save("transfer.json", json.dumps(summaries, sort_keys=True, indent=2) + "\n")
    return dict(tasks=len(tasks), table_sha256=hash_text(text), supplement_sha256=digest(extra),
                transfer_sha256=hash_text(rendered), trials=len(summaries))


# Extra campaigns deliberately keep their native record formats. Check their
# selectors against an independent invocation of the pinned generator, then
# check the exact artifact inventory rather than treating an exit code as proof.
STREAMS = {
    "source_views": "order scopes call style n",
    "effect_clients": "form calls order initial style",
    "argument_orders": "operands expression observation style n",
    "scoped_clients": "",
}
CLIENTS = {"range_clients", "borrowed_clients", "circular_clients"}
SCRIPTS = {"automatic_guard", "automatic_owner", "integral_casts", "member_unwind"}


def variant_plan(entry, i, variant):
    driver = entry["script"][0]
    modules, reject, reports = list(entry["modules"]), list(entry["reject"]), entry["reports"]
    path, status = f"{i:03d}-{variant}/result.json", "complete"
    if driver in {"source_views", "effect_clients", "argument_orders", "borrowed", "scoped_clients"}:
        path = f"case-{i}/manifest.json"
    if driver == "source_views":
        path = f"case-{i}/{variant}/manifest.json"
        (modules if variant == "original" else reject).append("Body")
        reports = {"original": 5, "callee": 3, "update": 4}[variant]
    elif driver in ("borrowed_clients", "circular_clients", "renewals"):
        path, status = f"{i:03d}/result.json", "pass"
    elif driver in ("range_proofs", "range_clients"):
        status = "pass"
        if driver == "range_clients":
            # The client driver enumerates the flattened list of (point, kind)
            # tasks. The body driver numbers points before expanding the kinds.
            path = f"{2*i + ('paint', 'reverse').index(variant):03d}-{variant}/result.json"
        if driver == "range_proofs" and i == 0 and variant == "paint":
            modules.append("Refute")
            reject += ["OneBranch", "Short", "Weak"]
            reports += 1
    elif driver == "condition_proofs":
        path, status = f"{i:04d}/record.json", "Check"
        if i == 0:
            reject += ["Cleanup", "Exceptional", "Missing"]
    elif driver == "branch_vcs":
        path, status = f"{i}/application.json", "Final"
    elif driver == "mixed_locals":
        path = f"{2*i + int(variant == 'unique'):03d}-{variant}/result.json"
        if variant == "list" and "--series" in entry["script"]:
            reports += 2
        if i == 0:
            reject += ["Wrong", "Missing"]
    elif driver in ("search_clients", "history_clients", "growth_body"):
        path = f"{i:04d}-{variant}/record.json"
        if variant == "increment":
            modules, reject, reports = [], ["Theseus.Applications.Growth.Iteration"], 0
    return path, status, sorted(modules), sorted(reject), reports


def check_extension_input(entry, row, values, point, variant):
    driver, stream = entry["script"][0], entry["stream"]
    require(all(type(v) is int for v in values) and len(values) == (5 if stream in STREAMS else 3),
            "extension draw arity")
    if driver == "renewals":
        actual, expected = row["spec"]["input"], values
    elif driver == "branch_vcs":
        actual, expected = row["case"], dict(family="branch", input=values)
    elif driver == "borrowed":
        actual, expected = row["input"], values
    elif driver == "scoped_clients":
        actual, expected = row["case"], values
        require(row["replay"] == point, "worker key")
    else:
        actual = row["case"]
        if stream in STREAMS:
            expected = dict(zip(STREAMS[stream].split(), values, strict=True))
            if driver == "mixed_locals":
                expected["family"] = variant
                form = ("outer" if expected["order"] >= 2 else "literal") if "--returns" in entry["script"] else None
                series = "--series" in entry["script"] and variant == "list"
                require(row["spec"].get("return_form") == form and row["spec"].get("series", False) is series
                        and row["audited"] == (9 if series else 7), "mixed mode drift")
        else:
            expected = dict(family=stream, shape=values[0], n=values[1], k=values[2])
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"extension input mismatch {driver} {point} {variant}")
    if driver not in {"branch_vcs", "growth_body", "history_clients", "search_clients",
                      "scoped_clients", "renewals"}:
        require(row["point"] == point, "extension point mismatch")
    if driver in SCRIPTS | {"source_views"}:
        require(row["variant"] == variant, "extension layout")
    if driver in ("history_clients", "search_clients"):
        require(row["guard"] is (variant == "guarded") and row["automatic"] is (stream != "mini"),
                "wrong guarded or assisted class")
    if driver in CLIENTS:
        require(row["automatic_client"] is True and row["assisted_body"] is (driver != "circular_clients"),
                "wrong automatic client or assisted body class")
    if driver == "circular_clients":
        require(row["loops"] is (variant == "loop"), "traversal mode")
    if driver == "growth_body":
        require(row["changed"] is (variant == "increment"), "wrong growth control")
    if driver in {"range_proofs", "range_clients"}:
        require(row["kind"] == variant and row["audited"] is True, "range audit")
    if driver == "exception_boundary":
        require(row["strict"] is variant.endswith("stop") and row["constructor"] is variant.startswith("ctor"),
                "boundary class")
    if driver == "source_views":
        require(row.get("rejection") == {"callee": "lookup", "update": "arithmetic"}.get(variant),
                "source selection or arithmetic rejection")
    if driver == "range_proofs":
        require(row["assisted"] is True and row["automatic"] is False, "wrong range class")
    if driver == "condition_proofs":
        logs = {mod: transcript(row["commands"][mod]) for mod in ("Clearing", "SlotUpdate", "Releasing")}
        history.same(conditions.totals(logs), row["conditions"], "condition totals")


def transcript(step, status=0):
    require(step["status"] == status, "extension command status")
    return step["stdout"] + step["stderr"]


DISPOSAL_READERS = ["fuzz/source_views.py", "fuzz/disposal.py", "tests/LogicDependencies.lean"]


def disposal_reader():
    return history.load_readers(history.PROJECT, [*history.FUZZ_READERS, *DISPOSAL_READERS[:2]])["disposal"]


def check_disposal(row, folder):
    case = row["case"]
    s, n, k = case["shape"], case["n"], case["k"]
    require(row["variant"] == "array" and row["automatic"] is False and row["assisted"] is True
            and row["coalesced"] is True and 0 <= s < 12 and 0 <= n <= 240 and 0 <= k <= 5,
            "array destruction class")
    index = s % k if k else None
    answer = n + (index if k else 6)
    require(row["spec"] == dict(index=index, allowed=[answer], events=[
        ["acquire", "array", k], ["release", "array", k], ["boundary", 0]]), "array model")
    require(re.fullmatch(rf"allocation acquire ([1-9][0-9]*) array {k}\n"
                         rf"allocation release \1 array {k}\nallocation boundary 0\n",
                         row["allocations"]), "array retirement identity")
    header, caller = folder / "adjust.hpp", folder / "case.cpp"
    require(not header.is_symlink() and digest(header) == row["header_sha256"]
            and row["caller_sha256"] == digest(caller), "changed array sources")
    commands = row["commands"]
    proof = disposal_reader()
    require(row["ownership_controls"] == list(proof.OWNERSHIP_CONTROLS), "array control inventory")
    for name, code in proof.OWNERSHIP_CONTROLS.items():
        require((folder / f"{name}.lean").read_text() == code, "array ownership control changed")
        proof.check_control(name, transcript(commands[name], 1))
    require((folder / "Body.lean").read_text() == proof.BODY + proof.EXCLUSION + proof.RULE
            and (folder / "Audit.lean").read_text() == proof.audit(), "array proof or audit changed")
    for module in ("Library", "Program"):
        src = folder / (module + ".lean")
        require(row["header_sha256"] in src.read_text() and digest(src) == row[module + "_sha256"]
                and transcript(commands["stale-" + module], 1).startswith("Missing or stale translation ")
                and commands["read-" + module]["status"] == 0, "changed array imports")
    line, col = next((i, line.index("delete[]") + 1)
                     for i, line in enumerate(header.read_text().splitlines(), 1) if "delete[]" in line)
    site = f"adjust.hpp:{line}:{col}"
    wrong = transcript(commands["Wrong"], 1)
    require(site == row["control_site"] and site in wrong and wrong.count("error:") == 2
            and "error: Tactic `assumption` failed" in wrong and "error: unsolved goals" in wrong
            and "target : Disposable m false Ty.int 1 q" in wrong
            and "⊢ Disposable (Library.OneField.ending m (samples id root member)) true" in wrong,
            "array policy rejection")
    require(sorted(transcript(commands["kernel"]).splitlines()) == sorted("replaying " + mod for mod in
            ("Library", "Body", "Program", "Link", "Witness", "Audit")), "array replay")


def extension_observations(driver, row, folder, point):
    spec, commands = row["spec"], row.get("commands", {})
    if driver == "disposal":
        check_disposal(row, folder)
    if driver == "scoped_clients":
        for tag, history in zip(("CXX-O0", "CXX-O2", "CLANGXX-O0", "CLANGXX-O2"), row["native"], strict=True):
            out = transcript(commands[tag], spec["exit"])
            require(history == [list(map(int, s.split())) for s in out.splitlines()]
                    and history in spec["histories"], "worker history")
        return "complete companion" if row["complete_companion"] else "schedules"
    if driver == "exception_boundary":
        result = spec["output"] + "\n"
        require(transcript(commands["fixed"], 5 if row["strict"] else 0) == result
                and transcript(commands["search"]) == "complete\n" + result
                and list(map(int, transcript(commands["native"]).splitlines())) == [spec["native"]]*4,
                "exception observation")
        return "complete"
    if driver == "growth_body" and row["changed"]:
        require("native" not in row, "growth negative executed")
        return "proof control"
    allowed = [spec["answer"]] if driver == "renewals" else spec["allowed"]
    outputs = [f"ok {n}" for n in allowed]
    native = row["native"]
    require(len(native) == 4 and all(type(x) is int for x in native), "extension native inventory")
    category = "complete"
    if "search" in row:
        require(row["fixed"].rstrip("\n") in outputs and row["diagnostics"] == "",
                "extension fixed execution")
        if row["search_status"] == 6:
            require(driver in {"range_clients", "range_proofs", "condition_proofs"}
                    and row["coalesced_complete"] is True and row["search"].startswith("incomplete nodes\n"),
                    "unresolved search cutoff")
            search, category = transcript(commands["coalesced"]), "coalesced retry"
        else:
            require(row["search_status"] == 0, "extension incomplete search")
            search = row["search"]
            if row["coalesced"]:
                category = "coalesced"
    else:
        require(row["complete"] is True and transcript(commands["fixed"]).strip() in outputs
                and list(map(int, transcript(commands["native"]).splitlines())) == native,
                "extension fixed or native observation")
        key = "all"
        if "retry-all" in commands:
            require(driver == "borrowed" and transcript(commands["all"], 6).startswith("incomplete nodes\n"),
                    "unexpected search retry")
            key, category = "retry-all", "larger budget"
        search = transcript(commands[key])
    lines = search.splitlines()
    require(lines[:1] == ["complete"] and sorted(lines[1:]) == sorted(outputs), "extension outcomes")
    outside = [[i, n] for i, n in enumerate(native) if n not in allowed]
    if driver == "argument_orders":
        require(row["outside"] == outside, "unrecorded order discrepancy")
        if outside:
            # Narrower than --report-d1. Only the one published replay may recur.
            require(point == "427007:1" and allowed == [153, 172] and native == [188, 188, 153, 153]
                    and row["digest"] == digest(folder / "case.cpp")
                    == "83da0dc8f15733890f48135f6b8ac1a410e5871a2658f6198339860f47cd7e3a",
                    "unclassified native discrepancy")
            return "D1 mismatch"
    require(not outside, "extension native mismatch")
    return category


def check_invocation(script, series):
    if series:
        # Both public proofs must have exactly the same type. The report
        # also regenerates the entire file, including its imports.
        require(script.count("theorem ") == 2, "changed invocation count")
        _, first, second = script.split("theorem ")
        left, _, ordinary = first.partition(":=")
        right, _, folded = second.partition(":=")
        require(left.startswith("client ") and right == "folded " + left.removeprefix("client ")
                and ordinary.split() == ["by", "cpp_client"]
                and folded.split() == "by cpp_series storage start push test end Campaign".split(),
                "changed series or caller invocation")
    else:
        require(re.search(r":=\s*by\s+cpp_client\s+end\s+\w+\s*$", script), "changed caller invocation")


def renewal_rejection(name, log):
    packets = [json.loads(line) for line in log.splitlines() if line.startswith('{"obligations":')]
    require(log.count("error:") == 1 and "error: unsolved goals" in log
            and len(packets) == 1 and packets[0]["schema"] == packets[0]["remaining"] == 1
            and len(packets[0]["obligations"]) == 1, "renewal rejection")
    goal = packets[0]["obligations"][0]
    route = {"Reserved": "ready", "Missing": "take"}.get(name, "restore")
    require(goal["id"] == "renew." + route and goal["class"] == (
        "lifetime" if name == "Reserved" else "footprint") and
        goal["span"]["first"].startswith("case.cpp:") and goal["assumptions"] and goal["resources"],
        "renewal obligation")
    if route != "restore":
        return
    left, sep, right = " ".join(goal["goal"].split()).partition(" ⊢ ")
    owner = "owner γ a.block Storage.auto Ty.int 1"
    counts = {"WithoutOwner": (0, 1), "LostOwner": (1, 0), "Duplicate": (1, 2), "Stale": (1, 1)}
    require(sep and (left.count(owner), right.count(owner)) == counts[name]
            and "cell γ a (b.generation + 1)" in left and
            ("cell γ a b.generation" if name == "Stale" else "cell γ a (b.generation + 1)") in right,
            "changed renewal frame")


def extension_proofs(driver, folder, row, modules, reject, reports):
    from axiom_report import check_axioms
    source, program = folder / "case.cpp", folder / "Program.lean"
    require(not source.is_symlink() and not program.is_symlink() and digest(source) in program.read_text(),
            "extension source changed")
    if driver in CLIENTS | {"automatic_owner", "automatic_guard", "mixed_locals", "search_clients"} or (
            driver == "history_clients" and row["automatic"]):
        mod = "Use" if driver in CLIENTS else ("Caller" if driver in {"search_clients", "history_clients"}
                                                else "Open")
        script = (folder / (mod + ".lean")).read_text()
        check_invocation(script, driver == "mixed_locals" and row["spec"].get("series", False))
    commands = dict(row.get("commands", {}))
    if driver == "branch_vcs":
        branch = obj(folder / "record.json")
        require(len(row["routes"]) == 5 and len(set(row["routes"])) == 5, "branch route inventory")
        commands.update(branch["commands"])
    if driver == "growth_body":
        commands = {name.removesuffix(".lean"): cmd for name, cmd in commands.items()}
    if driver == "condition_proofs":
        require(sorted(row["rejected"]) == reject and row["rejected"]["Replay"] == row["rejected"]["Weak"],
                "condition rejection inventory")
    if driver in ("search_clients", "history_clients"):
        prefix = ["stale_source", "edited_id", "stale_header"] if driver == "history_clients" else []
        require(sorted(row["controls"]) == sorted(prefix + reject), "client rejection inventory")
    if driver == "automatic_owner" and reject:
        require(row["controls"] == ["refutation", "wrong caller"], "gated controls")
    require(sorted(p.stem for p in folder.glob("*.olean")) == modules, "extension module inventory")
    count = 0
    for name in modules + reject:
        stem = Path(name.replace(".", "/"))
        source = folder / stem.with_suffix(".lean")
        binary = folder / stem.with_suffix(".olean")
        require(source.is_file() and not source.is_symlink(), f"missing source {source}")
        if name in commands:
            log = transcript(commands[name], int(name in reject))
        else:
            require(driver in SCRIPTS | {"mixed_locals"}, f"missing log {name}")
            log = (folder / stem.with_suffix(".log")).read_text()
        if name in reject:
            require("error:" in log and not binary.exists(), f"missing diagnostic {name}")
            if driver == "renewals":
                renewal_rejection(name, log)
            if driver == "growth_body":
                require("Syntax.rhs" in log and "Eval.lit" in log, "changed increment diagnostic")
            continue
        require(binary.is_file() and not binary.is_symlink() and binary.stat().st_size > 128
                and "error:" not in log, f"missing compiled extension {name}")
        text = source.read_text()
        if "#print axioms " in text:
            namespaces = dict(argument_orders="Orders", borrowed="Views", source_views="Views",
                              scoped_clients="Views", effect_clients="Views", branch_vcs="Check",
                              condition_proofs="Erase", growth_body="Probe", search_clients="Probe")
            count += check_axioms(text, log, namespaces.get(driver, "Campaign"))
    require(count == reports, f"{driver} axiom inventory {count} instead of {reports}")
    if "axiom_reports" in row:
        require(row["axiom_reports"] == reports, "changed axiom count")
    if driver == "growth_body" and not row["changed"]:
        fresh = row["rebuilt"]
        require("Theseus.Applications.Growth.Body" in fresh and "Theseus.Library.Mini.Library" in fresh
                and len(set(fresh)) == len(fresh), "incomplete growth rebuild")
        for name in fresh:
            binary = folder / (name.replace(".", "/") + ".olean")
            require(binary.is_file() and not binary.is_symlink() and not transcript(commands[name]).strip(),
                    "missing rebuilt growth proof")
        modules = fresh + modules
    return modules


def extension_summary(driver, folder, points, records, outcomes):
    n = len(records)
    if driver == "range_proofs":
        data = obj(folder / "samples.json")
        require([p[1] for p in data] == points, "range selector")
        return
    data = obj(folder / "summary.json")
    if driver == "renewals":
        require(data == [[p, True] for p in points] and
                [p[0] for p in obj(folder / "plan.json")["inputs"]] == points, "renewal selector")
        return
    if driver in SCRIPTS:
        require(data == dict(total=n, failures=[]) and
                [p[1] for p in obj(folder / "inputs.json")["cases"]] == points, "script selector")
        return
    require(not data.get("failed", data.get("failures", True)), "extension failures")
    if driver == "argument_orders":
        require(data["report_d1"] is True and [p[0] for p in data["planned"]] == points,
                "argument order labels")
        names = [f"case-{i}" for i in range(n)]
        bad = {name: [[0, 188], [1, 188]] for name, outcome in zip(names, outcomes, strict=True)
               if outcome == "D1 mismatch"}
        require(data["native_mismatches"] == bad and data["recorded_d1"] == list(bad)
                and data["proof_passed"] == names and data["passed"] == [p for p in names if p not in bad],
                "order discrepancy inventory")
        return
    if driver == "disposal":
        require(data["planned"] == [[kind, point, obj(f)["case"]] for kind, point, f in
                zip(("replay", "draw"), points, records, strict=True)], "array draw labels")
    if driver == "mixed_locals":
        require(data["origins"] == dict(replay=2, draw=2) and data["controls"] == 14
                and data["automatic"] == data["first_closed"] == data["planned"] == n, "mixed totals")
    if driver in {"effect_clients", "scoped_clients", "borrowed", "source_views"}:
        require([p[0] for p in data["plan" if driver == "scoped_clients" else "planned"]] == points,
                "extension summary selector")
    if driver == "exception_boundary":
        require([p[1] for p in data["inputs"]] == points and data["planned"] == n, "boundary selector")
    if driver in CLIENTS:
        labels = [[obj(f)["case"], obj(f)["point"]] for f in records]
        if driver == "range_clients":
            for item, f in zip(labels, records, strict=True):
                item.append(obj(f)["kind"])
        require(data["planned"] == labels, "client summary labels")
    if driver in ("growth_body", "branch_vcs", "search_clients"):
        actual = [obj(f)["case"] for f in records]
        if driver == "branch_vcs":
            actual = [case["input"] for case in actual]
        require(data["cases"] == actual[::n//len(points)], "extension case labels")
    if driver in ("history_clients", "condition_proofs"):
        labels = data["cases" if driver == "history_clients" else "tasks"]
        require([r[1] for r in labels] == points, "extension labels")
    expected = n // 3 if driver == "source_views" else n
    passed = data["passed"]
    if type(passed) is int:
        require(passed == expected, "extension passed count")
    else:
        if driver in ("condition_proofs", "branch_vcs"):
            keys = list(range(n))
        elif driver in ("growth_body", "search_clients", "history_clients"):
            keys = [p.parent.name for p in records]
        else:
            keys = [f"case-{i}" for i in range(expected)]
        require(sorted(passed) == sorted(keys), "extension passed keys")


# The standalone site test ordinarily discards its scratch directory. Use its
# unchanged generator and verifier, recording every command before the next
# control overwrites the same generated header. Preserve the valid root too.
SLOT_RUN = """import json, sys, shutil
from pathlib import Path
sys.path.insert(0, 'tests')
import framework_slot_sites as sites
folder, point = Path(sys.argv[1]), sys.argv[2]
folder.mkdir()
case = sites.sample(point)
(folder / 'input.json').write_text(json.dumps(case))
original = sites.run
def logged(path, record, tag, *args, **options):
    try:
        out = original(path, record, tag, *args, **options)
        if tag == 'kernel':
            for name in (sites.LIB, sites.SELECT, Path('Program'), Path('Inspect')):
                for suffix in ('.lean', '.olean'):
                    src = name.with_suffix(suffix)
                    target = folder / 'good' / src
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(folder / src, target)
        return out
    finally:
        with (folder / 'events.jsonl').open('a') as history:
            history.write(json.dumps([tag, record['commands'][tag]])+'\\n')
sites.run = logged
sites.verify(folder, case, sites.ROOT/'.lake/build/lib/lean', sites.ROOT)
"""


def check_slot(folder, values, entry):
    from axiom_report import check_axioms
    require(obj(folder / "input.json") == values, "moved header selector")
    events = [json.loads(line) for line in (folder / "events.jsonl").read_text().splitlines()]
    rejected = [transcript(cmd, 1) for tag, cmd in events if cmd["status"] and tag.endswith("/Selected")]
    require(len(rejected) == 2 and "Source.size" in rejected[0] and "missing expression" in rejected[1],
            "moved header rejection")
    outputs, = [transcript(cmd) for tag, cmd in events if tag == "kernel"]
    require(sorted(outputs.splitlines()) == sorted("replaying " + s for s in entry["modules"]),
            "moved header replay")
    audit, = [transcript(cmd) for tag, cmd in events if tag == "Inspect"]
    require(check_axioms((folder / "good/Inspect.lean").read_text(), audit, "Probe") == entry["reports"],
            "moved header audit")
    for name in entry["modules"]:
        require((folder / "good" / (name.replace(".", "/") + ".olean")).is_file(), "missing site object")


def paired_while(c, entry, base, env, values, points, folder):
    raw = c.call("fuzz/target/debug/examples/proofs", "draw", "list", **env)
    lists = [list(map(int, line.split())) for line in raw.read_text().splitlines()]
    report = c.call(*PY, "fuzz/while_vcs.py", "--report", folder, **env)
    tamper = c.call(*PY, "fuzz/test_while_vcs.py", folder, **env)
    require("11 stale while records rejected" in tamper.read_text().splitlines(), "while sensitivity")
    settings = dict(seed=entry["seed"], tests=1, replay=entry["replay"])
    require(obj(folder / "settings.json") == settings and len(lists) == len(points) == 2,
            "wrong paired while selectors")
    rows = []
    names = entry["modules"]
    for i, point in enumerate(points):
        name, kind = f"pair-{i:04d}", "draw" if i else "replay"
        path = folder / name
        data = obj(path / "record.json")
        require((data["kind"], data["key"]) == (kind, point)
                and set(data["rejected"]) == set(entry["reject"])
                and sum(data["audits"].values()) == entry["reports"], "incomplete while pair")
        rows.append(dict(name=name, kind=kind, key=point, record=digest(path / "record.json")))
        for family, module, draw in (("search", "WhileSearch", values[i]), ("list", "WhileDrain", lists[i])):
            shape, n, k = draw
            arm = data[family]
            require(arm["case"] == dict(family=family, shape=shape, n=n, k=k)
                    and arm["native"] == arm["spec"]["allowed"] * 4
                    and data[module] == dict(attempted=16, closed=3, assisted=13), "wrong while arm")
        for control in entry["reject"]:
            row = data["rejected"][control]
            require("error: unsolved goals" in transcript(data["commands"][control], 1)
                    and row["id"] == "while.progress" and ".rank b < " in row["goal"], "rank control")
        replay = c.call("leanchecker", "-v", *names, LEAN_PATH=str(path) + os.pathsep + base)
        require(sorted(replay.read_text().splitlines()) == sorted("replaying " + m for m in names),
                "while kernel replay inventory")
    summary = dict(rows=rows, pairs=2, programs=4, native=16, audited=16, modules=20,
                   controls=4, generated=64, initial=12, assisted=52)
    require(obj(folder / "summary.json") == summary == json.loads(report.read_text().splitlines()[-1]),
            "while ledger or regenerated report")
    return dict(points=points, cases=4, modules=20, reports=16, rejected=4, native=16,
                generated=64, initial=12, assisted=52, observations={"matched": 4})


def extension_batch(c, entry, base):
    driver, *args = entry["script"]
    stream, seed, replay = entry["stream"], entry["seed"], entry["replay"]
    env = dict(EPHYRA_SEED=seed, EPHYRA_TESTS=1, EPHYRA_REPLAY=replay)
    selector = [stream, "draw"] if stream in STREAMS else ["proofs", "draw", stream]
    points = [replay, f"{seed}:0"]
    raw = c.call("fuzz/target/debug/examples/" + selector[0], *selector[1:], **env)
    values = [list(map(int, line.split())) for line in raw.read_text().splitlines()]
    require(len(values) == 2, "extension draw count")
    if driver == "slot_sites":
        for i, point in enumerate(points):
            work = c.out / f"moved-{i}"
            c.call(*PY, "-c", SLOT_RUN, work, point)
            check_slot(work, values[i], entry)
        return dict(points=points, cases=2, modules=8, reports=4, rejected=4, native=0,
                    observations={"proof only": 2})
    log = c.call(*PY, f"fuzz/{driver}.py", *args, **env)
    folders = [Path(s) for s in log.read_text().splitlines() if s.startswith(str(c.out / "tmp") + "/")
               and Path(s).parent == c.out / "tmp" and Path(s).is_dir()]
    require(len(folders) == 1 and not folders[0].is_symlink(), "extension evidence directory")
    folder, = folders
    require(digest(folder / "theseus") == digest(c.done["current-build"] / "theseus"), "changed extension CLI")
    if driver == "while_vcs":
        return paired_while(c, entry, base, env, values, points, folder)
    if driver == "mixed_locals":
        report = c.call(*PY, "fuzz/mixed_locals.py", *args, "--report", folder, **env)
        require(json.loads(report.read_text().splitlines()[-1]) == obj(folder / "summary.json"),
                "mixed independent report")
    modules = rejected = reports = 0
    records, outcomes = [], []
    for i, (point, draw) in enumerate(zip(points, values, strict=True)):
        for variant in entry["variants"]:
            path, status, names, controls, count = variant_plan(entry, i, variant)
            path = folder / path
            require(path.is_file() and not path.is_symlink() and not path.parent.is_symlink(),
                    f"missing extension evidence {path}")
            records.append(path)
            row = obj(path)
            require(row["stage"] == status and "error" not in row, f"incomplete {path}")
            check_extension_input(entry, row, draw, point, variant)
            outcomes.append(extension_observations(driver, row, path.parent, point))
            names = extension_proofs(driver, path.parent, row, names, controls, count)
            if names and driver != "mixed_locals":
                # Isolate modules such as Program that can share a name across cases.
                replay_log = c.call("leanchecker", "-v", *names, LEAN_PATH=str(path.parent) + os.pathsep + base)
                require(sorted(replay_log.read_text().splitlines()) == sorted("replaying " + m for m in names),
                        "extension kernel inventory")
            modules += len(names)
            reports += count
            rejected += len(controls)
    require(sorted(folder.glob(("*/" if driver == "source_views" else "") + "*/" + records[0].name))
            == sorted(records), "unexpected extension records")
    extension_summary(driver, folder, points, records, outcomes)
    n = len(records)
    return dict(points=points, cases=n, modules=modules, reports=reports, rejected=rejected,
                native=4*(n-outcomes.count("proof control")), observations=dict(Counter(outcomes)))


def fixed_replays(tmp):
    expected = {"queue": 5, "ring": 5, "reverse": 9}
    receipts = list(tmp.glob("fixed-client-*/*/replay.json"))
    require(len(receipts) == len(expected), "fixed replay denominator")
    seen = set()
    for receipt in receipts:
        saved = obj(receipt)
        family = saved["family"]
        require(family in expected and family not in seen and saved["status"] == "pass",
                "missing or repeated fixed replay")
        seen.add(family)
        root = receipt.parent
        modules = set("Program Use Linked Witness Audit".split())
        if family == "reverse":
            modules.update("Adapter Body AdapterAudit LinkAudit".split())
        require(modules == saved["files"].keys() == saved["graph"].keys()
                and len(modules) == expected[family], "fixed replay inventory")
        for name, entry in saved["files"].items():
            sub = "000-reverse" if family == "reverse" else "000"
            require(entry["directory"] == sub and saved["graph"][name]["constants"] > 0 and
                    all(digest(root / sub / f"{name}.{ext}") == entry[f"{ext}_sha256"]
                        for ext in ("lean", "olean")), f"fixed module drift {family}/{name}")
        require(len(saved["stages"]) == 2, "missing replay stage")
        for stage, tag in zip(saved["stages"], ["inventory.log", "kernel.log"], strict=True):
            require(stage["status"] == 0 and stage["log"] == tag and
                    stage["log_sha256"] == digest(root / tag), "fixed replay transcript")
        require(saved["stages"][1]["command"] == ["leanchecker", "-v", *sorted(modules)]
                and sorted((root / "kernel.log").read_text().splitlines()) ==
                sorted("replaying " + m for m in modules), "fixed kernel replay")


def check_ordinary_extensions(log, group):
    # Cross-check the other moved header and deterministic companion cases
    # in the sealed ordinary suite. These do not contribute generated rows.
    required = {
        "collections": [
            "Checked 8 dedicated cpp_client declarations",
            "Checked 3 fixed client fixtures, 19 replayed modules, 21 axiom reports and 9 intended rejections"],
        "sources": [
            "Search moved header, transitive freshness, caller, link, witness, specialization and operator checked",
            "3 methods x 4 selections, 2 controls"],
        "conditions": [
            "While checks ", "Verified loop, assignment, both exits and controls ",
            "nested paths, lexical exits, bounds, wrong result and replay checked at two locations",
            "Checked decreasing callback, open client, link, witness and six controls"],
        "owners": [
            "two traversals with reuse and equal payloads reached exactly 0",
            "Checked both cpp_series exits, five rejections, counts, list link, witnesses and replay"],
    }
    if group in required:
        text = log.read_text()
        for label in required[group]:
            require(text.count(label) == 1, f"missing or repeated ordinary check {label}")


def extensions(c, group):
    import axiom_report
    require(digest(Path(axiom_report.__file__)) == digest(c.src / "scripts/axiom_report.py"),
            "uncommitted axiom report validator")
    check_ordinary_extensions(c.done["ordinary"] / "000.log", group)
    if group == "collections":
        fixed_replays(c.done["ordinary"] / "tmp")
    entries = EXTENSIONS[group]
    generators = sorted({e["stream"] if e["stream"] in STREAMS else "proofs" for e in entries})
    c.call("cargo", "build", "--locked", "--manifest-path", "fuzz/Cargo.toml",
           *(arg for gen in generators for arg in ("--example", gen)))
    if group == "ownership":
        check = c.call(*PY, "fuzz/disposal.py", "--check")
        require("Disposal generator, eligibility, replay and shrink checks passed"
                in check.read_text().splitlines(), "disposal generator")
    if group == "owners":
        check = c.call(*PY, "fuzz/mixed_locals.py", "--check")
        require("mixed locals generator, branch variation, shrinker and replay passed"
                in check.read_text().splitlines(), "mixed generator")
    base = c.call("lake", "env", "printenv", "LEAN_PATH").read_text().strip()
    require(base and "\n" not in base, "extension import path")
    batches = {" ".join(e["script"]): extension_batch(c, e, base) for e in entries}
    expected = 2 * sum(len(e["variants"]) for e in entries)
    require(len(batches) == len(entries) and sum(b["cases"] for b in batches.values()) == expected,
            "extension denominator")
    counts = {key: sum(b[key] for b in batches.values())
              for key in ("cases", "native", "reports", "rejected")}
    require(list(counts.values()) == EXTENSION_TOTALS[group], f"extension counts {counts}")
    return dict(**counts, batches=batches)


V1_SNAPSHOT = "d973a599eb6d420a9b8e326759cf045e6620fca1506b3207493339dcf5e45099"


def evaluation_claims(label, report):
    """Check each role and point separately. A repaired proof earns no first-pass credit."""
    common = dict(Library="header", Program="program", Proof="body", Caller="client",
                  Link="link", Safety="safety", Witness="witness", Wrong="control")
    cases = {"Sample": common}
    failed = {}
    if label == "interfaces":
        cases = {"Pair": dict(common, Contract="contract", Bonus="body", Compose="law"),
                 "Thermometer": dict(common, Contract="contract")}
    elif label in ("negative", "rejected"):
        failed = dict(Link="blocked", Safety="blocked")
        if label == "negative":
            failed.update(Proof="unresolved obligation", Witness="failed audit")
        else:
            common["Bridge"] = "helper"
            failed["Caller"] = "failed audit"
    else:
        require(label in ("first", "assisted", "recheck"), "unexpected control")
    mode = ("first" if label in ("first", "interfaces") else
            "recheck" if label == "recheck" else "assisted")
    expected = {}
    for case, modules in cases.items():
        for module, role in modules.items():
            status = "matched control" if role == "control" else failed.get(module, "pass")
            automatic = mode == "first" and (role == "client" or (role == "body" and case != "Thermometer"))
            expected[case, module] = role, status, automatic
    rows = report["records"]
    require(len(rows) == len(expected), f"control group count {label}")
    unseen = expected.copy()
    for row in rows:
        key = row["case"], row["module"]
        require(key in unseen, f"repeated or unexpected control group {key}")
        role, status, auto = unseen.pop(key)
        require((row["role"], row["status"]) == (role, status) and
                row["automatic"] is auto and row["complete_case"] is (not failed),
                f"wrong control result {label} {key}")
    totals = dict(round="development", mode=mode, planned=len(cases), complete=0 if failed else len(cases),
                  groups=len(rows), roles=dict(Counter(x[0] for x in expected.values())),
                  outcomes=dict(Counter(x[1] for x in expected.values())),
                  automatic_clients=sum(r == "client" and auto for r, _, auto in expected.values()),
                  automatic_bodies=sum(r == "body" and auto for r, _, auto in expected.values()))
    actual = {key: report[key] for key in totals}
    require(json.dumps(actual, sort_keys=True) == json.dumps(totals, sort_keys=True),
            f"invalid control totals {label}")
    return totals


def evaluation_classes(folder, log):
    """Two open checks only. Their providers are verified by the ordinary Lean suite."""
    cases = ("IntList", "Unique")
    markers = [f"Checked native import, contract, open client and replay for {case}" for case in cases]
    require(log.read_text().splitlines() == markers, "open class checks")
    inputs = obj(folder / "inputs.json")
    require([c["id"] for c in inputs["cases"]] == list(cases) and set(inputs["groups"]) == set(cases),
            "class fixture inventory")
    modules = {"Library": "header", "Program": "program", "Contract": "contract", "Caller": "client"}
    expected = {f"{case}/{mod}" for case in cases for mod in modules}
    require({str(f.parent.relative_to(folder)) for f in folder.glob("*/*/stages.json")} == expected,
            "class stage inventory")
    for case in cases:
        groups = inputs["groups"][case]
        require({m: g["role"] for m, g in groups.items()} == modules and
                groups["Caller"]["level"] == "contract" and groups["Caller"]["judgment"] == "complete" and
                groups["Caller"]["closure"] == ["Contract", "Program"],
                "class group roles")
        for mod, role in modules.items():
            base = folder / case / mod
            rows = obj(base / "stages.json")
            names = (["import", "freshness-import", "translation", "kernel"] if role in ("header", "program")
                     else ["proof", "audit", "kernel"])
            require([r["stage"] for r in rows] == names, f"missing class stage {case}/{mod}")
            for r in rows:
                require(r["timeout"] is False and type(r["returncode"]) is int and r["returncode"] == 0
                        and r["log"] == digest(base / (r["stage"] + ".log")), f"failed class stage {case}/{mod}")
            targets = [mod, "Inspect"] if "audit" in names else [mod]
            require(rows[-1]["command"] == ["/usr/bin/env", "-C", "{out}", "leanchecker", *targets],
                    "class kernel targets")
            artifacts = {"import": mod + ".lean", "translation": mod + ".olean",
                         "proof": mod + ".olean", "audit": "Inspect.olean"}
            for r in rows:
                if r["stage"] in artifacts:
                    require(r["artifact"] == digest(base / artifacts[r["stage"]]),
                            f"changed class artifact {case}/{mod}")
    return dict(open_callers=len(cases), groups=len(expected), kernel_replays=len(expected))


def evaluation_controls(c):
    snapshot = c.src / "verification/framework-v1.json"
    require(digest(snapshot) == V1_SNAPSHOT, "changed v1 snapshot")
    matched = c.call(*PY, "scripts/framework_snapshot.py", "--check", snapshot)
    require(matched.read_text().splitlines().count(
        "Matched the source, proof registry, public verifier and comparison protocol") == 1,
        "missing v1 snapshot check")
    smoke, interfaces, classes = [c.out / k for k in ("smoke", "interfaces", "classes")]
    sample = c.call(*PY, "scripts/evaluation_smoke.py", smoke, "--test")
    cases = c.call(*PY, "scripts/evaluation_interfaces.py", interfaces, "--test")
    opened = c.call(*PY, "scripts/evaluation_classes.py", classes)
    for log, labels in ((sample, "scalar blank empty duplicate denominator credit number status stopped "
                         "control link audit replay input different indirect"), (cases, "instance omit assistance")):
        require(re.findall(r"^rejected (\w+)", log.read_text(), re.M) == labels.split(),
                "missing evaluator rejection")
    reports = {}
    cli = c.done["v1-build"] / "theseus"
    expected = history.engine(c.src, cli)
    for label in ("first", "negative", "rejected", "assisted", "recheck", "interfaces"):
        folder = interfaces / "results" if label == "interfaces" else smoke / label
        report = history.evaluate(folder, c.src, cli, expected=expected)
        reports[label] = evaluation_claims(label, report)
    inputs = history.read(classes / "inputs.json")
    for case in inputs["cases"]:
        groups = history.E.proof_files(classes / "archive", case, {"Caller": "contract"})
        history.same(inputs["groups"][case["id"]], groups, "class plan")
        jobs = history.replay_groups(classes, case, groups, c.src)
        require(all(x["status"] == "pass" for x in jobs.values()), "failed class replay")
    return dict(snapshot=V1_SNAPSHOT, reports=reports, classes=evaluation_classes(classes, opened))


def execute(name, c):
    if name == "v3-snapshot":
        snapshot = c.src / "verification/framework-v3.json"
        require(digest(snapshot) == V3_SNAPSHOT, "changed v3 snapshot")
        matched = c.call(*PY, "scripts/framework_snapshot.py", "--check", snapshot)
        require(matched.read_text().splitlines() == [
            "Matched the source, proof registry, public verifier and comparison protocol"],
            "missing v3 snapshot check")
        return dict(snapshot=V3_SNAPSHOT)
    if name in round1.CURRENT_STAGES:
        return round1.current(c, name)
    if name == "v3-transfer":
        return round3.transfer(c)
    if name == "v3-history-audit":
        return round3.history_clients(c)
    if name in round2.RERUN:
        return round2.rerun(c, round2.RERUN[name])
    if name == "v3-fresh-paired":
        return round2.fresh_paired(c)
    if name in ("v2-nested", "v3-nested"):
        return round2.nested(c, name == "v3-nested")
    if name == "v2-transfer":
        return round2.transfer(c)
    if name == "v2-recheck":
        return round1.recheck(c)
    if name == "v2-assisted":
        return round1.assisted(c)
    if name == "v1-transfer":
        return history.transfer(c)
    if name == "v1-controls":
        return history.controls(c)
    if name == "evaluation-controls":
        return evaluation_controls(c)
    if name.startswith("extension-"):
        return extensions(c, name.removeprefix("extension-"))
    if name == "pins":
        for src in (c.src, c.launch, c.v1, c.v2):
            c.call("sha256sum", "-c", "--quiet", "SHA256SUMS", cwd=src / "third_party/ring-span-lite")
        c.call("git", "diff", "--check", cwd=c.src)
        return dict(frozen_inputs=len(manifest(c.src)))
    if name in ("current-build", "launch-build", "v1-build", "v2-build"):
        return build(c, c.src)
    if name == "translations":
        return translations(c)
    if name == "tutorial":
        return tutorial(c)
    if name in ("ordinary", "differential"):
        return suite(c, name == "differential")
    if name == "generator-checks":
        rust = ["--manifest-path", "fuzz/Cargo.toml"]
        c.call("cargo", "fmt", *rust, "--", "--check")
        c.call("cargo", "clippy", *rust, "--locked", "--all-targets", "--", "-D", "warnings")
        tests = c.call(*PY, "fuzz/proof_campaign.py", "--check")
        families = re.findall(r"^(\w+) generator, shrinker, diversity and replay passed$",
                              tests.read_text(), re.M)
        require(sorted(families) == sorted(DENOMINATORS), "generator inventory")
        c.call(*PY, "scripts/framework_draws.py")
        return dict(families=families, draws=len(manifest(c.src)))
    if name == "central-replay":
        return central(c)
    if name == "synthetic-replay":
        log = c.call(*PY, "tests/framework_replay.py", "--smoke")
        require("two conflicting synthetic cases and one fresh root checked"
                in log.read_text().splitlines(), "synthetic control")
        return dict(synthetic=True, cases=2)
    if name.startswith("measurement-"):
        return measure(c, name.removeprefix("measurement-"))
    if name == "effort":
        return effort(c)
    if name == "stress":
        out = c.out / "paired"
        for action in ("--run", "--check"):
            c.call(*PY, "scripts/framework_stress.py", action, out)
        summary = obj(out / "summary.json")
        require(summary["mode"] == "paired" and len(summary["rows"]) == 40
                and all(r["status"] == "proved and witnessed" for r in summary["rows"]), "stress cases")
        return dict(measurements=40)
    if name == "proof-report":
        folders = [legacy_run(c.done["proof-" + seed]) for seed in SEEDS]
        log = c.call(*PY, "fuzz/proof_report.py", *folders)
        expected = {"all 309 308 138 339 213", "native 1236 header links 201",
                    "complete sequential 288 of which coalesced 78",
                    "scheduled FIFO paths 34 exhaustive FIFO cases 4 histories 36"}
        require(expected <= set(log.read_text().splitlines()), "launch totals")
        return dict(cases=309, witnesses=339, controls=213, native=1236)
    if name.startswith("proof-"):
        return launch(c, name.removeprefix("proof-"))
    if name in ("fresh", "frozen"):
        return framework(c, name == "fresh")
    if name.startswith(("replay-", "fresh-replay-")):
        return replay(c, name.split("replay-", 1)[1], name.startswith("fresh-"))
    if name in ("aggregate", "fresh-aggregate"):
        return aggregate(c, name.startswith("fresh-"))
    if name == "tables":
        return tables(c)
    raise ValueError(f"no committed implementation for {name}")
