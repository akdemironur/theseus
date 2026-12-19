"""Round-one assistance and exact rechecks on the archived and current engines."""
from collections import Counter
import re
import shutil

import framework_accept_history as H
from framework_accept_history import E, PROJECT, ROUND, check, digest, read, same

STAGES = ("v2-recheck", "v2-assisted")
CURRENT_STAGES = ("v3-round1-recheck", "v3-round1-assisted")
SNAPSHOT = "verification/framework-v2.json"
READERS = [SNAPSHOT, f"{ROUND}/assist.py", f"{ROUND}/test_assessed.py"]
ASSISTANCE_REPORT = f"{ROUND}/assisted-results.json"
ASSISTANCE_SHA256 = "1287f12716d59ed6a87f0d6f594b5a45f2c6697914e6ab1e79ff489b80ef0a69"
READERS.append(ASSISTANCE_REPORT)
PYTHON = ("python3", "-B")
METER = "scripts/framework_evaluate.py"
UNUSED = {"PairedStream24": ["testV", "actW"], "PairedStream28": ["actW"], "PairedStream30": ["testW"]}
RECHECK = {"pass": 201, "unresolved obligation": 48, "matched control": 39,
           "unclassified failure": 3, "blocked": 78}
ASSISTED = {"pass": 867, "matched control": 39}


def receipt(first):
    return {name: digest(first / name) for name in ("inputs.json", "summary.json")}


def tree(root):
    # These ledgers have no links. Do not traverse indirect input or create
    # mutable aliases of an earlier checked artifact.
    check(not root.is_symlink() and root.is_dir(), f"invalid evidence root {root}")
    result = {}
    for path in root.rglob("*"):
        check(not path.is_symlink(), f"linked evidence {path}")
        if path.is_dir():
            continue
        check(path.is_file() and path.stat().st_nlink == 1, f"indirect artifact {path}")
        result[str(path.relative_to(root))] = digest(path)
    check(result, f"empty evidence {root}")
    return result


def inherit(old, new, producing):
    for name in ("first", "attempt", "frozen"):
        source, target = old / name, new / name
        expected = tree(source)
        if producing:
            shutil.copytree(source, target)
        same(tree(target), expected, f"copied {name}")


def validate_totals(report, mode):
    recheck = mode == "recheck"
    check(recheck or mode == "assisted", "unknown round-one pass")
    expected = dict(round="v1-initial", mode=mode, planned=39, complete=0 if recheck else 39,
                    automatic_bodies=0, automatic_clients=0, groups=369 if recheck else 906,
                    roles=H.ROLES if recheck else dict(H.ROLES, helper=537),
                    outcomes=RECHECK if recheck else ASSISTED)
    same({k: report[k] for k in expected}, expected, f"{mode} totals")
    rows = report["records"]
    check(len({r["case"] for r in rows}) == 39 and
          len(rows) == len({(r["case"], r["module"]) for r in rows}) == expected["groups"] and
          Counter(r["role"] for r in rows) == expected["roles"] and
          Counter(r["status"] for r in rows) == expected["outcomes"], f"incomplete {mode} ledger")
    check(all(r["automatic"] is False and r["complete_case"] is (not recheck) for r in rows),
          f"incorrect {mode} credit")
    return expected


def diagnostics(text, part):
    update, query = {"Lag": ("sample", "ready"), "Record": ("offer", "prior"),
                     "Ticket": ("exchange", "vacant")}[part]
    same(re.findall(r"^case (.*)$", text, re.M), ["view", "cleanup", "initial", "update", "inspect"],
         f"{part} provider cases")
    goals = re.findall(r"^⊢ (.*)$", text, re.M)
    same(goals, [f"Class.Realization {part}.shape", "WithInt p (Class.table ?view✝)",
                 "Class.DefaultCtor p ?view✝", f"Class.IntCall p ?view✝ {part}.{update}",
                 f"Class.Query p ?view✝ {part}.{query}"], f"{part} open provider obligations")
    same(re.findall(r"error(?:\([^)]+\))?: (.*)", text), ["unsolved goals"], "provider errors")


def verify_recheck(folder, old, src, cli, expected):
    info = read(folder / "inputs.json")
    first = old / "first"
    same(info["recheck"], receipt(first), "original receipt")
    same(info["attempt"], read(first / "inputs.json")["attempt"], "original proof groups")
    same(tree(folder / "archive"), tree(old / "attempt"), "original proof bytes")
    report = H.evaluate(folder, src, cli, expected=expected)
    validate_totals(report, "recheck")
    providers, unused = Counter(), {}
    for row in report["records"]:
        case, mod = row["case"], row["module"]
        stage, blocked, residuals, status = None, None, 0, "pass"
        path = folder / case / mod / "proof.log"
        if row["role"] == "body":
            status, stage, residuals = "unresolved obligation", "proof", 5
            part = mod.removesuffix("Body")
            diagnostics(path.read_text(), part)
            providers[part] += 1
        elif mod == "Caller" and case in UNUSED:
            status, stage = "unclassified failure", "proof"
            errors = re.findall(r"error(?:\([^)]+\))?: (.*)", path.read_text())
            same(errors, [f"Variable name `{n}` is not explicitly referenced." for n in UNUSED[case]],
                 f"unused caller binders {case}")
            unused[case] = UNUSED[case]
        elif mod == "Wrong":
            status, stage, residuals = "matched control", "proof", 1
        elif mod in ("Link", "Safety"):
            status = "blocked"
            deps = info["attempt"]["groups"][case][mod]["imports"]
            blocked = ["Link"] if mod == "Safety" else sorted(
                m for m in deps if m.endswith("Body") or (case in UNUSED and m == "Caller"))
        same([row["status"], row.get("stage"), row["residuals"], row.get("blocked")],
             [status, stage, residuals, blocked], f"recheck {case}/{mod}")
    same(unused, UNUSED, "unused cases")
    same(providers, dict(Lag=19, Record=10, Ticket=19), "provider attempts")
    return report


def stdout(logs, report):
    for path in logs:
        same(read(path), {k: v for k, v in report.items() if k != "records"}, "proof command output")


def recheck(c):
    old, cli = c.done["v1-transfer"], c.done["v2-build"] / "theseus"
    snapshot = c.src / SNAPSHOT
    same(digest(snapshot), digest(PROJECT / SNAPSHOT), "v2 snapshot")
    checked = c.call(*PYTHON, "scripts/framework_snapshot.py", "--check", snapshot)
    check(checked.read_text().splitlines().count(
        "Matched the source, proof registry, public verifier and comparison protocol") == 1,
        "missing v2 snapshot check")
    folder = c.out / "recheck"
    logs = [c.call(*PYTHON, METER, op, old / "attempt", folder, "--recheck", old / "first")
            for op in ("run", "check")]
    minima = c.out / "minima"
    for op in ("run", "check"):
        c.call(*PYTHON, f"{ROUND}/regression.py", op, minima, "--repaired")
    expected = H.engine(c.src, cli)
    report = verify_recheck(folder, old, c.src, cli, expected)
    stdout(logs, report)
    return dict(snapshot=digest(snapshot), receipt=receipt(old / "first"), open_callers=36,
                results=validate_totals(report, "recheck"), provider_goals=240,
                reduced=H.reduced(minima, old, c.src, expected, repaired=True))


def assessment_reader():
    return H.reader_modules()["assessed"]


def compare_assistance(data):
    # Machine, inspection receipts, stage timings and artifact measurements
    # belong to their own run. Match the actual cases and charges.
    path = PROJECT / ASSISTANCE_REPORT
    same(digest(path), ASSISTANCE_SHA256, "published assistance report")
    old = read(path)
    for key in ("proof_inputs", "selection", "implementation", "emitters"):
        same(data[key], old[key], f"assistance {key}")
    for mode in ("first", "assisted"):
        a, b = data[mode], old[mode]
        for key in ("authored", "groups", "providers", "outcomes", "stage_counts",
                    "automatic_bodies", "automatic_clients", "planned", "complete"):
            same(a[key], b[key], f"{mode} {key}")
        for left, right in zip(a["cases"], b["cases"], strict=True):
            same({k: v for k, v in left.items() if k != "seconds"},
                 {k: v for k, v in right.items() if k != "seconds"}, f"{mode} case")


def verify_assisted(work, old, src, cli):
    inherit(old, work, False)
    assessment = assessment_reader()
    checked = assessment.check_plan(work)
    _, before, previous, after, _ = checked
    same(previous, receipt(old / "first"), "previous evidence")
    same(before, read(old / "first/inputs.json")["attempt"], "original inputs")
    same(E.files(work / "assisted-proofs"), after["proofs"], "materialized assistance")
    folder = work / "assisted"
    same(tree(folder / "archive"), tree(work / "assisted-plan"), "assisted plan bytes")
    report = H.evaluate(folder, src, cli)
    validate_totals(report, "assisted")
    data = assessment.summarize(work, checked, report)
    same(read(work / "assessment.json"), data, "billed proof report")
    compare_assistance(data)
    return report, data


def assisted(c):
    old, cli = c.done["v1-transfer"], c.done["v2-build"] / "theseus"
    work = c.out
    if not c.replay:
        inherit(old, work, True)
    tests = c.call(*PYTHON, f"{ROUND}/test_assessed.py")
    check(re.search(r"^Ran 5 tests in [0-9.]+s\s+OK\s*\Z", tests.read_text(), re.M),
          "missing assisted-ledger controls")
    c.call(*PYTHON, f"{ROUND}/assist.py", work)
    logs = [c.call(*PYTHON, METER, op, work / "assisted-plan", work / "assisted", "--complete")
            for op in ("run", "check")]
    for extra in ([], ["--check"]):
        c.call(*PYTHON, f"{ROUND}/assessed.py", work, work / "assessment.json", *extra)
    report, data = verify_assisted(work, old, c.src, cli)
    stdout(logs, report)
    return dict(results=validate_totals(report, "assisted"), receipt=data["prior"],
                assistance=data["proof_inputs"], report=digest(work / "assessment.json"),
                open_callers=39, provider_cost=data["assisted"]["providers"]["case_files"])


def compare_current(report, reference, mode):
    """The earlier stage has already verified all its outcomes and proof classes.
    Compare each group independently of engine-specific cost and artifact data."""
    expected = dict(validate_totals(reference, mode), mode="recheck")
    same({k: report[k] for k in expected}, expected, "current round-one totals")

    def claims(data):
        measured = {"profile_units", "wall_s", "peak_kib", "artifact_bytes", "ledger"}
        return [{k: v for k, v in r.items() if k not in measured} for r in data["records"]]

    same(claims(report), claims(reference), "current round-one outcomes")
    return expected


def current(c, name):
    """Recheck both exact plans. Never regenerate the assisted plan on the current engine."""
    check(name in CURRENT_STAGES, "unknown round-one recheck")
    old = c.done["v1-transfer"]
    cli = c.done["current-build"] / "theseus"
    assisted = name == "v3-round1-assisted"
    if assisted:
        previous = c.done["v2-assisted"]
        plan, prior = previous / "assisted-plan", previous / "assisted"
        reference = prior
    else:
        plan, prior = old / "attempt", old / "first"
        reference = c.done["v2-recheck"] / "recheck"
    folder = c.out / "recheck"
    logs = [c.call(*PYTHON, METER, op, plan, folder, "--recheck", prior,
                   *(["--complete"] if assisted else [])) for op in ("run", "check")]
    if assisted:
        info = read(folder / "inputs.json")
        same(info["recheck"], receipt(prior), "assisted receipt")
        same(info["attempt"], read(prior / "inputs.json")["attempt"], "assisted proof groups")
        same(info["attempt"]["previous"], receipt(old / "first"), "original receipt")
        same(tree(folder / "archive"), tree(plan), "assisted proof bytes")
        report = H.evaluate(folder, c.src, cli)
    else:
        report = verify_recheck(folder, old, c.src, cli, H.engine(c.src, cli))
    stdout(logs, report)
    mode = "assisted" if assisted else "recheck"
    totals = compare_current(report, read(reference / "summary.json"), mode)
    return dict(results=totals, receipt=receipt(prior), reference=receipt(reference),
                plan=digest(plan / "attempt.json"), report=digest(folder / "summary.json"))
