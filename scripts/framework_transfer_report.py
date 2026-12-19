"""Join a transfer proof ledger to its independent observations with separate provider billing."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import re

import framework_accept_history as H
import framework_accept_round1 as R
from framework_accept_history import E, check, digest, read, same

ROUND = "transfer/round2"
PARTS = {"array": ("array",), "dynamic": ("dynamic",), "lifetime": ("lifetime",),
         "paired": ("array", "lifetime")}
ORDERS = {"array": 10, "dynamic": 10, "lifetime": 10, "paired": 9}
FIRST_ROLES = dict(H.ROLES, helper=539)
THIRD_ROLES = dict(H.ROLES, helper=540)
VERSIONS = {2: FIRST_ROLES, 3: THIRD_ROLES}


def trial(version):
    check(type(version) is int and version in VERSIONS, "unknown transfer protocol")
    return f"v{version}-initial"


def shared_files(files, part, version):
    trial(version)
    if part == "array":
        return {}
    check(part in {"dynamic", "lifetime"}, "unknown physical provider")
    shared = dict(files)
    if version == 3 and part == "dynamic":
        # The two-field short-circuit test has its own charged proof.
        del shared["TicketObserve"]
    return shared


def score(plan, report, cases, mode, expected_roles):
    """Recompute eligibility independently. A pass on a dependency alone earns nothing."""
    rows = report["records"]
    groups = plan["groups"]
    by_case = defaultdict(dict)
    same(report["roles"], expected_roles, "role denominator")
    same(dict(Counter(r["role"] for r in rows)), expected_roles, "actual roles")
    same(dict(Counter(r["status"] for r in rows)), report["outcomes"], "group outcomes")
    same([report["mode"], report["planned"], report["groups"]], [mode, len(cases), len(rows)], "totals")
    check(mode in ("first", "assisted", "recheck"), "bad trial")
    for row in rows:
        key, mod = row["case"], row["module"]
        check(mod not in by_case[key], f"repeated result {key}/{mod}")
        by_case[key][mod] = row
    check(groups.keys() == by_case.keys() == cases.keys(), "case denominator")
    complete, automatic = 0, 0
    for key, units in groups.items():
        records = by_case[key]
        check(units.keys() == records.keys(), f"missing module in {key}")
        eligible = all(records[m]["status"] == ("matched control" if u["role"] == "control" else "pass")
                       for m, u in units.items())
        complete += eligible
        for mod, unit in units.items():
            r, role = records[mod], unit["role"]
            caller = role == "client"
            credit = eligible and mode == "first" and caller
            automatic += credit
            same([r["family"], r["shape"], r["role"], r["level"]],
                 [cases[key]["family"], cases[key]["shape"], role, unit.get("level")], "plan")
            check(r["direct"] is caller and r["automatic"] is credit and r["complete_case"] is eligible,
                  f"misclassified {key}/{mod}")
            if role in ("body", "helper"):
                check(unit["level"] == "interactive", "unbilled implementation")
            if caller:
                check(mod == "Caller" and unit["level"] == "contract", "assisted open caller")
            blocked = sorted(d for d in unit["imports"] if records[d]["status"] != "pass")
            check((r["status"] == "blocked") is bool(blocked) and bool(r["ledger"]) is not bool(blocked),
                  "missing prerequisite or execution")
            same(r.get("blocked", []), blocked, "blocked dependencies")
    same([report["complete"], report["automatic_clients"], report["automatic_bodies"]],
         [complete, automatic, 0], "automatic credit")
    return by_case


def providers(source, attempt, cases, folder, *, version=2):
    """Bill even blocked helpers. Check both the byte copy and each claim's entire import cone."""
    charged = R.assessment_reader()
    shared = source / H.ROUND / "assisted/shared"
    files = {}
    for part, directory in [("shared", shared)] + [(k, folder / k) for k in ORDERS if k != "paired"]:
        entries = {p.stem: p for p in directory.iterdir()}
        check(entries and not directory.is_symlink() and len(entries) == len(list(directory.iterdir())) and
              all(p.is_file() and p.suffix == ".lean" and not p.is_symlink() for p in entries.values()),
              f"bad provider directory {part}")
        files[part] = {k: E.effort(p) for k, p in entries.items()}
    by_part = defaultdict(list)
    count = Counter()
    expanded = []
    for key, case in cases.items():
        units = attempt["groups"][key]
        parts = PARTS[case["family"]]
        public = {part.title() + "Model" for part in parts}
        for mod in ("Caller", "Wrong"):
            check(set(units[mod]["closure"]) == public | {"Program"}, f"nonpublic input {key}/{mod}")
        check(set(units["Link"]["imports"]) == {"Caller"} | {p.title()+"Body" for p in parts},
              f"wrong link {key}")
        billed = {name: attempt["proofs"][f"{key}/{name}.lean"]
                  for name, g in units.items() if g["role"] in ("body", "helper")}
        used = set()
        for part in parts:
            root = part.title() + "Body"
            cone = charged.closure(units, root)
            expected = dict(files[part])
            expected.update(shared_files(files["shared"], part, version))
            check(cone == expected.keys() | {"Library", part.title()+"Model"}, f"cross-provider use {key}/{root}")
            same({k: billed[k] for k in expected}, expected, f"proof bytes {key}/{root}")
            by_part[part].extend(expected.values())
            count[part] += 1
            used.update(expected)
        check(billed.keys() == used, f"unused implementation work {key}")
        expanded.extend(billed.values())
    same(dict(count), dict(array=19, dynamic=10, lifetime=19), "provider applications")
    return dict(case_files=charged.charged(expanded),
                by_provider={p: dict(claims=count[p], **charged.charged(rs)) for p, rs in by_part.items()})


def family_cost(keys, units, rows, stages):
    subset = [r for k in keys for r in rows[k].values()]
    chains = [rows[k]["Caller"] for k in keys]
    return dict(planned=len(keys), eligible=len(keys), shapes=len({r["shape"] for r in chains}),
                open=sum(r["status"] == "pass" for r in chains), complete=sum(r["complete_case"] for r in chains),
                automatic=sum(r["automatic"] for r in chains),
                authored=H.readers()[0].inputs_by_role(units, keys),
                roles=R.assessment_reader().role_stats(subset, stages))


def deprecations(folder, rows):
    """Accept only the recorded helper failures in the two unassisted replays."""
    expected = ["`if_pos` has been deprecated: Use `ite_eq_left` instead",
                "`if_neg` has been deprecated: Use `ite_eq_right` instead"]
    hits = Counter()
    for key, units in rows.items():
        for mod, row in units.items():
            if row["status"] != "unclassified failure":
                continue
            check(mod in ("ArrayObserve", "DynamicBranch") and row["stage"] == "proof",
                  f"unexpected failure {key}/{mod}")
            log = (folder / key / mod / "proof.log").read_text()
            errors = re.findall(r"error(?:\([^)]*\))?: (.*)", log)
            same(errors, expected * (2 if mod == "DynamicBranch" else 1), "helper diagnostics")
            hits[mod] += 1
    same(dict(hits), {"ArrayObserve": 19, "DynamicBranch": 10}, "deprecation count")


def summarize(source, work, cases, attempt, report, observations, mode, expected_roles, *, version=2):
    same(report["round"], trial(version), "report trial")
    check(len(cases) == 39 and dict(Counter(c["family"] for c in cases.values())) == ORDERS, "case counts")
    directory = work / mode
    rows = score(attempt, report, cases, mode, expected_roles)
    if version == 2 and mode in ("first", "recheck"):
        deprecations(directory, rows)
    native = {r["case"]: r for r in observations["records"]}
    check(native.keys() == cases.keys() and len(observations["records"]) == 39, "missing observations")
    stages, entries = {}, []
    for key, c in cases.items():
        o, groups = native[key], rows[key]
        same([o["allowed"], o["family"], o["shape"]], [[c["answer"]], c["family"], c["shape"]], "observation")
        for mod, row in groups.items():
            path = directory / key / mod / "stages.json"
            if row["ledger"]:
                same(digest(path), row["ledger"], "stage ledger")
            stages[key, mod] = read(path) if row["ledger"] else []
        entries.append(dict(id=key, family=c["family"], shape=c["shape"], answer=c["answer"],
                            source=attempt["sources"][key+"/"+c["program"][2]]["sha256"],
                            outcomes={m: r["status"] for m, r in groups.items()},
                            failed_stages={m: r["stage"] for m, r in groups.items() if "stage" in r},
                            blocked={m: r["blocked"] for m, r in groups.items() if "blocked" in r},
                            goals={m: r["residuals"] for m, r in groups.items() if r["residuals"]},
                            linked=groups["Caller"]["complete_case"], automatic=groups["Caller"]["automatic"],
                            native=o["native"], observed=o["complete"], seconds=sum(r["wall_s"] for r in groups.values())))
    families = {f: family_cost([k for k, c in cases.items() if c["family"] == f], attempt, rows, stages)
                for f in ORDERS}
    root = source / f"transfer/round{version}"
    emitters = [root / s for s in ("inputs.py", "attempt.py", "streams.py", "predictions.py", "generators.py")]
    emitters.extend(root / family / "oracle.py" for family in ORDERS)
    emitters.append(source / f"fuzz/examples/transfer{version}.rs")
    if mode == "assisted":
        emitters.append(root / "assist.py")
    folder = work / "assisted-providers" if mode == "assisted" else root / "providers"
    billing = providers(source, attempt, cases, folder, version=version)
    return dict(round=report["round"], mode=mode, proof=digest(directory / "summary.json"),
                inputs=digest(directory / "inputs.json"), machine=digest(directory / "machine.json"),
                summary=family_cost(list(cases), attempt, rows, stages), seconds=report["wall_s"],
                observations={k: v for k, v in observations.items() if k != "records"},
                families=families, cases=entries, billing=billing,
                emitters={str(p.relative_to(source)): E.effort(p) for p in emitters})


def comparable(data):
    """Compare results across machines while checking each timing and hash in its own ledger."""
    def aggregate(group):
        result = {k: v for k, v in group.items() if k != "roles"}
        result["roles"] = {role: {k: row[k] for k in ("groups", "outcomes", "residuals", "direct", "automatic")}
                           for role, row in group["roles"].items()}
        return result
    return dict(round=data["round"], mode=data["mode"], billing=data["billing"], emitters=data["emitters"],
                cases=[{k: v for k, v in c.items() if k != "seconds"} for c in data["cases"]],
                summary=aggregate(data["summary"]),
                observations={k: v for k, v in data["observations"].items() if k != "pins"},
                families={k: aggregate(g) for k, g in data["families"].items()})


def selection(work, source, expected, *, version=2):
    """Pin the materialized selection and proof plan before looking at any outcomes."""
    doc = source / f"transfer/round{version}"
    frozen = work / "frozen"
    saved = E.attempt_keys(work / "attempt")
    evidence = H.readers()[0]
    identifier = evidence.identifier
    meta = read(frozen / "sources/cases.json")
    check(meta["round"] == trial(version) and len(meta["cases"]) == 39, "wrong round")
    cases = {c["id"]: c for c in meta["cases"]}
    check(len(cases) == 39 and len({c["shape"] for c in cases.values()}) == 36, "case or shape drift")
    same(read(frozen / "engine.json"), expected, "selection engine")
    same([saved["previous"], saved["engine"]], [None, E.engine_id(expected)], "first proof plan")
    same(E.manifest(frozen / "sources"), saved["sources"], "source archive")
    same(read(frozen / "freeze.json"), saved["sources"], "frozen cases")
    same(E.files(work / "source"), saved["sources"], "materialized sources")
    same(E.files(work / "proofs"), saved["proofs"], "materialized proofs")
    same({k: identifier(saved[k]) for k in ("sources", "proofs", "groups")},
         read(doc / "initial.json"), "first plan fingerprints")
    files = saved["sources"]
    rows = []
    for key, c in cases.items():
        inputs = {p: r for p, r in files.items() if p.startswith(key + "/")}
        rows.append(dict(id=key, family=c["family"], files=identifier(inputs),
                         source=files[key+"/"+c["program"][2]]["sha256"], shape=identifier(c["shape"]),
                         answer=c["answer"], declarations=identifier(c["groups"])))
    check(len({r["source"] for r in rows}) == 39, "repeated program")
    same(dict(round=meta["round"], frozen_files=identifier(files), files=len(files), cases=rows,
              unique_sources=39, shapes=36), read(doc / "selection.json"), "source receipts")
    return cases, saved


def validate_first(source, cli, work, *, version=2):
    expected = H.engine(source, cli)
    cases, plan = selection(work, source, expected, version=version)
    first = work / "first"
    same(read(first / "inputs.json")["attempt"], plan, "first attempt")
    report = H.evaluate(first, source, cli, expected=expected)
    same(report["round"], trial(version), "trial name")
    observations = H.observed(work, expected, trial=report["round"])
    return summarize(source, work, cases, plan, report, observations, "first", VERSIONS[version], version=version)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--compare", type=Path, help="published measurements for the same trial")
    parser.add_argument("--version", type=int, choices=VERSIONS, default=2)
    args = parser.parse_args()
    data = validate_first(H.PROJECT, E.CLI, args.work.resolve(), version=args.version)
    if not args.check:
        check(not args.output.exists(), "refusing to overwrite a report")
        E.write(args.output, data)
    same(read(args.output), data, "local timing and outcome report")
    if args.compare:
        same(comparable(read(args.compare)), comparable(data), "published measurements")
    for family, group in data["families"].items():
        print(family, {k: v for k, v in group.items() if type(v) is int})


if __name__ == "__main__":
    main()
