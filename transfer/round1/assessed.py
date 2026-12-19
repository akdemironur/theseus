"""Validate round-one assistance against the preserved first ledger and public sources."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import re

from inputs import E, HERE, ROOT, check, components, digest, identifier, read, receipts, write
from evidence import distribution, inputs_by_role, measurements


FAMILIES = {"record": 10, "lag": 10, "ticket": 10, "paired": 9}
ROLES = {role: 39 for role in ("header", "program", "client", "link", "control", "safety", "witness")}
ROLES.update(contract=48, body=48)


def original(work):
    frozen, first = work / "frozen", work / "first"
    pin = read(frozen / "freeze.json")
    selection = read(HERE / "selection.json")
    check(E.same_json(receipts(frozen / "sources"), selection) and
          identifier(pin) == selection["frozen_files"], "source freeze drift")
    cases = read(frozen / "sources/cases.json")["cases"]
    check(len(cases) == len({c["id"] for c in cases}) == 39 and
          Counter(c["family"] for c in cases) == FAMILIES and
          len({c["shape"] for c in cases}) == 35, "changed selection or denominator")
    info = read(first / "inputs.json")
    attempt = E.attempt_keys(work / "attempt")
    check(E.same_json(attempt, info["attempt"]), "first ledger does not match active attempt")
    check(info["pass"] == "first" and info["recheck"] is None and attempt["previous"] is None and
          E.same_json(info["engine"], read(frozen / "engine.json")) and
          attempt["engine"] == E.engine_id(info["engine"]), "wrong first engine or round")
    identity = {k: identifier(attempt[k]) for k in ("proofs", "sources", "groups")}
    check(E.same_json(identity, read(HERE / "initial.json")), "wrong first invocation")
    # The first run used the older engine. Check the archive and its own stage
    # receipts, without imposing the current checkout's engine on that ledger.
    prior = E.prior(first, pin, attempt)
    return cases, attempt, prior


def providers(folder):
    names = {"record", "lag", "ticket", "shared"}
    check(not folder.is_symlink() and {p.name for p in folder.iterdir()} == names,
          "provider directory inventory")
    groups, seen = {}, set()
    for name in sorted(names):
        source = folder / name
        check(source.is_dir() and not source.is_symlink(), f"invalid provider path {name}")
        files = {}
        for path in sorted(source.iterdir()):
            check(path.is_file() and not path.is_symlink() and path.suffix == ".lean" and
                  E.SIMPLE.fullmatch(path.stem) and path.stem not in seen, f"bad module {path.name}")
            files[path.stem] = path
            seen.add(path.stem)
        check(files and (name == "shared" or name.title() + "Body" in files),
              f"missing {name} implementation")
        groups[name] = files
    return groups


def closure(units, root):
    todo, seen = [root], set()
    while todo:
        mod = todo.pop()
        check(mod in units, f"unknown local import {mod}")
        if mod in seen:
            continue
        seen.add(mod)
        todo.extend(units[mod]["imports"])
    check(set(units[root]["closure"]) == seen - {root}, f"wrong import closure {root}")
    return seen


def caller_after(text, count):
    result, n = re.subn(rb"\((act|test)([VW]) :", rb"(_\1\2 :", text)
    check(n == 2 * count, "original caller binders")
    return result


def compare_case(case, old, new, initial, plan, public):
    key = case["id"]
    parts = components(case["family"])
    expected = {}
    for part in parts:
        bodies = dict(public[part])
        if part in ("lag", "ticket"):
            bodies.update(public["shared"])
        body = part.title() + "Body"
        check(closure(new, body) == set(bodies) | {"Library", part.title() + "Model"},
              f"unused helper or cross-provider import {key}/{body}")
        expected.update(bodies)
    check(new.keys() == old.keys() | expected.keys(), f"missing or extra module {key}")
    check({m for m in expected if m in old} == {part.title() + "Body" for part in parts},
          f"provider name collision {key}")
    for mod, group in new.items():
        name = f"{key}/{mod}"
        if mod in old:
            before = old[mod]
            check(all(E.same_json(group.get(k), before.get(k))
                      for k in ("input", "name", "role", "type", "judgment", "requires", "ban", "expect")),
                  f"changed frozen claim {name}")
            if mod not in expected:
                check(group["imports"] == before["imports"] and group.get("level") == before.get("level"),
                      f"changed imports or class {name}")
        else:
            check(group["role"] == "helper", f"wrong helper role {name}")
        if mod in expected:
            check(group["level"] == "interactive" and group["input"] == f"proofs/{name}.lean",
                  f"unbilled assistance {name}")
            reference = expected[mod].read_bytes()
        elif group["input"]:
            reference = (initial / group["input"]).read_bytes()
            if mod == "Caller":
                reference = caller_after(reference, len(parts))
        else:
            continue
        check((plan / group["input"]).read_bytes() == reference, f"proof source drift {name}")


def charged(files):
    def total(entries):
        return dict(files=len(entries), lines=sum(r["lines"] for r in entries),
                    tokens=sum(r["tokens"] for r in entries))
    return dict(expanded=total(files), byte_distinct=total({r["sha256"]: r for r in files}.values()))


def provider_costs(cases, attempt):
    # One assisted file can serve both claims in a paired case. Report the
    # physical case bill and the fully expanded per-provider bill separately.
    modules, claims, by_family = [], defaultdict(list), defaultdict(list)
    occurrences = Counter()
    for case in cases:
        key = case["id"]
        units = attempt["groups"][key]
        records = {m: attempt["proofs"][f"{key}/{m}.lean"] for m, g in units.items()
                   if g["role"] in ("body", "helper")}
        modules.extend(records.values())
        by_family[case["family"]].extend(records.values())
        billed = set()
        for part in components(case["family"]):
            group = closure(units, part.title() + "Body") & records.keys()
            claims[part].extend(records[m] for m in sorted(group))
            occurrences[part] += 1
            billed.update(group)
        check(billed == records.keys(), f"unreachable billed module {key}")
    check(occurrences == {"record": 10, "lag": 19, "ticket": 19}, "provider denominators")
    return dict(case_files=charged(modules),
                claim_files=charged([r for rs in claims.values() for r in rs]),
                by_family={key: charged(rs) for key, rs in by_family.items()},
                by_provider={key: dict(claims=occurrences[key], **charged(rs)) for key, rs in claims.items()})


def rows_for(cases, attempt, report, first=None):
    mode = "first" if first is not None else "assisted"
    rows = report["records"]
    units = attempt["groups"]
    expected = {(k, m) for k, us in units.items() for m in us}
    check(set(units) == {c["id"] for c in cases} and report["planned"] == len(cases) and
          report["round"] == "v1-initial" and report["mode"] == mode, "wrong case denominator or round")
    check(len(rows) == report["groups"] == len(expected) and
          {(r["case"], r["module"]) for r in rows} == expected, "incomplete group denominator")
    grouped = defaultdict(dict)
    for row in rows:
        grouped[row["case"]][row["module"]] = row
    for c in cases:
        key = c["id"]
        original_case = first[key] if first is not None else None
        if original_case:
            check(grouped[key].keys() == original_case["groups"].keys() and
                  original_case["residuals"] == sum(r["residuals"] for r in grouped[key].values()),
                  f"first group or obligation count {key}")
        for mod, row in grouped[key].items():
            unit = units[key][mod]
            role = unit["role"]
            direct = role == "client" or (mode == "first" and role == "body")
            expected_status = "matched control" if role == "control" else "pass"
            stage = "proof" if role == "control" else None
            blocked = None
            if original_case:
                expected_status = original_case["groups"][mod]
                stage = original_case["stages"].get(mod)
                blocked = original_case["blocked"].get(mod)
            else:
                check(row["ledger"] and row["residuals"] == int(role == "control"),
                      f"missing assisted evidence or incorrect obligations {key}/{mod}")
            check(row["status"] == expected_status and row.get("stage") == stage and
                  row.get("blocked") == blocked, f"unexpected {mode} outcome {key}/{mod}")
            check(row["family"] == c["family"] and row["shape"] == c["shape"] and
                  row["role"] == role and row["level"] == unit.get("level") and
                  row["direct"] is direct and row["automatic"] is False and
                  row["complete_case"] is (mode == "assisted"), f"incorrect attribution {key}/{mod}")
    roles = dict(ROLES)
    if mode == "assisted":
        roles["helper"] = sum(g["role"] == "helper" for us in units.values() for g in us.values())
    check(E.same_json(report["roles"], roles) and E.same_json(dict(Counter(r["role"] for r in rows)), roles)
          and E.same_json(report["outcomes"], dict(Counter(r["status"] for r in rows))),
          "incorrect role or status totals")
    check(report["complete"] == (39 if mode == "assisted" else 0) and
          report["automatic_clients"] == report["automatic_bodies"] == 0, "incorrect round credit")
    return grouped


def role_stats(rows, stages):
    result = {}
    for role in sorted({row["role"] for row in rows}):
        subset = [row for row in rows if row["role"] == role]
        by_stage = defaultdict(list)
        for row in subset:
            for entry in stages[row["case"], row["module"]]:
                by_stage[entry["stage"]].append(entry)
        result[role] = dict(
            groups=len(subset), outcomes=dict(Counter(r["status"] for r in subset)),
            residuals=sum(r["residuals"] for r in subset), direct=sum(r["direct"] for r in subset),
            automatic=sum(r["automatic"] for r in subset), **measurements(subset),
            stages={k: {f: distribution(s[f] for s in ss) for f in ("wall_s", "peak_kib")}
                    for k, ss in by_stage.items()})
    return result


def statistics(directory, cases, attempt, report, first=None):
    grouped = rows_for(cases, attempt, report, first)
    stages = {}
    for key, rs in grouped.items():
        for mod, r in rs.items():
            path = directory / key / mod / "stages.json"
            if r["ledger"]:
                check(digest(path) == r["ledger"], f"changed stage ledger {key}/{mod}")
            stages[key, mod] = read(path) if r["ledger"] else []
    families, entries = {}, []
    for family in FAMILIES:
        keys = [c["id"] for c in cases if c["family"] == family]
        rows = [r for k in keys for r in grouped[k].values()]
        families[family] = dict(
            planned=len(keys), shapes=len({r["shape"] for r in rows}),
            open=sum(grouped[k]["Caller"]["status"] == "pass" for k in keys),
            complete=sum(grouped[k]["Link"]["complete_case"] for k in keys),
            authored=inputs_by_role(attempt, keys), roles=role_stats(rows, stages))
        for k in keys:
            rs = grouped[k]
            entries.append(dict(id=k, authored=inputs_by_role(attempt, [k])["expanded"],
                                outcomes={m: r["status"] for m, r in rs.items()},
                                terminal_stages={m: r["stage"] for m, r in rs.items() if "stage" in r},
                                blocked={m: r["blocked"] for m, r in rs.items() if "blocked" in r},
                                residuals=sum(r["residuals"] for r in rs.values()),
                                seconds=sum(r["wall_s"] for r in rs.values())))
    return dict(report=digest(directory / "summary.json"), machine=digest(directory / "machine.json"),
                planned=report["planned"], complete=report["complete"], groups=report["groups"],
                outcomes=report["outcomes"], automatic_bodies=report["automatic_bodies"],
                stage_counts=dict(Counter(s["stage"] for steps in stages.values() for s in steps)),
                automatic_clients=report["automatic_clients"], seconds=report["wall_s"],
                roles=role_stats(report["records"], stages), families=families, cases=entries,
                authored=inputs_by_role(attempt, grouped), providers=provider_costs(cases, attempt))


def linked(before, after, receipt):
    check(E.same_json(after["previous"], receipt) and E.same_json(after["sources"], before["sources"]),
          "assistance prior or frozen input mismatch")


def check_plan(work):
    cases, before, receipt = original(work)
    plan = work / "assisted-plan"
    after = E.attempt_keys(plan)
    linked(before, after, receipt)
    public = providers(HERE / "assisted")
    for case in cases:
        key = case["id"]
        compare_case(case, before["groups"][key], after["groups"][key],
                     work / "first/archive", plan, public)
    return cases, before, receipt, after, public


def summarize(work, checked, assisted):
    """Join an independently validated evaluator report to its checked plan."""
    cases, before, receipt, after, public = checked
    plan = work / "assisted-plan"
    prior = read(work / "first/summary.json")
    published = read(HERE / "initial-results.json")["cases"]
    first = {r["id"]: r for r in published}
    check(len(published) == len(first) == len(cases) and first.keys() == before["groups"].keys(),
          "published first denominator")
    emitters = [HERE / k for k in ("assist.py", "regression.py", "attempt.py", "inputs.py",
                                  "streams.py", "predictions.py")]
    emitters += [ROOT / "fuzz/examples/transfer.rs", *sorted(HERE.glob("*/oracle.py"))]
    return dict(selection=digest(HERE / "selection.json"), prior=receipt,
                proof_inputs=identifier(after["proofs"]), plan=digest(plan / "attempt.json"),
                implementation={k: {m: E.effort(f) for m, f in files.items()}
                                for k, files in public.items()},
                emitters={str(p.relative_to(ROOT)): E.effort(p) for p in emitters},
                first=statistics(work / "first", cases, before, prior, first),
                assisted=statistics(work / "assisted", cases, after, assisted))


def assess(work):
    checked = check_plan(work)
    assisted = E.run(work / "assisted-plan", work / "assisted", False)
    return summarize(work, checked, assisted)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = assess(args.work.resolve())
    if not args.check:
        check(not args.output.exists(), "refusing to replace a prior assessment")
        write(args.output, data)
    check(E.same_json(data, read(args.output)), "changed assistance report")
    for label in ("first", "assisted"):
        print(label, data[label]["planned"], "planned", data[label]["complete"], "complete",
              data[label]["outcomes"])
