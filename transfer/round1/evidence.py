"""Join independent observations to the kernel ledger, preserving failures and classes."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
from statistics import fmean, median

from inputs import E, HERE, ROOT, check, digest, identifier, read, receipts, write
import observations


def distribution(values):
    xs = [x for x in values if x is not None]
    if not xs:
        return {"available": 0}
    return dict(available=len(xs), minimum=min(xs), mean=fmean(xs), median=median(xs),
                maximum=max(xs), total=sum(xs))


def measurements(rows):
    rows = [r for r in rows if r["ledger"]]
    return {field: distribution(row.get(field) for row in rows)
            for field in ("wall_s", "peak_kib", "artifact_bytes", "profile_units")}


def audit(work):
    pinned = read(HERE / "selection.json")
    sources = work/"frozen/sources"
    check(E.same_json(receipts(sources), pinned), "input drift before measurement")
    attempt = E.attempt_keys(work/"attempt")
    identity = {key: identifier(attempt[key]) for key in ("sources", "proofs", "groups")}
    check(E.same_json(identity, read(HERE/"initial.json")) and attempt["previous"] is None,
          "wrong initial invocation")
    report = E.run(work/"attempt", work/"first", False)
    check(report["mode"] == "first" and report["planned"] == len(pinned["cases"]) == 39,
          "wrong proof inventory")
    obs = observations.campaign(work/"frozen", work/"observations", False)
    return pinned, report, obs, attempt


def inputs_by_role(attempt, cases):
    all_files, unique = defaultdict(list), defaultdict(dict)
    direct = defaultdict(list)
    for case in cases:
        for g in attempt["groups"][case].values():
            if g.get("input") is None:
                continue
            where, path = g["input"].split("/", 1)
            record = attempt[where][path]
            role = g["role"]
            all_files[role].append(record)
            unique[role][record["sha256"]] = record
            if "invocation_tokens" in g:
                direct[role].append([g["statement_tokens"], g["invocation_tokens"]])
    def total(records):
        return dict(files=len(records), lines=sum(x["lines"] for x in records),
                    tokens=sum(x["tokens"] for x in records))
    return dict(expanded={k: total(v) for k, v in all_files.items()},
                byte_distinct={k: total(v.values()) for k, v in unique.items()},
                direct={k: dict(statement_tokens=distribution(w[0] for w in v),
                                invocation_tokens=distribution(w[1] for w in v)) for k, v in direct.items()})


def summarize(work, pinned, proofs, obs, attempt):
    cases = {r["id"]: r for r in pinned["cases"]}
    check(len(cases) == len(pinned["cases"]) == len(obs["records"]) == obs["planned"]
          == proofs["planned"] == 39, "incomplete joined report")
    native = {r["case"]: r for r in obs["records"]}
    check(cases.keys() == native.keys() == attempt["groups"].keys(), "inconsistent observations")
    records = defaultdict(dict)
    stages = defaultdict(list)
    for row in proofs["records"]:
        key, mod = row["case"], row["module"]
        check(key in cases and mod not in records[key], f"unrecognized or repeated unit {key} {mod}")
        path = work/"first"/key/mod/"stages.json"
        if row["ledger"]:
            for s in read(path):
                stages[s["stage"]].append(s)
        records[key][mod] = row
    families, overall = {}, []
    for family in sorted({r["family"] for r in cases.values()}):
        names = [key for key in cases if cases[key]["family"] == family]
        entries = []
        for key in names:
            source = cases[key]
            data = native[key]
            groups = records[key]
            check(groups.keys() == attempt["groups"][key].keys(), "missing proof group")
            check(data["allowed"] == [source["answer"]] and data["family"] == family and
                  identifier(data["shape"]) == source["shape"], "inconsistent target or shape")
            complete = all(r["status"] == ("matched control" if r["role"] == "control" else "pass")
                           for r in groups.values())
            for m, r in groups.items():
                planned = attempt["groups"][key][m]
                check(planned["role"] == r["role"] and planned.get("level") == r["level"]
                      and r["direct"] is (r["role"] in E.DIRECT and E.DIRECT[r["role"]] == r["level"]),
                      "changed proof class")
                check(r["complete_case"] is complete and
                      r["automatic"] is (complete and r["direct"]), "incorrect proof attribution")
            entries.append(dict(id=key, shape=source["shape"], source=source["source"],
                                answer=source["answer"], linked=complete, observed=data["complete"],
                                automatic=groups["Caller"]["automatic"], residuals=sum(
                                    r["residuals"] for r in groups.values()),
                                groups={m: r["status"] for m, r in groups.items()},
                                stages={m: r.get("stage") for m, r in groups.items() if r.get("stage")},
                                blocked={m: r["blocked"] for m, r in groups.items() if r["status"] == "blocked"},
                                native=data["native"], observation_failures=data["failures"],
                                seconds=sum(r["wall_s"] for r in groups.values())))
        families[family] = dict(planned=len(names), eligible=len(names),
                                open=sum(x["groups"]["Caller"] == "pass" for x in entries),
                                complete=sum(x["linked"] for x in entries),
                                automatic=sum(x["automatic"] for x in entries),
                                observations=sum(x["observed"] for x in entries),
                                sources=len({x["source"] for x in entries}),
                                shapes=len({x["shape"] for x in entries}),
                                seconds=distribution(x["seconds"] for x in entries),
                                authored=inputs_by_role(attempt, names))
        overall.extend(entries)
    check(sum(e["automatic"] for e in overall) == proofs["automatic_clients"] and
          sum(e["linked"] for e in overall) == proofs["complete"] and
          sum(e["observed"] for e in overall) == obs["complete"], "wrong aggregate")
    roles = {}
    for role in sorted(proofs["roles"]):
        tasks = [r for r in proofs["records"] if r["role"] == role]
        roles[role] = dict(count=len(tasks), automatic=sum(r["automatic"] for r in tasks),
                           outcomes=dict(Counter(r["status"] for r in tasks)), **measurements(tasks))
    for name, expected in (("client", 39), ("body", 48), ("link", 39), ("control", 39)):
        check(roles[name]["count"] == expected, f"{name} denominator")
    emitters = [HERE / name for name in ("inputs.py", "attempt.py", "streams.py", "predictions.py")]
    emitters.append(ROOT / "fuzz/examples/transfer.rs")
    emitters.extend(sorted(HERE.glob("*/oracle.py")))
    return dict(initial=read(HERE/"initial.json"), machine=digest(work/"first/machine.json"),
                families=families, cases=overall, roles=roles,
                proof_report=digest(work/"first/summary.json"),
                sample_report=digest(work/"observations/summary.json"),
                stages={name: {k: distribution(r[k] for r in rows) for k in ("wall_s", "peak_kib")}
                        for name, rows in stages.items()},
                authored=inputs_by_role(attempt, cases),
                emitters={str(p.relative_to(ROOT)): E.effort(p) for p in emitters},
                observations={k: v for k, v in obs.items() if k != "records"})


def comparable(data):
    # Host-specific pins, output hashes, profiles and timing are individual
    # measurements. Keep every case identity, class, outcome and observation.
    return dict(initial=data["initial"], authored=data["authored"], emitters=data["emitters"],
                cases=[{k: v for k, v in row.items() if k != "seconds"} for row in data["cases"]],
                observations={k: v for k, v in data["observations"].items() if k != "pins"},
                roles={role: {k: row[k] for k in ("count", "automatic", "outcomes")}
                       for role, row in data["roles"].items()},
                families={family: {k: v for k, v in row.items() if k != "seconds"}
                          for family, row in data["families"].items()})


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    work = args.work.resolve()
    data = summarize(work, *audit(work))
    if not args.check:
        check(not args.output.exists(), "refusing to replace an existing result")
        write(args.output, data)
    check(E.same_json(data, read(args.output)), "changed combined report")
    check(E.same_json(comparable(data), comparable(read(HERE/"initial-results.json"))),
          "attempt differs from published first outcomes")
    for family, info in data["families"].items():
        print(family, {k: v for k, v in info.items() if isinstance(v, int)})
