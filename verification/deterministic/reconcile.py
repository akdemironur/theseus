"""Cross-check replay, proof and caller occurrences independently of the ledger totals."""
from collections import Counter
import csv
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / "panel"), str(HERE.parent / "continuation")]
import framework_replay_parts as parts
import panel
import records
from predecessor import canonical, digest, key, read, require, same
from baseline import POLICY, save

ABSENT = [
    ["v1", "PairedStream24", "Transfer.Lag.ready"],
    ["v1", "PairedStream24", "Transfer.Ticket.exchange"],
    ["v1", "PairedStream28", "Transfer.Ticket.exchange"],
    ["v1", "PairedStream30", "Transfer.Ticket.vacant"],
    ["v2", "PairedStream30", "Transfer.Lifetime.submit"],
    ["v3", "PairedStream28", "Transfer.Array.total"],
    ["v3", "PairedStream30", "Transfer.Array.total"],
]


def history_calls(summary, third):
    # A law with two syntactically identical applications still has just
    # one binder here. The historical audit separately checks the term.
    same(sorted(summary["rounds"]), ["v1", "v2", "v3"], "caller rounds")
    skipped = []
    used, contexts, providers = 0, 0, 0
    for label, batch in summary["rounds"].items():
        ids = [x["case"] for x in batch["callers"]]
        require(len(ids) == len(set(ids)) == 39, "missing or repeated caller")
        contexts += len(batch["histories"])
        seen = Counter(c for row in batch["histories"] for c in row["cases"])
        same(seen, {c: 2 if c.startswith("Paired") else 1 for c in ids},
             "provider occurrences")
        providers += seen.total()
        for row in batch["callers"]:
            require(bool(row["laws"]), "caller without public inputs")
            for law in row["laws"]:
                require(type(law["used"]) is bool, "non-boolean projection flag")
                if law["used"]:
                    require(law["projection"], "used without projection")
                    used += 1
                else:
                    skipped.append([label, row["case"], law["law"]])
    same(sorted(skipped), ABSENT, "absent caller projections")
    same([contexts, providers, used], [15, 144, 425], "caller law coverage")
    audited = sorted(x["case"] for x in summary["rounds"]["v3"]["callers"])
    same(sorted(x["id"] for x in third["cases"]), audited, "third caller inventory")
    outcomes = Counter()
    for row in third["cases"]:
        require(row["linked"] is True and row["automatic"] is True and not row["blocked"],
                "unlinked automatic client")
        same(row["failed_stages"], {"Wrong": "proof"}, "wrong control stage")
        outcomes.update(row["outcomes"].values())
    same(outcomes, {"pass": 870, "matched control": 39}, "group coverage")
    return dict(callers=117, used=used, skipped=skipped, contexts=contexts, providers=providers,
                third_initial_clients=len(audited), third_automatic_providers=0)


def manifests(src, plan):
    with (src / "verification/draws.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    expected = {}
    for row in rows:
        prefix = row["seed"] + ":" if row["kind"] == "draw" else "edge-"
        expected[row["family"], prefix + row["index"]] = row
    require(len(rows) == len(expected) == plan["proof_inputs"], "ambiguous draw key")
    return expected


def case_record(row, stage, report, record, wanted, ordinal):
    point = row["family"], row["point"]
    require(point in wanted and row["status"] == "pass", "unexpected or failed replay")
    target = wanted[point]
    if target:
        same(row["case"], dict(family=row["family"], **{k: int(target[k]) for k in
             ("shape", "n", "k")}), "draw values")
        same(row["source_sha256"], target["source_sha256"], "different source")
    if report["kind"] == "framework":
        same([record["family"], record["point"], record["source_sha256"]],
             [*point, row["source_sha256"]], "generation/replay identity")
        if target:
            for k in ("spec_sha256", "structure_sha256"):
                same(record[k], target[k], k)
        auto = record["automatic_client"] if "automatic_client" in record else record["first"]["caller"]
        same(auto, row["family"] not in ("mini", "dynamic", "refarray"), "client class")
        require(type(record["audited"]) is int and record["audited"] > 0, "missing audit")
    else:
        same([record["case"], record["sha256"], record["after"]],
             [row["case"], row["source_sha256"], "pass"], "launch record")
        require(len(record["native"]) == 4, "launch observations")
    identity = dict(gate=stage["id"], kind=report["kind"], ordinal=ordinal,
                    family=point[0], point=point[1], input=report["input"],
                    directory=row["directory"], source=row["source_sha256"],
                    record=row["record_sha256"], modules=row["modules"], graph=key(row["graph"]),
                    objects=key(row["files"]), controls=record["controls"])
    return dict(identity, execution=key(identity), stages=row["stages"],
                classification={k:record[k] for k in ("first", "body_class", "cut_class",
                    "automatic_client", "audited", "witnesses", "schedules") if k in record})


def campaigns(src, gates, plan):
    """Use the release's pure report combiner. Never regenerate draws on readback."""
    with TemporaryDirectory() as cache:
        cache0, paths = sys.pycache_prefix, sys.path.copy()
        try:
            sys.pycache_prefix = cache
            sys.path.insert(0, str(src / "fuzz"))
            import framework_campaign as campaign
        finally:
            sys.pycache_prefix, sys.path[:] = cache0, paths
    require(campaign.ROOT == src, "wrong campaign reader")
    files = campaign.inputs()
    reports = {}
    for arm in ("frozen", "fresh"):
        full = arm == "frozen"
        root = canonical(Path(gates[arm]["path"]) / "campaign")
        settings = read(root / "inputs.json")
        same([settings["point"], settings["seed"], settings["tests"], settings["files"]],
             [None, None if full else plan["fresh_seed"],
              None if full else plan["fresh_per_family"], files], "campaign inputs")
        groups = {g: read(root / g / "report.json") for g in campaign.DRIVERS}
        keys = sorted((r["family"], r["point"], r["origin"], *(r[k] for k in campaign.HASHES))
                      for report in groups.values() for r in report["records"])
        same(key(keys), POLICY["campaign_keys"][arm], "source, specification or structure")
        computed = campaign.combine(groups, campaign.manifest() if full else keys, full)
        same(computed, read(root / "report.json"), "published campaign")
        reports[arm] = (root, settings["cli"], computed)
    return reports


def generated(src, gates, plan, replay_src):
    """Require complete raw case replay plus each *distinct* fresh aggregate."""
    reader = parts.frozen(src)
    # Inventory commands name the isolated copy. Only data is read from it.
    reader.INSPECTOR = canonical(replay_src / "scripts/ReplayInventory.lean")
    same(digest(reader.INSPECTOR), parts.INSPECTOR, "isolated inspector")
    arms = campaigns(src, gates, plan)
    fixed = manifests(src, plan)
    additional = {(f, f"{plan['fresh_seed']}:{i}"): None for f in plan["families"]
                  for i in range(plan["fresh_per_family"])}
    rows, aggregates, counts = [], [], Counter()
    for prefix, wanted, label in [("", fixed, "aggregate"), ("fresh-", additional, "fresh-aggregate")]:
        group = [g for g in gates.values() if g["stage"].startswith(prefix + "replay-")]
        aggregate = canonical(Path(gates[label]["path"]) / "checked")
        combined = read(aggregate / "summary.json")
        require(combined["complete"] and combined["fresh"] and not combined["failures"],
                "missing fresh check")
        same((aggregate / "fresh.log").read_text().splitlines(),
             ["replaying GeneratedAudit with --fresh"], "aggregate acknowledgement")
        fresh_rows = []
        campaign, cli, summary = arms["fresh" if prefix else "frozen"]
        for stage, ref in zip(group, combined["reports"], strict=True):
            root = canonical(Path(stage["path"]) / "checked")
            same([ref["path"], ref["sha256"]], [str(root), digest(root / "summary.json")],
                 "coverage reference")
            report = reader.validated(root)
            kind = report["kind"]
            same([report["input"], kind, report["passed"], report["module_count"]],
                 [ref["input"], ref["kind"], ref["count"], ref["modules"]], "case group")
            folder = canonical(report["input"])
            if kind == "framework":
                require(folder.parent.parent == campaign, "foreign campaign")
                same(digest(folder / "theseus"), cli, "case executable")
                records_here = summary["parts"][folder.parent.name]["records"]
            else:
                records_here = read(folder / "results.json")
            cases = zip(report["rows"], records_here, strict=True)
            for i, (row, record) in enumerate(cases):
                item = case_record(row, stage, report, record, wanted, i)
                fresh_rows.append(item)
                counts[prefix + kind] += len(item["modules"])
        for arm in (["framework"] if prefix else ["launch", "framework"]):
            actual = [(r["family"], r["point"]) for r in fresh_rows if r["kind"] == arm]
            same(sorted(actual), sorted(wanted), f"{prefix}{arm} denominator")
        same([combined["passed"], combined["module_count"]],
             [len(fresh_rows), sum(len(r["modules"]) for r in fresh_rows)], "aggregate totals")
        representative = combined["representative"]
        require(sum(all(representative[k] == r[k] for k in
                        ("kind", "input", "directory", "family", "point", "modules")) and
                    representative["source_sha256"] == r["source"] for r in fresh_rows) == 1,
                "wrong representative")
        aggregates.append(dict(report=digest(aggregate / "summary.json"), representative=representative,
                               closure=key(combined["closure"]), imports=key(combined["case_imports"])))
        rows.extend(fresh_rows)
    same(counts, {"launch": 856, "framework": 2144, "fresh-framework": 678}, "module scopes")
    require(len({r["execution"] for r in rows}) == len(rows) == 714, "repeated trial")
    return dict(rows=rows, aggregates=aggregates, modules=counts,
                campaigns={arm: {k: r[k] for k in ("totals", "searches", "families", "sources")}
                           for arm, (_, _, r) in arms.items()})


def analyze(src, data, plan, audit, *, successor=None):
    require(bool(data["continuation"]) == (successor is not None),
            "continuation replay requires the archived successor path")
    gates = {r["stage"]: r for r in data["gates"]}
    same(list(gates), plan["stages"], "denominator")
    history = history_calls(read(Path(gates["v3-history-audit"]["path"]) / "post/summary.json"),
                            read(Path(gates["v3-transfer"]["path"]) / "combined.json"))
    result = panel.freeze(src, Path(gates["effort"]["path"]) / "cost")
    same(result, read(panel.MANIFEST), "panel")
    matched = records.assemble(src, Path(data["context"]["run"]))
    save(audit / "matched.json", matched)
    records.validate(matched, read(audit / "matched.json"))
    replay_src = (Path(successor) / "jobs/resolver.0000/current"
                  if successor is not None else Path(data["context"]["run"]) / "current")
    replay = generated(src, gates, plan, replay_src)
    save(audit / "generated.json", replay)
    return dict(history=history, panel=key(result), matched=digest(audit / "matched.json"),
                generated=digest(audit / "generated.json"), modules=replay["modules"])
