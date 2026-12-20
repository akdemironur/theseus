"""Rebuild the direct comparison policy from the released sources and charge files."""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from types import ModuleType

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from baseline import POLICY, release
from predecessor import canonical, digest, key, read, require, same

REVISION = POLICY["launch"]
TREE = POLICY["tree"]
SOURCES = POLICY["inputs_sha256"]
MANIFEST = HERE / "direct-v1.json"
INVENTORY = "verification/inventory.json"
PLAN = "verification/measurement-framework.json"
COST = "verification/cost-policy.json"
DRAWS = "verification/draws.tsv"
METER = "scripts/framework_measure.py"
AXIOMS = "scripts/axiom_report.py"
READERS = {
    METER: "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    AXIOMS: "12b8eb78c916c9471cf743413a817c129509c5d8658054cefaee35c3a047856a",
}
SCOPES = ("spans", "replacement")
PASSES = ("fresh", "repeat")
LEVELS = {
    "contract": "contract-only client",
    "specifications": "specification-only body",
    "invariants": "annotated",
    "lemmas": "domain-assisted",
    "interactive": "interactive",
    "legacy": "legacy",
}
# Set on the B0 union before ranking. Cell is a protected regression, never
# a material body. Match the entire counterpart family when one side qualifies.
MIN_M = 10_000
FEATURES = {
    "IntList": "destructive traversal",
    "Mini": "growth, rollback and reuse",
    "Queue": "wrap, borrows and concurrent segment",
    "Search": "effectful cursor, pointer and distinct caller links",
    "Unique": "move, self-assignment and destruction",
    "Ring": "weighted traversal with overwrite",
    "Cell": "protected worker transfer",
}
# Extra checks have no denominator in the old 27-target meter.
COMPANIONS = {
    "cursor and drain": ["WhileSearch.scan", "WhileDrain.clear"],
    "counted callback": ["Budget.debit", "Budget.settle", "Budget.client",
                         "Budget.verified", "Budget.seen"],
    "wrapped and signed arithmetic": [
        "Integral." + n for n in ("advance", "adjust", "referenceSpec", "methodSpec",
                                   "reachedMax", "reachedNegative")],
    "two linked types": ["Mixed." + n for n in ("fromList", "fromOwner", "listVerified",
                                               "ownerVerified", "listSafe", "ownerSafe",
                                               "waitingReachable", "tokenReachable")],
    "two interfaces": ["Settlement." + n for n in ("pay", "verified", "verifiedAlt",
                                                  "exactFirst", "exactSecond")],
    "protected history": ["Protected." + n for n in ("Native.caller", "Native.verified",
                                                     "Native.safe", "Native.exactResult",
                                                     "Witness.blocked", "reject_lost")],
    "scalar": ["increment", "reference_bump", "bump_spec", "implementationVerified"],
}


def sources(root):
    """Accept a clean Git checkout or a pristine archive. Never walk ignored goal records."""
    if (root / ".git").exists():
        return release(root)[1]
    paths = [str(p.relative_to(root)) for p in root.rglob("*") if not p.is_dir()]
    result = {rel: digest(canonical(root / rel)) for rel in paths}
    require(key(result) == SOURCES, "different B0 file inventory")
    return result


def reader(root, script):
    """Only load pinned source bytes. Never import a cached or evidence-provided module."""
    path = canonical(root / script)
    source = path.read_bytes()
    require(sha256(source).hexdigest() == READERS[script], f"changed B0 reader {script}")
    module = ModuleType(path.stem)
    module.__file__ = str(path)
    exec(compile(source, str(path), "exec"), module.__dict__)
    return module


def meter_at(root):
    meter = reader(root, METER)
    meter.ROOT = root
    require((meter.SECONDS, meter.HEARTBEATS) == (240, 25_000_000), "different limits")
    same(sorted(meter.CLASSES), sorted(LEVELS), "input classes")
    return meter


def frozen_draws(path):
    with path.open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    ids = {(r["seed"], r["kind"], r["index"], r["family"]) for r in rows}
    result = dict(rows=len(rows), sources=len({r["source_sha256"] for r in rows}),
                  shapes=len({(r["family"], r["structure_sha256"]) for r in rows}),
                  families=Counter(r["family"] for r in rows),
                  points=Counter(r["seed"] + "-" + r["kind"] for r in rows))
    require(len(ids) == len(rows) == 309 and result["sources"] == 308
            and len(result["families"]) == 16 and result["shapes"] == 138,
            "wrong draw inventory")
    return result


def mu(cost):
    return [cost.get(field, {}).get("tokens", 0) for field in ("mechanical", "authored")]


def rank(tasks, effort):
    materials, selected, ranking = {}, {"Cell"}, {}
    for role, families in sorted(effort["family"].items()):
        require(len(families) == {"body": 9, "client": 7}[role], "changed family count")
        materials[role] = sorted(f for f, row in families.items() if mu(row)[0] >= MIN_M)
        require(len(materials[role]) >= 2, f"too few material {role} families")
        selected.update(materials[role])
        ranking[role] = sorted(([f, *mu(row)] for f, row in families.items()),
                               key=lambda row: (-row[1], -row[2], row[0]))
    # Include all tasks of each selected family, including Queue clients.
    same(sorted(selected), sorted(FEATURES), "structural coverage")
    ids = sorted(k for k, t in tasks.items() if t["family"] in selected)
    exclusive = sorted(([k, *mu(row)] for k, row in effort["exclusive"].items()
                        if tasks[k]["kind"] == "client"), key=lambda r: (-r[1], -r[2], r[0]))
    require(exclusive[0][0] in ids and exclusive[0][1] > 0, "largest exclusive client missing")
    return dict(minimum_M=MIN_M, material=materials, ranking=ranking, tasks=ids,
                features=FEATURES, largest_exclusive_client=exclusive[0])


def price(meter, root, inventory, billing, ids):
    chosen = set(ids)
    inv = dict(inventory, tasks=[t for t in inventory["tasks"] if t["id"] in chosen])
    subset = dict(billing, costs={k: billing["costs"][k] for k in chosen})
    result = meter.effort(inv, root, subset)
    require(result["tasks"].keys() == chosen, "incorrect panel denominator")
    return result


def graph_pin(path):
    """Module and constant *records* may arrive in any order. Keep every ordered edge."""
    require(path.is_file() and not path.is_symlink(), "indirect dependency graph")
    terms = {"module": {}, "declaration": {}}
    with path.open() as stream:
        for line in stream:
            row = json.loads(line)
            require(isinstance(row, list) and len(row) in (2, 6), "invalid term inventory")
            table = terms["module" if len(row) == 2 else "declaration"]
            name = row[0]
            require(name not in table, f"duplicate graph record {name}")
            table[name] = row[1:]
    require(all(terms.values()), "empty dependency graph")
    return key(terms)


def cost_pins(directory):
    # The cost exporter uses project-relative source paths. No output directory
    # is part of the measured inputs. Keep order within arrays and query text.
    names = ["inputs", "coverage", "supplemental", "spans", "replacement", "effort"]
    pins = {n + ".json": key(read(directory / (n + ".json"))) for n in names}
    pins["Query.lean"] = digest(directory / "Query.lean")
    pins["terms.jsonl"] = graph_pin(directory / "terms.jsonl")
    return pins


def costs(meter, root, files, inventory, tasks, directory):
    pins = dict(driver="scripts/framework_cost.py", inventory=INVENTORY, meter=METER,
                plan=PLAN, policy=COST, ranges="verification/Ranges.lean",
                scope="verification/inventory.py")
    same(read(directory / "inputs.json"), {k: files[p] for k, p in pins.items()}, "cost inputs")
    reports = read(directory / "effort.json")
    coverage = read(directory / "coverage.json")
    same(sorted(coverage["tasks"]), sorted(tasks), "support coverage")
    policy = read(root / COST)
    same(coverage["extras"], policy["callers"], "additional clients")
    same(coverage["files"], policy["files"], "additional charges")
    result = {}
    for scope in SCOPES:
        billing = read(directory / f"{scope}.json")
        report = meter.effort(inventory, root, billing)
        same(reports[scope]["after"], report, f"{scope} recount")
        if scope == "spans":
            selection = rank(tasks, report)
        panel = price(meter, root, inventory, billing, selection["tasks"])
        result[scope] = dict(inventory=mu(report["combined"]), panel=mu(panel["combined"]),
                             family={role: {name: mu(c) for name, c in table.items()}
                                     for role, table in panel["family"].items()})
    # Keep large source ranges external. Pin all consumed outputs, together
    # with supplemental links, erased registrations and the Lean term graph.
    return dict(charges=cost_pins(directory),
                selection=selection, tokens=result)


def identity(case):
    return [case["id"], case["target"]]


def fixed(case):
    fields = ("id", "target", "eligible", "shape", "structure", "imports", "program",
              "link_task", "launch_link", "launch_module")
    return {f: case[f] for f in fields}


def match(original, candidate):
    """The order, source recipes, historical targets and support domain are common."""
    require(original["scope"] == candidate["scope"] == "comparison", "pilot denominator")
    same([identity(c) for c in candidate["cases"]], [identity(c) for c in original["cases"]],
         "target order and coverage")
    for old, new in zip(original["cases"], candidate["cases"], strict=True):
        same(fixed(new), fixed(old), f"task scope {identity(old)}")
        for field in ("link_exclude", "link_barrier"):
            require(set(old[field]) <= set(new[field]), f"lost {field}")
        initial, = old["attempts"]
        require(new["attempts"], "no attempt")
        for attempt in new["attempts"]:
            for field in ("exclude", "barrier"):
                require(set(initial[field]) <= set(attempt[field]), f"lost {field}")


def targets(meter, root, files, inventory, plan):
    tasks = meter.validate_plan(plan, inventory)
    require(len(tasks) == 21 and len(plan["cases"]) == 27, "changed matched scope")
    require(len({c["target"] for c in plan["cases"]}) == 26, "changed distinct roots")
    shared = [c for c in plan["cases"] if c["target"] == "Theseus.Library.Search.Caller.verify"]
    require(len(shared) == len({c["link"] for c in shared}) == 2, "merged Search links")
    audit = re.findall(r"^#print axioms (\S+)", (root / "tests/Audit.lean").read_text(), re.M)
    names = {"Theseus." + n for n in audit}
    require(len(audit) == len(names) == 5641, "central audit roots")
    require(inventory["signatures"].keys() <= names, "missing historical public root")
    for group, group_roots in COMPANIONS.items():
        if group not in ("cursor and drain", "counted callback"):
            require(all("Theseus.Applications." + n in names for n in group_roots), group)
    rows = []
    for case in plan["cases"]:
        t = tasks[case["id"]]
        a, = case["attempts"]
        source = meter.link_sources(case, t, inventory)
        require(all(files[p] == inventory["files"][p] for p in source), "source mismatch")
        require({case["target"], case["link"], a["claim"], *t["controls"]} <= names,
                f"unaudited root {identity(case)}")
        rows.append([*identity(case), t["kind"], t["family"], a["class"],
                     a["claim"], case["link"], key(list(meter.commands(case, a)))])
    return tasks, dict(cases=rows, audit_roots=len(audit), audit_sha256=key(sorted(names)),
                       historical_rows=Counter(t["corpus"] for t in inventory["tasks"]),
                       historical_signatures=len(inventory["signatures"]))


def schedule():
    return [dict(id=f"{series}-{i+1}", order=arms[::(-1 if i % 2 else 1)])
            for series, arms in (("noise", ["B0a", "B0b"]), ("impact", ["B0", "B1"]))
            for i in range(5)]


def freeze(root, directory):
    files = sources(root)
    meter = meter_at(root)
    inventory = read(root / INVENTORY)
    plan = read(root / PLAN)
    match(plan, plan)
    tasks, scope = targets(meter, root, files, inventory, plan)
    return dict(schema=1, revision=REVISION, tree=TREE, all_sources=SOURCES,
                inputs={p: files[p] for p in (PLAN, INVENTORY, DRAWS, COST, METER,
                        "verification/measurement-legacy.json", "tests/Audit.lean",
                        "tests/LogicDependencies.lean", "scripts/framework_accept_plan.py",
                        "fuzz/framework_campaign.py", "fuzz/proof_campaign.py",
                        "scripts/framework_replay.py", "scripts/framework_surface.py")},
                **scope, **costs(meter, root, files, inventory, tasks, directory),
                generated=frozen_draws(root / DRAWS), companions=COMPANIONS,
                classes=LEVELS, schedule=schedule(), passes=PASSES,
                limits=dict(lean_threads=1, cases=1, heartbeats=meter.HEARTBEATS,
                            seconds=meter.SECONDS, stress=[1, 2, 4, 8, 16]),
                common_scope=key([fixed(c) for c in plan["cases"]]))


def candidate(root, project, plan_path):
    """Compare the scope and budgets before either arm is timed."""
    inventory = read(root / INVENTORY)
    original, plan = read(root / PLAN), read(plan_path)
    match(original, plan)
    meter = meter_at(root)
    meter.ROOT = project
    tasks = meter.validate_plan(plan, inventory)
    for case in plan["cases"]:
        t = tasks[case["id"]]
        paths = meter.link_sources(case, t, inventory)
        for rel in [*paths, *(str(meter.module_file(i["module"])) for i in case["imports"])]:
            require(digest(canonical(project / rel)) == inventory["files"][rel],
                    f"changed source or translation {rel}")
        for attempt in case["attempts"]:
            list(meter.commands(case, attempt))
    return key([fixed(c) for c in plan["cases"]])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("freeze", "check"))
    p.add_argument("--b0", required=True, type=Path)
    p.add_argument("--cost", required=True, type=Path)
    p.add_argument("--candidate", type=Path, help="additional preflight on the B1 project")
    p.add_argument("--candidate-plan", type=Path, help="path to the matched B1 meter plan")
    args = p.parse_args()
    require((args.candidate is None) == (args.candidate_plan is None), "need both candidate options")
    require(not args.candidate or args.action == "check", "use check for candidate preflight")
    result = freeze(canonical(args.b0), canonical(args.cost))
    if args.action == "freeze":
        print(json.dumps(result, indent=2, sort_keys=True))
        return
    expected = read(MANIFEST)
    same(result, expected, "direct-v1 manifest")
    if args.candidate:
        scope = candidate(canonical(args.b0), canonical(args.candidate), canonical(args.candidate_plan))
        same(scope, expected["common_scope"], "candidate scope")
        print("Matched candidate task scope and command preflight only")
    print(f"Checked {len(result['cases'])} pairs, {result['generated']['rows']} draws and "
          f"{len(result['selection']['tasks'])} panel tasks, manifest {key(result)}")


if __name__ == "__main__":
    require(sys.flags.isolated and sys.dont_write_bytecode, "use python3 -I -B")
    main()
