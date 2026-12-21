"""Read three matched observer jobs without executing a generator or proof.

Supply EXPORT_LOG NODES DECLARATION CHOICES SUBPROOF in that order. Pass
--lean-path with the full original consumer path for unwrapped public runs.
Otherwise use the development export's adjacent reader03, path and wrapper
records. The optional --against checks every field of a retained report.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
import retained as r
from check import HERE, ROOT, SRC, digest, read, text, require, same

BASE = SRC.parent / "observation"
ARMS = ("declaration", "choices", "subproof")
MODS = ["MeasuredCount", "MeasuredReset", "CheckCount", "CheckReset", "GetterAudit"]
LINKS = ["Maintenance." + name for name in ("linksA", "linksB", "rejectA", "rejectB")]
PROOFS = {"A": "f22caeffc0a0b89e05a4586a68ed8e531a7f5276891ddfb2f12cf7c55ee0c0dd",
          "B": "96b24261bac917c47c040221affbc2e6b5273b818bb1400ed9441fe44b13a380"}


def sources():
    extra = [*(HERE / (n + ".py") for n in ("check", "retained", "observer", "reopen")),
             *(BASE / (n + ".lean") for n in ("OldGetter", "GetterExport", "GetterData", "GetterAudit")),
             SRC.parent / "maintenance/MaintenanceClient.lean", SRC.parent / "KernelDeps.lean",
             r.HOOK, r.DATA, r.RECALL]
    observed = {str(p.relative_to(ROOT)): digest(p) for p in extra}
    lines = "".join(f"{v}  {k}\n" for k, v in observed.items())
    same(sha256(lines.encode()).hexdigest(),
         "c28da87e12b72cb12098e04b27fafa73fb34ca3a8175653541d6e29cd33e79fc", "observer source revision")
    return c.reviewed_sources() | observed


def inputs(export, nodes):
    result = {}
    for case, line in zip(c.CASES, text(export).splitlines(), strict=True):
        side, row = case.side, c.parse(line)
        payload = row["payload"]
        same(row, dict(source="Observers.Store.carry" + side, usedBy="Observers.Store.original" + side,
                       payload=payload), "producer attribution")
        same(sha256(payload.encode()).hexdigest(), PROOFS[side], "unreviewed observer proof")
        tag, entries = c.parse(payload)
        same(tag, "theseus.expr.1", "proof format")
        node = nodes / (case.name.lower() + ".dag.json")
        same(digest(node), r.PROFILE[case.name][1], "unreviewed local node")
        result[case.name] = dict(source=row["source"], usedBy=row["usedBy"], observer=PROOFS[side],
                                 bytes=len(payload.encode()), rows=len(entries), local=digest(node))
    return result


def consumer(case, folders):
    """Undo the three changes and recover the complete reviewed receipt source."""
    side, key = case.side, case.name.lower()
    filename = "Measured" + case.name + ".lean"
    decl, choice, local = [text(p / filename) for p in folders]
    template = text(SRC / ("Receipt" + case.name + ".lean"))
    require(local.startswith("import GetterData\n"), "subproof imports")
    same(choice, decl.replace(case.decision("resolve"), case.decision("reuse"), 1), "choice difference")
    removed = r.consumer(case, template, choice.replace("import GetterData", "import Measured", 1),
                         local.replace("import GetterData", "import MeasuredRecall", 1))
    # Restore the exact independent proof body from its abstract producer.
    carry = text(BASE / "OldGetter.lean").split(f"theorem carry{side} ")[1]
    hand = carry.split(" := by\n", 1)[1].split("\n\ntheorem ", 1)[0]
    use = (f'  exact reopen_decl% "getter{side}.dag.json" [Pair.edit{side}, Pair.Edits.get{side}, '
           f'editedField{side}, sel]')
    arg, ty = ("ready", "Ready") if side == "A" else ("support", "inputs")
    head, tail = template.split("def external := ")
    _, old = tail.split("theorem exchanged ")
    prefix = f"cost_theorem exchanged : ∀ (a : Args), {ty} a →"
    block = (f"  intro a {arg}\n  let external : File := {case.decision('resolve')}\n"
             f"  have accepted : Plan.Accepted ReceiptCases.{key} (prior a) external :=\n"
             "    validate% (by exact ⟨by decide,rfl,⟨rfl⟩⟩)\n")
    before, rest = decl.split(prefix)
    statement, body = rest.split(block)
    same(before, "import GetterData\n" + head.rstrip() + "\n\n", "consumer imports")
    tape = str(list(case.ordinals))
    require(statement.count(tape) == body.count(use) == body.count("old.exchange current accepted") ==
            body.count("cost_theorem retained" + side) == 1, "missing or ambiguous role")
    restored = (f"(a : Args) ({arg} : {ty} a) :" + statement.replace(tape, "external.ordinals")
                + body.replace("old.exchange current accepted", "old.exchange current (accepted a)")
                      .replace("cost_theorem retained", "theorem retained").replace(use, hand))
    same(restored, old, "unreviewed proof change")
    return removed


def commands(log, case, arm):
    lines, attempts = log.splitlines(), []
    if arm == "declaration":
        attempts = list(case.rules) * len(case.ordinals)
        same(c.parse(lines.pop(0)), dict(schema="theseus.choices/1", attempts=attempts,
             ordinals=case.ordinals), "candidate trace")
    same(lines[1::2], r.axioms(case), "command assumptions")
    first, second = map(c.parse, lines[::2])
    parent, getter = case.roots()
    if arm == "subproof":
        active = r.parent_span(first, parent, int(case.side == "B"))
    else:
        active = c.spans(first, parent, "resolve" if arm == "declaration" else "reuse", case.helpers)
    observer = c.spans(second, getter, "reuse", 0)
    require(active["stop"] <= observer["start"], "overlapping roots")
    costs = {k: active["costs"][k] + observer["costs"][k] for k in c.COSTS}
    roles = {parent: {"declaration": ["resolution"], "choices": ["tape"],
                      "subproof": ["tape", "prior"]}[arm], getter: ["stored declaration"]}
    return dict(commands=[active, observer], roles=roles, attempts=attempts, candidates=len(attempts), costs=costs)


def support(search):
    paths = list(map(c.canonical, search.split(os.pathsep)))
    require(len(set(paths)) == len(paths) and all(p.is_dir() for p in paths) and
            os.pathsep.join(map(str, paths)) == search, "consumer paths")
    for mod in [*MODS, "OldGetter", "GetterExport"]:
        require(not r.object_hits(paths, mod), "prior result visible " + mod)
    observed = {}
    for mod in ("GetterData MeasuredRecall Measured CommandCost ReceiptProfiles ReuseCount ReuseReset "
                "Observers MaintenanceClient tests.framework.AuditParts Theseus.Framework.ChoiceTrace "
                "Theseus.Framework.ChoiceMode Theseus.Framework.ProofRecall Theseus.Framework.ProofData "
                "A B EditA EditB Compare").split():
        hits = {str(p): digest(p) for p in r.object_hits(paths, mod)}
        require(len(set(hits.values())) == 1, "missing or inconsistent dependency " + mod)
        observed[mod] = hits
    return paths, observed


def trial(arm, folder, paths, data):
    names = ["pins.json", "getterA.dag.json", "getterB.dag.json"]
    for case in c.CASES:
        if arm != "declaration":
            names.append(case.name.lower() + ".json")
        if arm == "subproof":
            names.append(case.name.lower() + ".dag.json")
    names.extend(m + ext for m in MODS for ext in (".lean", ".olean"))
    names.extend(m + ext for m in [*MODS, "replay"] for ext in (".log", ".err", ".json"))
    pins = c.inventory(folder, names)
    pin_id = pins.pop("pins.json")
    same(pins, read(folder / "pins.json"), "changed job inventory")
    require(len({pins[m + ".olean"] for m in MODS}) == len(MODS), "duplicate object")
    for case in c.CASES:
        key = case.name.lower()
        same(pins["Check" + case.name + ".lean"], case.audit_sha, "application audit")
        same(pins["getter" + case.side + ".dag.json"], data[case.name]["observer"], "producer mismatch")
        if arm != "declaration":
            same(pins[key + ".json"], digest(SRC / (key + ".json")), "changed choice tape")
        if arm == "subproof":
            same(pins[key + ".dag.json"], data[case.name]["local"], "changed prior subproof")
    same(pins["GetterAudit.lean"], digest(BASE / "GetterAudit.lean"), "getter audit or controls")
    times = {}
    for i, label in enumerate([*MODS, "replay"]):
        row = read(folder / (label + ".json"))
        stage = "consumer" if i < 2 else "replay" if label == "replay" else "audit"
        modules = MODS if stage == "replay" else [label, label]
        times[label] = c.invocation(row, stage, modules, folder, paths)
        same(text(folder / (label + ".err")), "", "unexpected stderr")
        if stage != "replay":
            with (folder / (label + ".olean")).open("rb") as f:
                require(f.read(14) == b"olean\x04\x014.37.1\0", "object format")
        if stage == "audit":
            expected = LINKS if label == "GetterAudit" else []
            same(text(folder / (label + ".log")).splitlines(),
                 [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in expected],
                 "audit diagnostics or missing controls")
    same(text(folder / "replay.log").splitlines(), ["replaying " + m for m in reversed(MODS)], "replay")
    cases = {k.name: commands(text(folder / ("Measured" + k.name + ".log")), k, arm) for k in c.CASES}
    return dict(path=str(folder), pins=pin_id, artifacts=pins, cases=cases, stageElapsedNs=times)


def wrappers(export, nodes, jobs, support_ids):
    root, costs = export.parent, {}
    for mod, label in (("GetterExport", export.stem), ("GetterData", "GetterData03")):
        src, obj = BASE / (mod + ".lean"), root / (mod + ".olean")
        c.signature(root / (label + ".sha256"), [src, obj])
        same(digest(root / (label + ".lean")), digest(src), "tool source")
        cmd = f"lake env lean -j1 -DElab.async=false -R {BASE.relative_to(ROOT)} -o {obj} {src.relative_to(ROOT)}"
        costs[mod] = c.resource(root / (label + ".time"), cmd)
    same(text(root / "GetterData03.log"), "", "adapter diagnostics")
    reader = root / "GetterData.olean"
    require(set(support_ids["GetterData"].values()) == {digest(reader)}, "reader object")
    files = [HERE / (n + ".py") for n in ("probe", "reopen", "observer")]
    files.extend([reader, export, nodes / "count.dag.json", nodes / "reset.dag.json"])
    for arm, job in jobs.items():
        folder = Path(job["path"])
        for action, labels in [("consumers", MODS[:2]), ("audits", [*MODS[2:], "replay"])]:
            key = action + "-" + folder.name
            c.signature(folder.parent / (key + ".sha256"), files)
            same(text(folder.parent / (key + ".log")), "", "wrapper diagnostics")
            cmd = f"python3 -IB {files[2].relative_to(ROOT)} {action} {arm} {export} {nodes} {folder}"
            costs[key] = c.resource(folder.parent / (key + ".time"), cmd)
            require(sum(job["stageElapsedNs"][k] for k in labels) <= (costs[key]["wallCs"] + 1) * 10**7,
                    "child exceeds wrapper duration")
    return costs


def check(export, nodes, declaration, choices, subproof, lean_path=None):
    export, nodes, *folders = map(c.canonical, [export, nodes, declaration, choices, subproof])
    require(len(set(folders)) == 3, "repeated arm")
    src, data = sources(), inputs(export, nodes)
    search = lean_path if lean_path is not None else os.pathsep.join(
        [str(export.parent / "reader03"), text(export.parent / "path").strip()])
    paths, support_ids = support(search)
    jobs = {arm: trial(arm, p, paths, data) for arm, p in zip(ARMS, folders, strict=True)}
    outer = wrappers(export, nodes, jobs, support_ids) if lean_path is None else None
    for i, mod in enumerate(MODS):
        ids = {job["artifacts"][mod + ".olean"] for job in jobs.values()}
        require(len(ids) == (3 if i < 2 else 1), "unexpected object pairing " + mod)
    comparisons = {}
    for case in c.CASES:
        decl, tape, node = [job["cases"][case.name] for job in jobs.values()]
        same(node["commands"][0]["charges"]["receipt"],
             {k: tape["commands"][0]["costs"][k] for k in ("replay", "validation")}, "choice tape charge")
        comparisons[case.name] = dict(removedLocal=consumer(case, folders), ordinals=case.ordinals,
            declarationMinusChoices=r.delta(decl, tape), choicesMinusSubproof=r.delta(tape, node),
            declarationMinusSubproof=r.delta(decl, node))
    return dict(schema="theseus.observer-review/1", sources=src, export=digest(export), proofs=data,
                jobs=jobs, comparisons=comparisons, modules=MODS, auditRoots=LINKS, leanPath=search,
                observedObjects=support_ids, outer=outer, savingsCredit=False,
                scope=["Read-only consistency and selected object identities. No execution authentication.",
                       "Only marked commands. Replay and validation enter elaboration. No paired trial.",
                       "Only labelled policy visits. No count of kernel reductions or other searches.",
                       "Replay records are module acknowledgements. Null outer omits wrapper checks."])


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ["export", "nodes", *ARMS]:
        p.add_argument(field, type=Path)
    p.add_argument("--lean-path", help="full consumer path including GetterData, omit wrapper checks")
    return p


if __name__ == "__main__":
    cli = parser()
    cli.add_argument("--against", type=Path)
    args = vars(cli.parse_args())
    previous = args.pop("against")
    try:
        report = check(**args)
        if previous:
            same(report, read(previous), "changed retained report")
        print(json.dumps(report, indent=2, sort_keys=True))
    except (ValueError, OSError, KeyError, TypeError, IndexError, AttributeError) as e:
        sys.exit(f"observer review failed: {e}")
