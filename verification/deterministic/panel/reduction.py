"""Focused source prices at eight fixed public links. No acceptance or timing verdict."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import framework_cost as cost

APP = "Theseus.Applications."
BASE = "3ad4f147fc360b54f6ecb357b85a3d14c4752df7"
SOURCE = "2340ec346b87c879bb8b8e635107e545394e567b"
MODULES = "QueueOriginalLink QueueParallel ChainOriginalLink CircularOriginalLink SeekOriginalLink GrowthLink"
SELECT = {"body": ["IntList", "Queue", "Mini"], "client": ["Ring", "Search"]}
PANEL = "1ff15aac6de8fd6f4553a1734cf3a3cf1862a7f14cdcf9f2c8a0508e7ab73394"
RANGES = "c302c3eab4b83b0a222c335a7f778619d65b4c3bd4a3cd5a8a93ed2fddc970a3"
# The old intervals are inclusive. The new intervals come from the kernel dependency walk.
SITES = {
    "Queue": ("QueueActions", {"Bounded.full": (33, 43), "Bounded.empty": (45, 55),
                               "Bounded.accept": (57, 74), "Bounded.remove": (76, 100)}),
    "Mini": ("Growth.Iteration", {"Rebuild.Scan.refusal": (68, 99)}),
    "IntList": ("ChainTurn", {"Nodes.stableTurn": (31, 119)}),
    "Ring": ("CircularRead", {"Circular.ask": (16, 29), "Circular.takeFirst": (31, 44),
                              "Circular.inspectEnd": (50, 70)}),
    "Search": ("SeekClient.Calls", {"SeekClient.callAt": (18, 51)}),
}
FAILURE = "Rebuild.Scan.leaveFailure"
FINAL = ("Growth.Append", {"Rebuild.last_failed": (100, 153)})
HELPERS = {"pushField", "popField"}
HOOK = "CircularMode"


def require(test, label):
    if not test:
        raise ValueError(label)


def digest(raw):
    return sha256(raw).hexdigest()


def selected():
    source = (HERE / "direct-v1.json").read_bytes()
    require(digest(source) == PANEL, "changed comparison panel")
    panel = json.loads(source)
    pairs = [row for row in panel["cases"] if row[3] in SELECT.get(row[2], ())]
    require(len(pairs) == 8 and panel["revision"] == BASE, "changed public selection")
    return pairs


def claims(pairs):
    return sorted({n for row in pairs for n in row[5:7]} |
                  {APP + "Nodes.reverseSilent", APP + "Bounded.compareB", APP + FAILURE})


def query():
    source = (ROOT / "verification/Ranges.lean").read_bytes()
    require(digest(source) == RANGES, "changed dependency traversal")
    names = claims(selected())
    imports = "".join("import " + APP + m + "\n" for m in MODULES.split())
    return (imports + source.decode() + "\n" + "\n".join("#print axioms " + n for n in names)
            + "\nset_option maxHeartbeats 25000000 in\nset_option maxRecDepth 8192 in\n"
            + "run_meta measureDependencies [" + ",".join("`" + n for n in names) + "]\n")


def read(raw):
    pairs = selected()
    names = claims(pairs)
    lines = raw.decode().splitlines()
    require(lines[:len(names)] == [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                                  for n in names], "unexpected assumptions")
    graph = {}
    for line in lines[len(names):]:
        n, m, kind, first, last, deps = json.loads(line)
        require(n not in graph and m.startswith("Theseus.") and isinstance(deps, list)
                and 0 <= first <= last, "malformed declaration " + n)
        graph[n] = (m, kind, first, last, deps)
    require(set(names) <= graph.keys() and all(set(r[-1]) <= graph.keys() for r in graph.values()),
            "missing declaration")
    require(cost.launch.closure(graph, names) == graph.keys(), "unrelated entries")
    for _, _, _, _, _, claim, link, _ in pairs:
        require(claim in cost.launch.closure(graph, [link]), "disconnected " + link)
    obligations(graph, pairs)
    return graph


def obligations(graph, pairs):
    """Check the selected method and caller dependencies in the published proof terms."""
    def check(name, required, excluded=()):
        used = cost.launch.closure(graph, [APP + name])
        for n in required.split():
            require("Theseus." + n in used, f"{name} lost {n}")
        for n in ["run", "explore", "Logic.adequacy", "OutcomeOf", *excluded]:
            require("Theseus." + n not in used, f"{name} uses {n}")

    guard = ("Framework.Model.verify Framework.MethodRun.check Framework.Guarded.invoke "
             "Framework.Obligation.finish Framework.Located.read Framework.Definition.link ")
    for name in ["push", "pop"]:
        check("Bounded." + name, guard + "Framework.Guarded.allow Framework.Guarded.early")
    check("Bounded.implementation", "Applications.Bounded.certified Applications.Bounded.push "
          "Applications.Bounded.pop Applications.Bounded.size")
    check("Rebuild.implementation", "Applications.Rebuild.Scan.stop Applications.Rebuild.last_failed")
    for name in ["Scan.stop", "last_failed"]:
        check("Rebuild." + name, "Library.Mini.Append.denied Library.Mini.Append.failed")
    for name in ["Scan.refusal", "last_failed"]:
        check("Rebuild." + name, "Applications." + FAILURE)
    # The slot lemma is also reachable through Frame.advance. Demand this particular use.
    for name in ["Applications.Rebuild.Scan.Frame.advance", "Logic.Indexed.Slot.transport",
                 "Library.Mini.Ready.leaveBlock", "Library.Mini.PlanAt.leaveBlock", "Logic.Arguments.propagate"]:
        require("Theseus." + name in graph[APP + FAILURE][-1], f"{FAILURE} lost {name}")
    check("Nodes.reverse", "Framework.While.stable Framework.Silent.localPointer Framework.parked.updated "
          "Framework.Definition.stableMethod Library.IntList.Ready.reverse_effect")
    check("Nodes.reverseSilent", "Applications.Nodes.stableTurn Logic.Stable.silent AllocationTrace.observe")
    check("SeekClient.verify", "Library.Search.Spec Library.Search.Spec.framed Library.Search.values.split "
          "Library.Search.values.join Applications.SeekClient.reclaimed Applications.SeekClient.cleanup "
          "Applications.SeekClient.callAt Library.Search.RangeSite.grant Library.Search.RangeSite.collect Step",
          ["Library.Search.implementation", "Applications.Seek.generic", "Applications.Seek.genericAt"])
    for name in ["callAt", "cleanup"]:
        check("SeekClient." + name, "Applications.SeekClient.bindings")
    for kind in ["Window", "Weighted"]:
        check("Circular.original" + kind, "Library.Ring.Client.Provided Applications.Circular.start "
              "Logic.VerifiedMain", ["Library.Ring.implementation", "Library.Ring.Client.caller" + kind])
        check("Circular.compare" + kind, f"Library.Ring.Client.entry{kind}Body Library.Ring.implementation "
              "Logic.Linked.link")
    for row in pairs:
        check(row[5].removeprefix(APP), "", [row[1].removeprefix("Theseus.")])


def declaration(text, name, interval):
    a, b = interval
    lines = text.splitlines()
    if name == FAILURE:
        # Lean includes the two-line documentation comment in this declaration.
        require(1 <= a < b - 1 < len(lines) and lines[a-1].startswith("/-- ") and lines[a].endswith(" -/"),
                "wrong source range " + name)
        a += 2
    keyword = "private abbrev " if name in HELPERS else "theorem "
    require(1 <= a <= b < len(lines) and lines[a-1].startswith(keyword + name.split(".")[-1] + " ")
            and bool(lines[b-1]) and not lines[b] and all(not l or l.startswith(" ") for l in lines[a:b]),
            "wrong source range " + name)
    return "\n".join(lines[a-1:b])


def prices(module, before, after):
    def count(text, spans):
        lines = cost.meter.strip_comments(text, ".lean").splitlines()
        used = {i for a, b in spans for i in range(a, b + 1)} if spans else set(range(1, len(lines)+1))
        require(used and min(used) >= 1 and max(used) <= len(lines), "invalid interval")
        charges = [len(cost.meter.WORD.findall(lines[i-1])) for i in sorted(used)]
        return dict(tokens=sum(charges), lines=sum(bool(n) for n in charges))

    rel = "Theseus/Applications/" + module.replace(".", "/") + ".lean"
    old = subprocess.check_output(["git", "show", SOURCE + ":" + rel], cwd=ROOT)
    new = (ROOT / rel).read_bytes()
    require(digest(new) + "  " + rel in (ROOT / "docs/LogicVersion.sha256").read_text().splitlines(),
            "unreviewed application " + rel)
    lhs, rhs = old.decode(), new.decode()
    for name, interval in after.items():
        current = declaration(rhs, name, interval)
        if name not in HELPERS and name != FAILURE:
            original = declaration(lhs, name, before[name])
            header, sep, _ = original.partition(" := by")
            require(sep and current.startswith(header + sep), "changed statement " + name)
    return dict(path=rel, old=digest(old), current=digest(new), original=before, reached=after,
                spans=[count(lhs, before.values()), count(rhs, after.values())],
                whole=[count(lhs, []), count(rhs, [])])


def report(raw):
    graph = read(raw)
    pairs = selected()
    rows = {}
    for family, (module, old) in SITES.items():
        roots = {r[6]: r[5] for r in pairs if r[3] == family}
        reached = {link: cost.launch.closure(graph, [root]) for link, root in roots.items()}
        seen = set().union(*reached.values())
        keys = {n: APP + n for n in old}
        if family == "Mini":
            keys[FAILURE] = APP + FAILURE
        if family == "Queue":
            for h in sorted(HELPERS):
                matches = [n for n in graph if n.startswith("_private." + APP + module + ".")
                           and n.endswith("." + APP + "Bounded." + h)]
                require(len(matches) == 1, "missing or ambiguous helper " + h)
                keys[h] = matches[0]
        require(all(n in seen and graph[n][0] == APP + module for n in keys.values()),
                "unused or moved declaration in " + module)
        spans = {k: graph[n][2:4] for k, n in keys.items()}
        files = [prices(module, old, spans)]
        if family == "Mini":
            # Charge the second caller in its own file. Both calls must reach the same helper.
            second, prior = FINAL
            for k in prior:
                keys[k] = APP + k
                require(keys[k] in seen and graph[keys[k]][0] == APP + second, "missing final append")
            files.append(prices(second, prior, {k: graph[keys[k]][2:4] for k in prior}))
        if family == "Ring":
            # The client tactic is charged once in full, including all quotation work.
            for stem in ["Window", "Weighted"]:
                file = ROOT / ("Theseus/Applications/CircularOriginal" + stem + ".lean")
                require(("import " + APP + HOOK) in file.read_text().splitlines(), "missing tactic import")
            files.append(prices(HOOK, {}, {}))
        uses = {k: [s for s, n in keys.items() if n in closure] for k, closure in reached.items()}
        for link, sites in uses.items():
            expected = set() if link == APP + "Circular.compareWeighted" else set(keys)
            require(set(sites) == expected, "wrong dependency set at " + link)
        rows[family] = dict(roots=roots, declarations=uses, files=files)
    sums = {}
    for scope in ("spans", "whole"):
        sums[scope] = {k: [sum(f[scope][i]["tokens"] for f in v["files"]) for i in (0, 1)]
                       for k, v in rows.items()}
    totals = {key: [sum(amount[i] for amount in by_family.values()) for i in (0, 1)]
              for key, by_family in sums.items()}
    return dict(credit=False, totalTokens=totals, claims=claims(pairs), query=digest(query().encode()), terms=digest(raw),
                records=len(graph), rows=rows, localTokens=sums)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    choice = cli.add_mutually_exclusive_group(required=True)
    choice.add_argument("--query", action="store_true")
    choice.add_argument("--read", type=Path)
    args = cli.parse_args()
    if args.query:
        sys.stdout.write(query())
    else:
        print(json.dumps(report(args.read.read_bytes()), indent=2, sort_keys=True))
