"""Independent reader for the public scalar-reference shadow.

The reader recomputes import order and visibility, per-root reachability and
the policy verdict. A complete fresh kernel replay still belongs to each arm.
"""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / part) for part in ("verification/continuation", "scripts")]
from predecessor import canonical, digest, key, read, require, same
import framework_accept
import framework_replay

ARMS = ("isolated", "immutable-base", "shared-graph", "controls")
ROLES = ("Body", "Facts")
STAGE = ("Program", *ROLES, "Caller")
FIT = "Theseus.Logic.Fits.eq_1"
PROVIDER, SPEC = "Campaign.implementation", "Campaign.Spec"
ROOTS = {"Body": [FIT, PROVIDER + "._proof_1_2", PROVIDER + "._proof_1_3", PROVIDER],
         "Facts": [FIT, "Campaign.admissible._proof_1_2", "Campaign.admissible",
                   "Campaign.update", SPEC, "Campaign.Domain", "Campaign.inhabited"]}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
# Same exclusions as the generated audit of scalar.000-reference.
AUDIT = "ac205fe631afc1195f1bd046e182f598b8f26680744edd7326d78b54c6f3fd5a"
EXCLUDED = ["Theseus." + n for n in (
    "Applications Library run traverse explore Steps RollbackTrace.record AllocationTrace.record "
    "CoreLife.ground CoreLife.Accepted Fixture Lifetime Examples Logic.restore Logic.many_spec "
    "Logic.many_client_at Reaches OutcomeOf RollbackTrace.Walk Logic.adequacy").split()]
POLICY = {
    PROVIDER: (["Campaign.program", "Theseus.Logic.point", "Theseus.Framework.Definition.refSpec",
                "Theseus.Logic.RefSpec.prove"], ["Campaign.caller", "Theseus.Logic.VerifiedMain"]),
    SPEC: (["Campaign.program", "Theseus.Logic.RefSpec"], [PROVIDER]),
}


def direct(last="Reference"):
    return [dict(module=n, importAll=False, isExported=True, isMeta=i == 1)
            for i, n in enumerate(("Init", "Init", "Program", "Theseus.Framework." + last))]


def reference(pilot):
    """Read only pilot-owned material. Do not follow links into generation runs."""
    context, summary = read(pilot / "context.json"), read(pilot / "summary.json")
    src, ref = pilot / "engine/current", pilot / "reference"
    tree = framework_accept.Tree()
    same(key([context, tree.snapshot(ref), read(pilot / "serial.json")]), summary["inputs"],
         "pilot serial binding")
    same(context["out"], str(pilot), "pilot root")
    prefix = canonical(context["tools"]["prefix"])
    path = context["resolver"]["lean_path"]
    bases = [canonical(p) for p in path.split(":")]
    require(bases and bases[-1] == prefix / "lib/lean" and
            all(p.is_relative_to(src) for p in bases[:-1]), "unexpected resolver")
    same(context["environment"]["LEAN_NUM_THREADS"], "1", "pilot threads")
    # Bind the complete approved search roots, including packages, extensions
    # and tool executables. The file cache is internal to this invocation.
    def stable():
        same(tree.snapshot(src), context["fixture"]["state"]["builds"][0], "pilot engine")
        same(tree.snapshot(prefix / "bin"), context["tools"]["binaries"], "pilot tools")
        same(tree.snapshot(prefix / "lib/lean"), context["tools"]["lean"], "toolchain")

    cases = {}
    selected = None
    for group in ("scalar", "guard", "fifo", "reverse", "search", "selected", "launch", "payment"):
        folder = ref / group
        if group == "payment":
            stages = read(folder / "commands.json")
            rows = [dict(directory=group, modules=stages[1]["command"][2:], stages=stages, status="pass")]
        else:
            data = read(folder / "summary.json")
            same([data["lean_path"], data["threads"], data["complete"]], [path, 1, True], group)
            rows = data["rows"]
        for row in rows:
            ident = ("combined" if group == "payment" else group) + "." + row["directory"]
            names = row["modules"]
            require(ident not in cases and row["status"] == "pass", "case identity")
            inventory, kernel = row["stages"]
            same(kernel["command"], ["leanchecker", "-v", *names], "unchanged kernel command")
            same(inventory["command"][3:], names, "module arguments")
            logs = []
            for stage in (inventory, kernel):
                file = canonical(folder / stage["log"])
                require(file.parent == folder and stage["status"] == 0, "invalid historical command")
                same(digest(file), stage["log_sha256"], stage["log"])
                logs.append(file.read_text().splitlines())
            framework_replay.replay_outputs(logs[1], names)
            entries = []
            for n, line in zip(names, logs[0], strict=True):
                module, resolved, count, imports = line.split("\t")
                same(module, n, "inventory order")
                entries.append(dict(name=n, resolved=resolved, constants=int(count), imports=imports.split()))
            cases[ident] = dict(commands=row["stages"], arguments=entries)
            if ident == "scalar.000-reference":
                selected = row
                same([entries[names.index(m)]["imports"] for m in ROLES],
                     [[x["module"] for x in direct()]] * 2, "ordered role imports")
    count = sum(len(c["arguments"]) for c in cases.values())
    same([len(cases), count, summary["cases"], summary["modules"]], [23, 137, 23, 137], "A5 denominator")
    require(selected is not None, "missing pair")
    same(selected["case"], dict(family="reference", k=1, n=18, shape=0), "selected case")
    same(selected["modules"], sorted((*STAGE, "Audit", "Link", "Witness")), "case modules")
    same([selected["files"]["Audit"]["source_sha256"], digest(pilot / "stages/Audit-profile/Audit.lean")],
         [AUDIT, AUDIT], "generated policy")
    objects = pilot / "fresh/checked/root"
    for name, info in selected["files"].items():
        same(digest(canonical(objects / (name + ".olean"))), info["olean_sha256"], name)
    for m in ROLES:
        same(selected["graph"][m]["constants"], len(ROOTS[m]), m)
    stable()
    return (dict(inputs=summary["inputs"], cases=cases, files=selected["files"]),
            prefix, bases, objects, stable)


def resolution(parts, bases):
    """Private-level imports visit every reachable module in DFS postorder."""
    modules = {v["effective"]["module"]: v for v in parts}
    require(len(modules) == len(parts), "module collision")
    order, seen, done = [], set(), set()
    files = {}
    def visit(edge):
        m = edge["module"]
        if m in seen:
            require(m in done, "import cycle")
            return
        seen.add(m)
        require(re.fullmatch(r"(?:Program|(?:Init|Lean|Std|Theseus|Qq|Iris|Batteries)(?:\.\w+)*)", m),
                f"unauthorized module {m}")
        require(m in modules, f"unresolved import {m}")
        row = modules[m]
        same(row["effective"], dict(module=m, importAll=True, isMeta=edge["isMeta"], isExported=False),
             "effective visibility " + m)
        for e in row["imports"]:
            visit(e)
        done.add(m)
        order.append(m)
        candidate = Path(*m.split(".")).with_suffix(".olean")
        hits = [root / candidate for root in bases if (root / candidate).is_file()]
        require(len(hits) == 1, f"missing or shadowed {m}")
        obj, = hits
        paths = [obj]
        if row["module"]:
            paths += [obj.with_suffix(".olean.server"), obj.with_suffix(".olean.private")]
        if obj.with_suffix(".ir.sig").exists():
            paths += [obj.with_suffix(".ir.sig"), obj.with_suffix(".ir")]
        same(row["files"], list(map(str, paths)), "ordered resolved parts for " + m)
        for p in paths:
            canonical(p)
            require(p not in files, "duplicate object part")
            files[p] = m
    for edge in direct():
        visit(edge)
    same(order, list(modules), "ordered dependency closure")
    return files


def reach(edges, start):
    seen, todo = set(), [start]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            require(n in edges, f"incomplete graph at {n}")
            todo.extend(edges[n])
    return seen


def validate(row):
    """Do not trust a role-level success bit, a cached closure, or a name set."""
    role = row["role"]
    same(row["imports"], direct(), "ordered direct imports")
    same([r["name"] for r in row["roots"]], ROOTS[role], "physical declaration order")
    nodes, origins, kinds, inverse = {}, {}, {}, defaultdict(list)
    for n, m, kind, edges in row["nodes"]:
        require(n not in nodes and len(edges) == len(set(edges)), "duplicate graph node or edge")
        nodes[n], origins[n], kinds[n] = edges, m, kind
        inverse[n]
        for e in edges:
            inverse[e].append(n)
    same(sorted(n for n, m in origins.items() if m == role), sorted(ROOTS[role]), "local graph roots")
    counts = {v["effective"]["module"]: v["constants"] for v in row["parts"]}
    occupied, active = set(), set()
    for m, i, n, kind, disposition in row["origins"]:
        require((m, i) not in occupied and m in counts and 0 <= i < counts[m], "bad import occurrence")
        occupied.add((m, i))
        require(n in nodes and kinds[n] == kind and origins[n] != role, "unknown imported payload")
        if m == origins[n]:
            same(disposition, "imported", "origin selection")
            require(n not in active, "multiple winners")
            active.add(n)
        else:
            same(disposition, "import-duplicate", "missing duplicate")
    same(sorted(active), sorted(nodes.keys() - set(ROOTS[role])), "missing imported occurrence")
    axioms = {n for n in nodes if kinds[n] == "axiom"}
    require(axioms <= set(AXIOMS), "unexpected assumption")
    # Reverse reachability gives the axiom dependencies of every visited node.
    depends = {a: reach(inverse, a) for a in sorted(axioms)}
    visited = set()
    for i, occ in enumerate(row["roots"]):
        n = occ["name"]
        used = reach(nodes, n)
        visited.update(used)
        required, forbidden = POLICY.get(n, ([], []))
        forbidden = forbidden + EXCLUDED
        require(set(required) <= used, "missing required dependency")
        require(not used.intersection(forbidden) and
                not any(x.startswith(tuple(s + "." for s in forbidden)) for x in used),
                "forbidden dependency")
        same([occ["index"], occ["kind"], occ["required"], occ["forbidden"], occ["disposition"]],
             [i, kinds[n], required, forbidden, "checked"], "occurrence and live policy")
        require(kinds[n] in ("theorem", "definition", "opaque"), "ineligible local payload")
        same(sorted(occ["axioms"]), sorted(used & axioms), "root assumptions")
        same(occ["closure"], len(used), "root closure")
        same(sorted(occ["axioms"]), [a for a in depends if n in depends[a]], "reverse closure")
    same(sorted(visited), sorted(nodes), "extra graph vertices")
    return (dict(roots=len(ROOTS[role]), nodes=len(nodes), edges=sum(map(len, nodes.values())),
                 imported=len(active), duplicates=len(occupied) - len(active),
                 axioms=sorted(axioms)), {k: sorted(v) for k, v in depends.items()}, active)
