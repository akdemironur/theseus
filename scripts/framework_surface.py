"""Audit the public Theseus proof scripts, rule providers and support they use."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess

from framework_measure import (ROOT, SECONDS, check, digest, module_file, read, strip_comments,
                               validate_plan)

HERE = Path(__file__).resolve().parents[1]
APP = "Theseus.Applications."
ENGINE = "Theseus.Framework"
PUBLIC = re.compile(r"\bcpp_(?:client|verify|enter|boundary|unwind)\b")
TOKEN = re.compile(r"\bcpp_\w+")
EXTRA = {"implementation", "implementationAt", "caller", "client", "generic", "genericAt",
         "verify", "verified", "automatic", "activated", "checked", "provided"}
# These test the machine rules or source destructors on explicit contexts.
RULE_TESTS = {"Cleanup.lean", "Construction.lean", "Declarations.lean",
              "Union.lean", "Deferred.lean", "PointerMethods.lean", "RestoreInterface.lean"}
HOOK = re.compile(
    r"(?m)^[ \t]*(?:(?:private|local|scoped|noncomputable|public)\s+)*"
    r"(?:@\[[^\]]*\b(?:cpp_\w+|tactic|macro|term_elab|command_elab)\b|attribute\s*\[[^\]]*cpp_"
    r"|(?:instance|initialize|builtin_initialize|syntax|notation|macro|elab|macro_rules|elab_rules|register_label_attr)\b)")
FORBIDDEN = {
    "coordinates": r'["«][^"»\n]*(?:\d+:\d+|\.(?:hpp|cpp|cc|h):\d+)[^"»\n]*["»]',
    "declaration ID": r'"(?:d\d+|0x[\da-fA-F]+)"',
    "block number": (r"\b(?:addr|Addr\.mk|mkAddr)\s*\(?\s*\d+\b|⟨\s*\d+\s*,\s*\d+\s*⟩"
                     r"|\.blocks\[\s*[1-9]\d*\s*\]|\bblock\s*:=\s*\d+\b"),
    "executable syntax": (r"\b(?:Stmt|Expr|Func)\.(?:mk|eval|decl|call|binary|lit|var|block|seq|ret)\b"
                          r"|\.(?:block|seq)\s*\[|\.(?:decl|lit|arrayDecl|fieldInit)\s+⟨"
                          r"|\bbody\s*:=\s*\.\w+|:\s*(?:Stmt|Expr|Func)\s*:=\s*\."
                          r"|(?<!\w)\.(?:ret|eval|call|lit|var|decl)\s+(?!\.unit\b)[.(⟨\x22]"),
    "machine code": (r"\b(?:Instr|CoreLife|outgoing|mem_outgoing|initial_sound|wp_next|wp_walk|"
                     r"explore|traverse)\b|\.(?:exec|endCall|initLocal|initField|evalField|"
                     r"throwValue|endCatch|jump|propagate|barrier|expire|invoke)\b\s*(?:::|[\[\w.(⟨])"
                     r"|\.live\s*\[|\b(?:Step|Segment|To)\.(?:one|next|step|fork)\b"),
}
REVIEW = {
    "physical context": r"\b(?:Memory|Block|HasInt|putInt|Stack|Code|State|bindRef|Segment|mkAddr)\b",
    "constructor or pattern": r"\.(?:call|specialization|binary|unary|cast|lit|block|seq|eval|loop|decl|"
                              r"arrayDecl|branch|handler|attempt|construct|var|initList|ret)\b",
}
PATTERNS = {k: re.compile(v) for k, v in (FORBIDDEN | REVIEW).items()}
IMPORT_PATH = re.compile(r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+"
                         r"(?:all[ \t]+)?(?:[A-Za-z_]\w*\.)+[A-Za-z_]\w*[ \t]*$")
# Name fragments used to construct ABI keys such as "_ZN" are legitimate.
BENCHMARK = re.compile(r'"(?:_Z[NK]*\d[^"]*|[^"]*\.(?:hpp|cpp|cc))"|\bTheseus\.(?:Applications|Trial)\b')
# Procedural application registrations need individual review because their
# quoted names may not occur as constants in the metaprogram's kernel term.
PROCEDURE = re.compile(r"\b(?:initialize|builtin_initialize|macro|elab|macro_rules|elab_rules|"
                       r"register_label_attr|syntax|notation|tactic|command_elab|term_elab)\b")
PROCEDURES = {APP + "CircularMode": [
    'macro "cpp_circular_use " contract:term : tactic =>',
    'elab "cpp_circular " contract:term : tactic => do',
    '@[tactic Theseus.Framework.cppClient] def client : Tactic := fun _ => withMainContext do',
]}


def hook_sites(mod, script):
    lines = script.splitlines()
    sites = sorted({script.count("\n", 0, m.start()) + 1 for m in HOOK.finditer(script)})
    if mod.startswith(APP):
        procedures = [lines[i-1].strip() for i in sites if PROCEDURE.search(lines[i-1])]
        check(procedures == PROCEDURES.get(mod, []), f"review procedure hooks in {mod}: {procedures}")
    return sites


# Only fixtures at these exact paths and digests qualify for mixed review.
# The two newer invocation commands are inventoried alongside the original
# public sites without changing the historical five-token denominator.
FIXTURE_REVIEW = "5a63db62d3a92dd1dc28f04d42a8ee319b1d7b7843605be4297d82a06e109065"
FIXTURE_ROOT = Path("tests/framework")
FIXTURE_ROLES = set("audit comparison contract control diagnostic execution link selection witness".split())
COMMANDS = {"cpp_invoke", "cpp_install"}
# One declaration per mixed file. Lines and columns start at one. The
# final field is the exact forbidden subset in that declaration, including
# entry premises, negative controls and explicit manual implementation work.
FIXTURE_DECLS = {
    "derived/DerivedCombined.lean":
        ("cpp_invoke Consumer", 43, 44, "command", [("cpp_invoke", 43, 1)], {}),
    "finite-open/OpenClient.lean":
        ("theorem caller", 12, 16, "entry premise", [("cpp_client", 16, 3)],
         {"machine code": [13]}),
    "finite-open/OpenClientControls.lean":
        ("example", 17, 26, "control", [("cpp_client", 25, 7)],
         {"executable syntax": [18], "machine code": [18, 20]}),
    "invoke/Combined.lean":
        ("cpp_invoke CombinedAB", 21, 21, "command", [("cpp_invoke", 21, 1)], {}),
    "invoke/ControlsCombined.lean":
        ("theorem rejectWrong", 26, 45, "control",
         [("cpp_client", 36, 78), ("cpp_client", 40, 7), ("cpp_client", 44, 7)], {}),
    "invoke/search/RuleControls.lean":
        ("theorem checked", 12, 31, "control",
         [("cpp_client", 21, 35), ("cpp_client", 22, 31), ("cpp_client", 23, 37),
          ("cpp_client", 24, 35), ("cpp_client", 27, 56), ("cpp_client", 30, 58),
          ("cpp_client", 31, 3)], {}),
    "lifetime/BoundaryLink.lean":
        ("theorem provider", 31, 35, "provider", [("cpp_verify", 34, 70)], {}),
    "plan/JoinOwnerCompare.lean":
        ("theorem normalized", 65, 66, "caller", [("cpp_client", 66, 22)], {}),
    "pure/Certified.lean":
        ("theorem advance", 11, 24, "manual", [("cpp_enter", 15, 3)], {"declaration ID": [18]}),
    "pure/DispatchIntegral.lean":
        ("theorem advance", 11, 26, "manual", [("cpp_enter", 15, 3)], {"declaration ID": [18]}),
    "tree/TreeCaller.lean":
        ("theorem caller", 23, 28, "caller", [("cpp_client", 28, 3)], {}),
    "views/MixedList.lean":
        ("theorem client", 33, 38, "caller", [("cpp_client", 38, 3)], {}),
}


def reviewed_fixtures():
    table = HERE / "verification/SurfaceFixtures.tsv"
    check(table.is_file() and not table.is_symlink() and digest(table) == FIXTURE_REVIEW,
          "review the fixture inventory")
    return parse_fixtures(table.read_text())


def parse_fixtures(data):
    header, *rows = data.splitlines()
    check(header == "path\tsupport\tsha256", "bad fixture inventory")
    items = {}
    for line in rows:
        path, role, expected = line.split("\t")
        p = Path(path)
        check(path not in items and p.is_relative_to(FIXTURE_ROOT) and ".." not in p.parts and
              p.as_posix() == path and p.suffix == ".lean" and role in FIXTURE_ROLES and
              re.fullmatch("[0-9a-f]{64}", expected), f"invalid fixture review {path}")
        items[path] = (role, expected)
    check(all(str(FIXTURE_ROOT / k) in items for k in FIXTURE_DECLS), "unlisted fixture declaration")
    return items


def fixture_sites(script):
    return [(m[0], script.count("\n", 0, m.start()) + 1, m.start() - script.rfind("\n", 0, m.start()))
            for m in TOKEN.finditer(script)]


def fixture_review(path, script, sha, pin, hits, sites):
    role, expected = pin
    check(sha == expected, f"review fixture source {path}")
    check(hits.keys() & FORBIDDEN.keys(), f"retire stale fixture review {path}")
    calls = [s for s in sites if PUBLIC.fullmatch(s[0]) or s[0] in COMMANDS]
    decl = FIXTURE_DECLS.get(str(path.relative_to(FIXTURE_ROOT)))
    if decl is None:
        check(not calls, f"unindexed invocation in support fixture {path}")
        return dict(role=role, support=hits)
    name, a, b, kind, expected_calls, permitted = decl
    check(calls == expected_calls, f"unindexed invocation at {path} {calls}")
    direct = segment(script, path, a, b)
    lines = direct.splitlines()
    after = next((line for line in script.splitlines()[b:] if line.strip()), "end")
    roots = [i for i, line in enumerate(script.splitlines(), 1) if line.startswith(name + " ")]
    check(roots == [a] and all(a <= i <= b for _, i, _ in calls) and
          lines[-1].strip() and all(not line or line[0].isspace() for line in lines[1:]) and
          not after[0].isspace(),
          f"stale fixture declaration {path} {name}")
    # Partition hits from the original scan, retaining their source positions.
    context, support = {}, {}
    for tag, lines in hits.items():
        for i in lines:
            (context if a <= i <= b else support).setdefault(tag, []).append(i)
    check({k: v for k, v in context.items() if k in FORBIDDEN} == permitted,
          f"review declaration {path} {name} {context}")
    return dict(role=role, support=support, declaration=dict(name=name, lines=[a, b],
                kind=kind, calls=calls, context=context))


def audit_fixtures(source):
    pins = reviewed_fixtures()
    fixtures, rules, reviewed, tokens = {}, {}, {}, {}
    for path, script in fixture_scripts():
        key = str(path)
        check(key not in tokens, f"duplicate fixture path {path}")
        source[key] = digest(path)
        hits = scan(script)
        tokens[key] = fixture_sites(script)
        if path.parent == FIXTURE_ROOT and path.name in RULE_TESTS:
            check(not PUBLIC.search(script) and not any(t in COMMANDS for t, _, _ in tokens[key]),
                  f"public invocation in rule fixture {path}")
            rules[key] = hits
            continue
        if key in pins:
            reviewed[key] = fixture_review(path, script, source[key], pins[key], hits, tokens[key])
            if "declaration" not in reviewed[key]:
                continue
        else:
            check(not hits.keys() & FORBIDDEN.keys(), f"{path} requires review {hits}")
        fixtures[key] = PUBLIC.findall(script)
    # Historical source exports predate the mixed fixtures. Never accept an
    # incomplete inventory in the current tree or an export using the reviews.
    if reviewed or Path("verification/SurfaceFixtures.tsv").exists():
        check(reviewed.keys() == pins.keys(), f"missing fixture reviews {sorted(pins.keys() - reviewed.keys())}")
    return fixtures, rules, reviewed, tokens


def fixture_scripts():
    # Include negative invocations. One parser-only control manufactures a
    # shadow primitive after the actual examples in Scoped.lean. Keep
    # reviewing support files even when an invocation moves into a helper.
    retained = reviewed_fixtures()
    for path in sorted(Path("tests/framework").rglob("*.lean")):
        script = strip_comments(path.read_text(), ".lean")
        if TOKEN.search(script) or path.as_posix() in retained or path.as_posix() == "tests/framework/driver/Contract.lean":
            if path.as_posix() == "tests/framework/Scoped.lean":
                script, _, tail = script.partition("def shadowed : Program :=")
                check(not PUBLIC.search(tail) and not COMMANDS.intersection(TOKEN.findall(tail)),
                      "unindexed invocation after shadow-primitive control")
            yield path, script


def scan(text):
    """Locations in the uncommented source, preserving Lean's original line numbers."""
    # In a complete import, .invoke. separates module components. Keep
    # every other diagnostic, including protected names on the same line.
    components = {line.start() + m.start() for line in IMPORT_PATH.finditer(text)
                  for m in re.finditer(r"\.invoke(?=\.)", line[0])}
    hits = defaultdict(list)
    for role, pattern in PATTERNS.items():
        hits[role] = sorted({text.count("\n", 0, m.start()) + 1 for m in pattern.finditer(text)
                             if role != "machine code" or m.start() not in components})
    return {k: v for k, v in hits.items() if v}


def load_graph(path):
    graph, parents, registry = {}, {}, defaultdict(list)
    with path.open() as source:
        for line in source:
            row = json.loads(line)
            if len(row) == 2:
                mod, deps = row
                parents[mod] = [d for d in deps if d.startswith("Theseus.")]
            elif len(row) == 3:
                tag, key, name = row
                check(tag == "registration", f"unknown query result {row}")
                registry[key].append(name)
            else:
                name, mod, kind, a, b, deps = row
                check(name not in graph, f"ambiguous declaration {name}")
                graph[name] = mod, kind, a, b, deps
    check(graph and registry and parents, "incomplete Lean dependency query")
    return graph, parents, {k: sorted(v) for k, v in registry.items()}


def query():
    modules = ["Theseus.Framework"]
    for d in ("Applications", "Framework"):
        for p in sorted(Path("Theseus", d).rglob("*.lean")):
            modules.append(".".join(p.with_suffix("").parts))
    return ask_graph(modules)


def ask_graph(modules, overlay=None):
    imports = "".join(f"import {mod}\n" for mod in modules)
    script = (imports + Path("verification/Ranges.lean").read_text()
              + (HERE / "verification/Surface.lean").read_text())
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "terms.jsonl"
        env = dict(os.environ, LEAN_NUM_THREADS="1", THESEUS_SURFACE_OUTPUT=str(path))
        env.pop("LEAN_PATH", None)
        prefix = ["lake", "env"]
        if overlay:
            paths = subprocess.check_output([*prefix, "printenv", "LEAN_PATH"], text=True, env=env)
            env["LEAN_PATH"] = str(overlay) + os.pathsep + paths.strip()
            prefix = []
        result = subprocess.run([*prefix, "lean", "-j1", "--stdin"], input=script,
                                env=env, timeout=SECONDS, text=True, capture_output=True)
        check(result.returncode == 0, f"build proof modules first: {result.stdout[-800:]}{result.stderr[-500:]}")
        graph, imports, registry = load_graph(path)
    check(set(modules) <= imports.keys(), "incomplete module inventory")
    return graph, imports, registry


def close(graph, names, modules=False):
    todo, seen = list(names), set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name] if modules else graph[name][-1])
    return seen


def segment(text, mod, a, b):
    lines = text.splitlines()
    check(0 < a <= b <= len(lines), f"missing or stale declaration range in {mod} at {a}-{b}")
    return "\n".join(lines[a-1:b])


def roots(plan, policy, graph, parents, text):
    roles, banned = defaultdict(list), set()
    for case in plan["cases"]:
        task = case["id"]
        banned.update([case["target"], case["link"]])
        roles[case["link"]].append(["link", task])
        for attempt in case["attempts"]:
            for key in ("claim", "adapter"):
                if key not in attempt:
                    continue
                proof = attempt[key]
                mod = attempt["module" if key == "claim" else "adapter_module"]
                check(graph[proof][0] == mod, f"wrong module for {proof}")
                bad = set(attempt["exclude"]) & close(graph, [proof])
                check(not bad, f"{proof} depends on excluded {sorted(bad)}")
                bad = set(attempt["barrier"]) & close(parents, [mod], modules=True)
                check(not bad, f"{proof} imports excluded {sorted(bad)}")
                roles[proof].append([attempt["class"] if key == "claim" else key, task])
                if task.endswith(".body") or key == "adapter":
                    banned.add(proof)
    for task, (_, link, caller) in policy["callers"].items():
        roles[link].append(["supplementary link", task])
        roles[caller].append(["supplementary caller", task])
        banned.update([caller, link])
    for name, (mod, kind, a, b, _) in graph.items():
        if mod.startswith(APP) and kind == "theorem" and a:
            check(mod in text, f"theorem in generated module {mod}")
            if name.rsplit(".", 1)[-1] in EXTRA and name not in roles:
                roles[name].append(["additional entry", mod])
            if PUBLIC.search(segment(text[mod], mod, a, b)):
                banned.add(name)
                roles[name].append(["public invocation", mod])
    return roles, banned


def inspect_rule(graph, name, blocked):
    used = close(graph, [name])
    bad = blocked & used
    check(not bad, f"registration {name} depends on forbidden proof {sorted(bad)}")
    return used


def support(graph, details, active):
    result = defaultdict(set)
    for dep in active:
        owner, _, first, last, _ = graph[dep]
        if owner in details and first:
            for tag, lines in details[owner].items():
                if any(first <= line <= last for line in lines):
                    result[tag].add(owner)
    return {k: sorted(v) for k, v in result.items()}


def report(plan, policy, graph, parents, registry):
    text, generated, source, hooks, details, tokens = {}, set(), {}, {}, {}, {}
    for mod in sorted({g[0] for g in graph.values()} | {m for m in parents if m.startswith((APP, ENGINE))}):
        path = module_file(mod)
        raw = path.read_text()
        source[mod] = digest(path)
        script = strip_comments(raw, ".lean")
        if "-- Generated by theseus import" in raw.splitlines()[:5]:
            check(not mod.startswith(ENGINE) and not HOOK.search(script) and not PUBLIC.search(script),
                  f"manual content in generated module {mod}")
            generated.add(mod)
            continue
        text[mod] = script
        if mod.startswith((APP, ENGINE)):
            hooks[mod] = hook_sites(mod, script)
            if mod.startswith(APP):
                for m in TOKEN.finditer(script):
                    tokens.setdefault(m[0], {}).setdefault(mod, []).append(script.count("\n", 0, m.start()) + 1)
            if mod.startswith(ENGINE):
                check(not BENCHMARK.search(text[mod]), f"example identity in shared module {mod}")
                for marker in ("coordinates", "declaration ID"):
                    check(not PATTERNS[marker].search(text[mod]), f"{marker} in shared module {mod}")
        if mod.startswith((APP, "Theseus.Library.", "Theseus.Logic.")):
            if found := scan(text[mod]):
                details[mod] = found
    roles, blocked = roots(plan, policy, graph, parents, text)
    surfaces, observed = {}, defaultdict(set)
    for name, labels in sorted(roles.items()):
        mod, _, a, b, deps = graph[name]
        direct = segment(text[mod], mod, a, b)
        hits = scan(direct)
        check(not hits.keys() & FORBIDDEN.keys(), f"{name} at {mod}:{a} requires review {hits}")
        for m in PUBLIC.finditer(direct):
            observed[mod].add((a + direct.count("\n", 0, m.start()),
                               m.start() - direct.rfind("\n", 0, m.start())))
        active = close(graph, [name])
        surfaces[name] = dict(module=mod, lines=[a, b], uses=labels,
                              context={k: [a+i-1 for i in ls] for k, ls in hits.items()},
                              direct=sorted(set(deps)), closure=len(active),
                              registrations=sorted({n for ns in registry.values() for n in ns} & active),
                              support=support(graph, details, active))
    for mod, script in text.items():
        if not mod.startswith(APP):
            continue
        sites = {(script.count("\n", 0, m.start()) + 1, m.start() - script.rfind("\n", 0, m.start()))
                 for m in PUBLIC.finditer(script)}
        check(sites == observed[mod], f"unindexed invocation at {mod} {sorted(sites - observed[mod])}")
    providers = {}
    for key, names in registry.items():
        for name in names:
            active = inspect_rule(graph, name, blocked)
            owner, _, a, b, _ = graph[name]
            providers[name] = dict(key=key, module=owner, lines=[a, b], closure=len(active),
                                   support=support(graph, details, active),
                                   surfaces=sorted(active & roles.keys()))
    fixtures, rules, reviews, occurrences = audit_fixtures(source)
    return dict(surfaces=surfaces, records=len(roles), declarations=len(graph),
                calls=sum(map(len, observed.values())), generated=sorted(generated), fixtures=fixtures,
                registration_sites={k: v for k, v in hooks.items() if v}, tokens=tokens,
                providers=providers, registry=registry, source=source, details=details, rule_tests=rules,
                fixture_reviews=reviews, fixture_tokens=occurrences)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--fixtures-only", action="store_true", help="inspect test sources without a Lean graph")
    args = parser.parse_args()
    os.chdir(ROOT)
    if args.fixtures_only:
        source = {}
        fixtures, rules, reviews, tokens = audit_fixtures(source)
        result = dict(scope="fixture source", fixtures=fixtures, rule_tests=rules, fixture_reviews=reviews,
                      fixture_tokens=tokens, source=source, inventory=FIXTURE_REVIEW)
        if args.report:
            args.report.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
        print(f"Inspected {len(source)} fixture sources, {len(reviews)} reviews, "
              f"{sum(map(len, fixtures.values()))} public tokens")
        return
    plan = read(Path("verification/measurement-framework.json"))
    check(plan["scope"] == "comparison", "require the full comparison")
    policy = read(Path("verification/cost-policy.json"))
    tasks = validate_plan(plan, read(Path("verification/inventory.json")))
    result = report(plan, policy, *query())
    if args.report:
        args.report.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(f"Checked {len(tasks)} tasks, {len(plan['cases'])} target rows, {result['records']} declarations, "
          f"{result['calls']} public invocations, {len(result['fixtures'])} additional fixture files, "
          f"{sum(map(len, result['registry'].values()))} registrations")


if __name__ == "__main__":
    main()
