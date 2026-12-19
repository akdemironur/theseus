"""Count authored work and run serial, source-linked proof measurements."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import platform
import re
import signal
from statistics import mean, median
import subprocess
import sys
import time
import tokenize

PROJECT = Path(__file__).resolve().parents[1]
INVENTORY = PROJECT / "verification/inventory.json"
LEGACY = PROJECT / "verification/measurement-legacy.json"
# A built source export need not contain this later measurement harness.
ROOT = Path(os.environ.get("THESEUS_PROJECT", PROJECT)).resolve()
SECONDS = 240
HEARTBEATS = 25_000_000
MECHANICAL = {"proof", "adapter", "hint"}
AUTHORED = MECHANICAL | {"spec", "model", "representation", "invariant", "lemma"}
CLASSES = {"legacy", "contract", "specifications", "invariants", "lemmas", "interactive"}
WORD = re.compile(r"\w+|[^\w\s]")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def write(path, obj):
    with path.open("x") as output:
        json.dump(obj, output, indent=2, sort_keys=True)
        print(file=output)


def path(root, rel):
    location = root / rel
    check(not Path(rel).is_absolute() and ".." not in Path(rel).parts
          and Path(rel).as_posix() == rel, f"noncanonical path: {rel}")
    return location


def strip_comments(text, suffix):
    """Preserve newlines and count the payloads of strings and quoted tokens."""
    if suffix == ".py":
        lines = text.splitlines(keepends=True)
        for tok in tokenize.generate_tokens(io.StringIO(text).readline):
            if tok.type == tokenize.COMMENT:
                row, col = tok.start
                lines[row - 1] = lines[row - 1][:col] + "\n"
        return "".join(lines)
    if suffix not in (".lean", ".rs", ".cpp", ".hpp", ".h"):
        return text
    single, start, stop = ("--", "/-", "-/") if suffix == ".lean" else ("//", "/*", "*/")
    # String double-quotes and comment delimiters are the only interesting bytes.
    pattern = re.compile(r'\\.|"|\n|' + "|".join(map(re.escape, (single, start, stop))))
    depth = 0
    quote = line = False
    pos = 0
    pieces = []
    for match in pattern.finditer(text):
        if not line and not depth:
            pieces.append(text[pos:match.start()])
        pos = match.end()
        token = match[0]
        if token == "\n":
            line = False
            pieces.append("\n")
        elif line:
            continue
        elif depth:
            if token == start and suffix in (".lean", ".rs"):
                depth += 1
            elif token == stop:
                depth -= 1
        elif token == single and not quote:
            line = True
        elif token == start and not quote:
            depth = 1
            pieces.append(" ")
        else:
            if token == '"':
                quote = not quote
            pieces.append(token)
    check(depth == 0, "unterminated block comment while counting")
    if not line:
        pieces.append(text[pos:])
    return "".join(pieces)


def comparison(inventory):
    tasks = inventory["tasks"]
    check(len(tasks) == len({t["id"] for t in tasks}), "duplicate task")
    return {t["id"]: t for t in tasks if t["corpus"] == "comparison"}


def distribution(values):
    return {"n": len(values), "min": min(values), "median": median(values),
            "mean": mean(values), "max": max(values)}


def effort(inventory, root, overlay=None):
    """Union selected lines before counting, including across dependency diamonds."""
    tasks = comparison(inventory)
    check(tasks, "empty comparison")
    costs = {key: task["cost"] for key, task in tasks.items()}
    if overlay is not None:
        costs = overlay["costs"]
        check(costs.keys() == tasks.keys(), "replacement denominator changed")
    table = inventory if overlay is None else overlay

    @lru_cache(None)
    def counts(rel):
        file = path(root, rel)
        check(digest(file) == table["files"][rel], f"stale cost input {rel}")
        text = file.read_text()
        clean = strip_comments(text, file.suffix)
        return [len(WORD.findall(line)) for line in clean.split("\n")][:len(text.splitlines())]

    categories = {}

    def expand(entries, shared=False):
        result = set()
        for entry in entries:
            rel, cat = entry["path"], entry["category"]
            allowed = {"shared"} if shared else AUTHORED | {"generated"}
            check(cat in allowed, f"invalid cost category {cat} for {rel}")
            values = counts(rel)
            a, b = entry.get("lines", [1, len(values)])
            check(1 <= a <= b <= len(values), f"bad range {a}..{b} in {rel}")
            for i in range(a - 1, b):
                line = (rel, i)
                check(categories.setdefault(line, cat) == cat,
                      f"conflicting charges {rel}:{i + 1} ({categories[line]} vs {cat})")
                result.add(line)
        return result

    def subtotal(selected):
        result = defaultdict(lambda: {"lines": 0, "tokens": 0})
        for rel, i in selected:
            cat = categories[rel, i]
            for label in (cat, "mechanical" if cat in MECHANICAL else None,
                          "authored" if cat in AUTHORED else None):
                if label:
                    result[label]["lines"] += 1
                    result[label]["tokens"] += counts(rel)[i]
        return dict(result)

    by_task = {key: expand(costs[key]) for key in tasks}
    check(all(by_task.values()), "missing task charges")
    shared = expand(table["shared"], shared=True)
    frequency = Counter(line for selected in by_task.values() for line in selected)
    groups = defaultdict(set)
    for key, task in tasks.items():
        for group in ("family", "capability"):
            groups[group, task["kind"], task[group]].update(by_task[key])
    summaries = {}
    for (group, kind, name), selected in sorted(groups.items()):
        summaries.setdefault(group, {}).setdefault(kind, {})[name] = subtotal(selected)
    task_totals = {key: subtotal(value) for key, value in by_task.items()}
    stats = {}
    for kind in summaries["family"]:
        rows = [v for k, v in task_totals.items() if tasks[k]["kind"] == kind]
        stats[kind] = {field: distribution([row.get(field, {}).get("tokens", 0) for row in rows])
                       for field in ("mechanical", "authored")}
    return {
        "baseline": inventory["baseline"],
        "combined": subtotal(frequency),
        "infrastructure": subtotal(shared),
        "tasks": task_totals,
        "per_task_tokens": stats,
        "exclusive": {key: subtotal(line for line in value if frequency[line] == 1)
                      for key, value in by_task.items()},
        **summaries,
    }


def reductions(before, after):
    """Matched costs only. This is never evidence of a completed proof."""
    def one(old, new):
        result = {}
        for label in ("mechanical", "authored"):
            b = old.get(label, {}).get("tokens", 0)
            n = new.get(label, {}).get("tokens", 0)
            result[label] = {"before": b, "after": n, "reduction": (b - n) / b if b else None}
        return result

    tasks = {key: one(old, after["tasks"][key]) for key, old in before["tasks"].items()}
    families = {}
    for kind, table in before["family"].items():
        rows = {name: one(old, after["family"][kind][name]) for name, old in table.items()}
        medians = {}
        for label in ("mechanical", "authored"):
            values = [r[label]["reduction"] for r in rows.values()
                      if r[label]["reduction"] is not None]
            medians[label] = median(values) if values else None
        families[kind] = {"rows": rows, "median": medians}
    return {"tasks": tasks, "family": families}


def module_file(name):
    check(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", name), f"bad module {name}")
    return Path(*name.split(".")).with_suffix(".lean")


def explicit_invocation(text, name, kind):
    """Conservative surface test. Require one theorem in a dedicated module."""
    tactic = "cpp_client" if kind == "client" else "cpp_verify"
    script = strip_comments(text, ".lean").strip()
    start = re.search(r"^theorem\s+([\w.']+)\b", script, re.M)
    if not start or not ("." + name).endswith("." + start[1]):
        return False
    preamble = script[:start.start()]
    if any(line.strip() and not re.fullmatch(r"(?:import|namespace|open) [\w. ]+", line.strip())
           for line in preamble.splitlines()):
        return False
    statement, sep, proof = script[start.end():].partition(":=")
    if not sep or re.search(r"\b(theorem|axiom|def|by|where|sorry|admit)\b", statement):
        return False
    tail = r"(?:\s+using\s+(\w+))?" if kind == "body" else ""
    match = re.fullmatch(r"\s*by\s+" + tactic + tail + r"(?:\s+end(?:[ \t]+[\w.]+)?)*\s*", proof)
    if match and kind == "body" and match[1]:
        binder = r"\(\s*" + match[1] + r"\s*:\s*(?:Theseus\.)?Header\.Linked\s"
        return bool(re.search(binder, statement))
    return bool(match)


def link_sources(case, task, inventory):
    """Some launch body proofs are open over the header alone."""
    if "link_task" not in case:
        return task["sources"]
    link = next((t for t in inventory["tasks"] if t["id"] == case["link_task"]), None)
    check(link and link["kind"] == "link" and set(task["sources"]) <= set(link["sources"]),
          "unrelated link task")
    if not case.get("link_fixture") and not launch_fixture(case):
        check(case.get("launch_link", case["link"]) in link["theorems"], "wrong link for task")
    return link["sources"]


def launch_fixture(case):
    """An old measurement-only link lives beside the meter, outside the snapshot."""
    if "launch_link" in case:
        for original in read(LEGACY)["cases"]:
            if (original["id"], original["target"]) == (case["id"], case["target"]):
                return original.get("link_fixture")


def extracted(rel, plan, inventory, files):
    """Allow only pinned, byte-identical declaration moves and import changes."""
    entry = plan.get("extractions", {}).get(rel)
    check(entry and files[rel] == entry["sha256"], f"changed legacy input: {rel}")
    check("THESEUS_BASELINE" in os.environ, "set THESEUS_BASELINE to the frozen source export")
    original = path(Path(os.environ["THESEUS_BASELINE"]), rel)
    check(digest(original) == inventory["files"][rel], f"wrong launch source: {rel}")
    before = original.read_text().splitlines()
    removed = set()
    for move in entry["moves"]:
        dst = move["to"]
        a, b = move["lines"]
        lines = set(range(a - 1, b))
        check(1 <= a <= b <= len(before) and not removed & lines, f"invalid move from {rel}")
        removed.update(lines)
        to = path(ROOT, dst)
        files[dst] = digest(to)
        check(dst != rel and files[dst] == move["sha256"], f"changed destination: {dst}")
        chunk = "\n".join(before[a - 1:b]) + "\n"
        check(chunk.strip() and "\n" + chunk in "\n" + to.read_text(), f"missing move into {dst}")

    def body(lines):
        return [line for line in lines if line.strip() and not re.fullmatch(r"import [\w.]+", line)]

    check(body(line for i, line in enumerate(before) if i not in removed) ==
          body(path(ROOT, rel).read_text().splitlines()), f"edited predecessor: {rel}")


def migration(case, attempt, plan, tasks):
    """Keep the same frozen recipe and dependencies of every retained role."""
    catalog = read(LEGACY)["cases"]
    legacy = next(c for c in catalog
                  if (c["id"], c["target"]) == (case["id"], case["target"]))
    original = legacy["attempts"][0]
    for field in ("eligible", "shape", "imports", "program", "link_task"):
        check(case.get(field) == legacy[field], f"changed launch {field}")
    check(case.get("launch_link") == legacy["link"]
          and case.get("launch_module") == legacy["link_module"]
          and case["link"] != case["launch_link"], "wrong launch link")
    for field in ("exclude", "barrier"):
        check(set(original[field]) <= set(attempt[field]), f"lost launch {field}")
    if "adapter" in attempt:
        check(attempt.get("adapter_module") and attempt["adapter"] != attempt["claim"]
              and attempt["adapter_module"] not in (attempt["module"], case["link_module"]),
              "adapter needs a separate open module")
    else:
        check("adapter_module" not in attempt, "missing adapter theorem")
    # A link can retain its original caller or use an audited replacement.
    # A replaced implementation must disappear even when measuring a caller.
    replacements = {c["target"]: c["attempts"][0].get("adapter", c["attempts"][0]["claim"])
                    for c in plan["cases"] if c.get("launch_link") == case["launch_link"]}
    # A client of the same header may have a different final executable.
    # Only the exact implementation named by this caller's frozen recipe
    # can cross that boundary. Recheck the old module ban at this link too.
    if tasks[case["id"]]["kind"] == "client":
        for other in plan["cases"]:
            old = other["target"]
            task = tasks[other["id"]]
            if (old not in legacy["requires"] or task["kind"] != "body"
                    or "launch_link" not in other or other["launch_link"] == case["launch_link"]):
                continue
            check(task["family"] == tasks[case["id"]]["family"] and old in task["theorems"],
                  f"unrelated implementation {old}")
            previous = next(row for row in catalog if (row["id"], row["target"]) == (other["id"], old))
            chosen = {a.get("adapter", a["claim"]) for a in other["attempts"]}
            check(len(chosen) == 1 and old not in chosen and chosen <= set(case["requires"]),
                  f"inconsistent replacement for {old}")
            check(old in case["link_exclude"] and old not in case["requires"]
                  and previous["attempts"][0]["module"] in case["link_barrier"],
                  f"missing previous implementation ban for {old}")
            replacements[old] = next(iter(chosen))
    # A header certificate can be trapped inside a forbidden predecessor.
    # Require the same checked type on a fresh certificate, never the old proof.
    for old, new in case.get("certificates", {}).items():
        check(old in legacy["requires"] and old in case["link_exclude"]
              and new in case["requires"] and old not in case["requires"]
              and old not in replacements, "invalid header certificate")
        replacements[old] = new
    # A non-comparison caller may itself import the retired method.
    # Allow an independently verified theorem at the identical open type,
    # only from a recorded same-family client outside the scored tasks.
    for old, data in case.get("support_clients", {}).items():
        source = next((t for t in read(INVENTORY)["tasks"] if t["id"] == data["id"]), None)
        check(source and source["kind"] == "client" and source["id"] not in tasks
              and source["family"] == tasks[case["id"]]["family"]
              and tasks[case["id"]]["kind"] == "body" and old in source["theorems"]
              and old in legacy["requires"] and old not in replacements,
              "unrelated support client")
        for rel in source["modules"]:
            check(".".join(Path(rel).with_suffix("").parts) in case["link_barrier"],
                  "missing support caller barrier")
        check(data["claim"] in case["requires"] and old in case["link_exclude"]
              and old not in case["requires"], "missing support caller ban")
        replacements[old] = data["claim"]
    for name in legacy["requires"]:
        check(name in case["requires"] or replacements.get(name) in case["requires"],
              f"missing launch dependency {name}")
    check(case["launch_module"] in case.get("link_barrier", [])
          and case["launch_link"] in case.get("link_exclude", []), "missing old link ban")
    check(set(tasks[case["id"]]["theorems"]) <= set(case["link_exclude"]),
          "missing old theorem ban")
    for other in plan["cases"]:
        if (other.get("launch_link") == case["launch_link"]
                and tasks[other["id"]]["kind"] == "body"):
            check(other["target"] in case["link_exclude"]
                  and other["target"] not in case["requires"], "missing old body ban")


def validate_plan(plan, inventory):
    tasks = comparison(inventory)
    ids = [(c["id"], c["target"]) for c in plan["cases"]]
    check(ids and len(set(ids)) == len(ids), "empty or duplicate case")
    check(plan["scope"] in ("pilot", "comparison"), "unknown scope")
    expected = {(task["id"], name) for task in tasks.values() for name in task["theorems"]}
    if plan["scope"] == "comparison":
        check(set(ids) == expected, "changed comparison denominator")
    check(set(ids) <= expected, "unknown target")
    eligible = {}
    for case in plan["cases"]:
        task = tasks[case["id"]]
        if plan["scope"] == "comparison":
            check(case["eligible"] and case["shape"] == task["shape"],
                  "changed comparison eligibility or source shape")
        check(eligible.setdefault(case["id"], case["eligible"]) == case["eligible"],
              "changed bundle eligibility")
        check(type(case["eligible"]) is bool and case["shape"] and case["structure"]
              and case["attempts"] and case["requires"], f"incomplete trial {case['id']}")
        check([i["name"] for i in case["imports"]].count(case["program"]) == 1, "unbound program")
        sources = link_sources(case, task, inventory)
        imported = set()
        for entry in case["imports"]:
            check(entry["source"] in sources and "--write" not in entry["flags"],
                  "import not frozen or not read-only")
            imported.add(entry["source"])
            for flag, arg in zip(entry["flags"], entry["flags"][1:]):
                if flag in ("--link", "--instantiate"):
                    check(arg in sources, "unfrozen import dependency")
                    imported.add(arg)
        check(set(task["sources"]) <= imported, "missing frozen source")
        for i, attempt in enumerate(case["attempts"]):
            mode = attempt["class"]
            check(mode in CLASSES and attempt["barrier"] and attempt["rules"]
                  and attempt["exclude"] and isinstance(attempt["hints"], list),
                  "missing classification or dependency policy")
            if mode == "legacy":
                check(attempt["claim"] == case["target"] and "adapter" not in attempt
                      and "launch_link" not in case,
                      "wrong legacy theorem")
            else:
                for rel in task["modules"]:
                    module = ".".join(Path(rel).with_suffix("").parts)
                    check(module in attempt["barrier"], f"missing predecessor barrier: {module}")
                migration(case, attempt, plan, tasks)
            if mode in {"contract", "specifications"}:
                check((mode == "contract") == (task["kind"] == "client")
                      and not attempt["hints"] and not i, "invalid automatic input")
            if mode in {"invariants", "lemmas"}:
                check(attempt["hints"], "missing declared annotation")
            if mode not in {"legacy", "interactive"}:
                proof = ROOT / module_file(attempt["module"])
                check(explicit_invocation(proof.read_text(), attempt["claim"], task["kind"]),
                      f"not a common invocation: {proof}")
    return tasks


def pilot_effort(plan, inventory, baseline_root):
    """Report only complete selected bundles without changing the full denominator."""
    tasks = validate_plan(plan, inventory)
    check(plan["scope"] == "pilot", "expected a pilot plan")
    ids = {c["id"] for c in plan["cases"]}
    targets = {(c["id"], c["target"]) for c in plan["cases"]}
    check(targets == {(k, name) for k in ids for name in tasks[k]["theorems"]},
          "incomplete pilot bundle")
    selected = dict(inventory, tasks=[t for k, t in tasks.items() if k in ids])
    charges = plan["charges"]
    for case in plan["cases"]:
        costs = charges["costs"][case["id"]]
        for a in case["attempts"]:
            for mod in [a["module"]] + ([a["adapter_module"]] if "adapter" in a else []):
                check(any(c["path"] == str(module_file(mod)) and c["category"] in MECHANICAL
                          for c in costs), f"uncharged module: {mod}")
                check(str(module_file(mod)) in charges["files"], f"unfrozen proof: {mod}")
        for entry in tasks[case["id"]]["cost"]:
            if entry["category"] in ("spec", "generated"):
                check(entry in costs, f"missing launch charge: {entry['path']}")
    check(not charges["files"].keys() & inventory["files"].keys(),
          "cannot replace a frozen input in pilot charges")
    overlay = dict(charges, files={**inventory["files"], **charges["files"]},
                   shared=inventory["shared"] + charges["shared"])
    before = effort(selected, baseline_root)
    after = effort(selected, ROOT, overlay)
    return {"scope": "pilot", "selected_tasks": len(ids), "selected_targets": len(targets),
            "comparison_tasks": len(tasks),
            "comparison_targets": sum(len(t["theorems"]) for t in tasks.values()),
            "before": before, "after": after, "matched": reductions(before, after)}


def audit_source(case, attempt, task):
    """Use the same traversal as the public audit, generated after open elaboration."""
    text = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = text[text.index("private def dependencies"):text.index("/-- A public tactic")]

    def names(items):
        for item in items:
            check(re.fullmatch(r"[\w.']+", item), f"bad declaration {item}")
        return "[" + ", ".join("`" + item for item in items) + "]"

    mod, link_mod = attempt["module"], case["link_module"]
    claim, link = attempt["claim"], case["link"]
    programs = [(i["name"], i["module"]) for i in case["imports"]]
    declarations = ", ".join(f"(`{name}, `{module})" for name, module in programs)
    replacement = attempt.get("adapter", claim)
    links = names(dict.fromkeys([claim, replacement, *(name for name, _ in programs),
                                *case["requires"]]))
    banned = list(attempt["exclude"])
    old = []
    predecessors = ""
    adapter_check = ""
    link_check = ""
    extra = ""
    barrier = [mod]
    helper_policy = "[]"
    link_barrier = ""
    if attempt["class"] != "legacy":
        old = case["link_exclude"]
        banned.extend(task["theorems"])
        predecessors = "".join("import " + ".".join(Path(file).with_suffix("").parts) + "\n"
                               for file in task["modules"])
        predecessors += f'import {case["launch_module"]}\n'
        link_check = f'example : type_of% (@{case["launch_link"]}) := @{link}\n'
        link_barrier = f'  importBarrier [`{link_mod}] {names(case["link_barrier"])}\n'
        for original, new in case.get("certificates", {}).items():
            names([original, new])
            library, = (e["name"] for e in case["imports"] if "--library" in e["flags"])
            link_check += f"example : type_of% (@{original}) := @{new}\n"
            link_check += f"example : Theseus.Header.Linked {library} {case['program']} := @{new}\n"
        for original, data in case.get("support_clients", {}).items():
            name = data["claim"]
            names([original, name])
            link_check += f"example : type_of% (@{original}) := @{name}\n"
        # Other declarations in a link file may prove adequacy. The link
        # itself still cannot consume adequacy, reachability or a witness.
        helper_policy = (f'(if mod == `{link_mod} then {names(old)} '
                         f'else {names(banned)} ++ bounded)')
        if "adapter" in attempt:
            barrier.append(attempt["adapter_module"])
            extra = f', (`{replacement}, `{attempt["adapter_module"]})'
            roots = names([attempt["adapter"]])
            adapter_check = (f'  audit "adapter" {roots} ({names(banned)} ++ bounded) [`{claim}]\n')
    imports = ""
    equalities = ""
    for i, entry in enumerate(case["imports"]):
        if entry.get("compare_native"):
            imports += f"import Native{i}\n"
            equalities += f"example : Native{i}.program = {entry['name']} := rfl\n"
    return f"""import {mod}
import {link_mod}
{imports}{predecessors}import Lean
open Lean
{traversal}

{equalities}{link_check}example : type_of% (@{case["target"]}) := @{replacement}

set_option maxHeartbeats {HEARTBEATS}
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (program, mod) in [{declarations}] do
    let some src := env.getModuleIdxFor? program | throwError "missing translation"
    unless env.header.moduleNames[src.toNat]! == mod do throwError "wrong translation module"
  let bounded := [`Theseus.run, `Theseus.explore, `Theseus.traverse, `Theseus.Steps,
    `Theseus.OutcomeOf, `Theseus.Reaches, `Theseus.Logic.adequacy,
    `Theseus.CoreLife.Accepted, `Theseus.CoreLife.ground, `Theseus.Library.Concurrent.Scheduler]
  for (root, mod) in [(`{claim}, `{mod}), (`{link}, `{link_mod}){extra}] do
    let some idx := env.getModuleIdxFor? root | throwError "missing trial theorem"
    unless env.header.moduleNames[idx.toNat]! == mod do throwError "wrong trial module"
    let some (.thmInfo _) := env.checked.get.find? root | throwError "expected theorem"
    let helpers := env.header.moduleData[idx.toNat]!.constants.toList.map (·.name)
    audit "all helpers" helpers {helper_policy} []
  importBarrier {names(barrier)} {names(attempt["barrier"])}
{link_barrier}  audit "open" [`{claim}] ({names(banned)} ++ bounded) {names(attempt["rules"])}
{adapter_check}  audit "link" [`{link}] ({names(old)} ++ bounded) {links}
  IO.println "checked {claim} => {link} @ {case['program']}"
"""


def build_overlay(folder, modules):
    """Lean resolves a module root as a unit. Shadow only fresh trial .oleans."""
    outputs = {module_file(mod).with_suffix(".olean") for mod in modules}
    for target in outputs:
        (folder / target).parent.mkdir(parents=True, exist_ok=True)
    for parent in {p for file in outputs for p in file.parents if p.parts}:
        ambient = ROOT / ".lake/build/lib/lean" / parent
        if ambient.is_dir():
            for item in ambient.iterdir():
                rel = parent / item.name
                if rel not in outputs and not (folder / rel).exists():
                    (folder / rel).symlink_to(item)


def commands(case, attempt):
    """Identical recipes on both sides. Rebuild each measured artifact afresh."""
    for i, entry in enumerate(case["imports"]):
        module = module_file(entry["module"])
        name = entry["name"]
        if entry.get("compare_native"):
            module, name = f"{{out}}/Native{i}.lean", f"Native{i}.program"
        cmd = ["{cli}", "import", entry["source"], str(module), "--name", name, *entry["flags"]]
        if entry.get("compare_native"):
            yield f"native-{i}", [*cmd, "--write"], f"Native{i}.lean"
        yield f"freshness-{i}", cmd, None
        if entry.get("compare_native"):
            yield f"equality-input-{i}", ["lean", "-j1", "-R", "{out}", "-o",
                                          f"{{out}}/Native{i}.olean", module], f"Native{i}.olean"
    modules = [(f"translation-{i}", entry["module"]) for i, entry in enumerate(case["imports"])]
    modules.append(("proof", attempt["module"]))
    if "adapter" in attempt:
        modules.append(("adapter", attempt["adapter_module"]))
    if case["link_module"] != attempt["module"]:
        modules.append(("link", case["link_module"]))
    for stage, mod in modules:
        file = module_file(mod)
        fixture = stage == "link" and case.get("link_fixture")
        opts = ["--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
                "-Dtrace.profiler.threshold=100000",
                f"-Dtrace.profiler.output={{out}}/{stage}.json"] if stage in ("proof", "adapter", "link") else []
        if attempt["class"] != "legacy":
            opts.append(f"-DmaxHeartbeats={HEARTBEATS}")
            source = (PROJECT if fixture else ROOT) / file
            check("maxHeartbeats" not in source.read_text(), f"overridden budget {file}")
        output = str(file.with_suffix(".olean"))
        if fixture:
            opts.extend(["-R", "{meter}"])
            file = Path("{meter}") / file
        yield stage, ["lean", "-j1", *opts, "-o", "{out}/" + output, str(file)], output
    if launch_fixture(case):
        file = module_file(case["launch_module"])
        output = str(file.with_suffix(".olean"))
        yield "launch-fixture", ["lean", "-j1", "-R", "{meter}", "-o", "{out}/" + output,
                                 "{meter}/" + str(file)], output
    yield "audit", ["lean", "-j1", "-R", "{out}", "-o", "{out}/Trial.olean",
                    "{out}/Trial.lean"], "Trial.olean"


def profile(text):
    # Lean's cumulative profile is rounded and reports self times, not wall times.
    times = {}
    for name, value, unit in re.findall(r"^\t(.*?) ([\d.e+-]+)(ms|s)$", text, re.M):
        times[name] = float(value) * (0.001 if unit == "ms" else 1)
    return {"self_seconds": times}


def machine(cli):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    versions = {}
    for name in ("lean", "lake", os.environ.get("CLANGXX", "clang++-22")):
        versions[name] = subprocess.check_output([name, "--version"], text=True,
                                                 cwd=ROOT, env=env).splitlines()[0]
    cpu = next((s.split(":")[-1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                if s.startswith("model name")), platform.machine())
    return {"cli": str(cli), "cli_sha256": digest(cli), "tools": versions,
            "platform": platform.platform(), "cpu": cpu, "cpus": os.cpu_count(),
            "python": platform.python_version(), "threads": 1, "stage_timeout_s": SECONDS,
            "memory_bytes": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"),
            "pins": digest(ROOT / "lake-manifest.json")}


def execute(folder, stage, command, artifact, env, cli):
    log = folder / (stage + ".log")
    memory = folder / (stage + ".rss")
    args = [item.format(out=folder, cli=cli, meter=PROJECT) for item in command]
    start = time.monotonic()
    timed_out = False
    with log.open("xb") as stream:
        proc = subprocess.Popen(["/usr/bin/time", "-f", "%M", "-o", memory, *args],
                                cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                start_new_session=True)
        try:
            proc.wait(timeout=SECONDS)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
    rss = memory.read_text().splitlines() if memory.exists() else []
    row = {"stage": stage, "command": command, "returncode": proc.returncode,
           "wall_s": time.monotonic() - start, "timeout": timed_out, "log": digest(log),
           "peak_kib": int(rss[-1]) if rss and rss[-1].isdigit() else None}
    if artifact and proc.returncode == 0:
        row.update(artifact=digest(folder / artifact), bytes=(folder / artifact).stat().st_size)
    if stage in ("proof", "adapter", "link"):
        row.update(profile(log.read_text(errors="replace")))
        trace = folder / (stage + ".json")
        if trace.exists():
            row["heartbeat_profile"] = digest(trace)
    return row


def classify(stage, text):
    if stage["timeout"] or "maximum number of heartbeats" in text:
        return "timeout"
    name = stage["stage"]
    if name == "audit":
        return "failed audit"
    if name.startswith("freshness-") and "unsupported" in text.lower():
        return "unsupported translation"
    if name == "proof":
        for fragment, reason in (("unsupported construct", "unsupported semantic construct"),
                                 ("missing contract", "missing contract"),
                                 ("unmet precondition", "unmet precondition"),
                                 ("unsolved goals", "unresolved obligation")):
            if fragment in text.lower():
                return reason
    if name == "link":
        return "failed link"
    return "unclassified failure" if "error:" in text else "infrastructure failure"


def checked(folder, case, attempt, task):
    check((folder / "Trial.lean").read_text() == audit_source(case, attempt, task),
          f"changed dependency audit in {folder}")
    stages = read(folder / "stages.json")
    recipe = list(commands(case, attempt))
    check(0 < len(stages) <= len(recipe), "missing or extra stages")
    for i, row in enumerate(stages):
        stage, cmd, output = recipe[i]
        log = folder / (stage + ".log")
        check((stage, cmd) == (row["stage"], row["command"]) and digest(log) == row["log"]
              and row["wall_s"] > 0, f"changed evidence: {folder}/{stage}")
        text = log.read_text(errors="replace")
        if row["returncode"] or row["timeout"]:
            check(i + 1 == len(stages), "continued after failed stage")
            return classify(row, text), stage, stages
        if output:
            file = folder / output
            check(not file.is_symlink() and file.stat().st_size == row["bytes"] > 0
                  and digest(file) == row["artifact"], f"invalid artifact: {file}")
        if stage.startswith("freshness-"):
            filename = cmd[3].format(out=folder)
            check(text.strip() == f"Checked {cmd[2]} as {cmd[5]} in {filename}", "wrong translation")
        if stage in ("proof", "adapter", "link"):
            check(row["self_seconds"] == profile(text)["self_seconds"]
                  and digest(folder / (stage + ".json")) == row["heartbeat_profile"],
                  f"missing profile: {stage}")
        if stage == "audit":
            marker = f"checked {attempt['claim']} => {case['link']} @ {case['program']}"
            check(marker in text.splitlines(), "missing checked link")
    check(len(stages) == len(recipe), "incomplete proof or missing audit")
    return "complete proof", None, stages


def summary(rows, scope):
    first = [row for row in rows if row["attempt"] == 0 and row["pass"] == "fresh"]
    result = {"scope": scope, "rows": rows}
    for subset, batch in (("all", first), ("eligible", [r for r in first if r["eligible"]])):
        attempted = {r["id"] for r in batch}
        retries = [r for r in rows if r["id"] in attempted and r["pass"] == "fresh" and r["attempt"]]
        unresolved = {(r["id"], r["target"]) for r in batch if r["failure"]}
        repaired = {(r["id"], r["target"]) for r in retries if not r["failure"]}
        failed = {r["id"] for r in batch if r["failure"]}
        manual = {r["id"] for r in batch if not r["automatic"]}
        result[subset] = {
            "tasks": len(attempted), "targets": len(batch),
            "source_sets": len({r["sources"] for r in batch}),
            "shapes": len({(r["family"], r["shape"]) for r in batch}),
            "first": dict(Counter(r["outcome"] for r in batch)),
            "retries": dict(Counter(r["outcome"] for r in retries)),
            "assisted_completions": len(unresolved & repaired),
            "classes": dict(Counter(r["class"] for r in batch)),
            "structures": dict(Counter(r["structure"] for r in batch)),
            "completed_tasks": len(attempted - failed),
            "automatic_tasks": len(attempted - manual),
        }
        if any("common_invocation" in row for row in batch):
            result[subset]["common_invocations_closed"] = sum(
                bool(r.get("common_invocation")) for r in batch)
            result[subset]["completed_with_adapter"] = sum(
                bool(r.get("adapter")) and not r["failure"] for r in batch)
    for label in ("fresh", "repeat"):
        values = [r for r in rows if r["pass"] == label]
        result[label] = {}
        for field in ("wall_s", "peak_kib"):
            available = [r[field] for r in values if r[field] is not None]
            if available:
                result[label][field] = distribution(available)
    return result


def measure(plan, inventory, destination, execute_trials):
    tasks = validate_plan(plan, inventory)
    cli = Path(os.environ.get("THESEUS", ROOT / ".lake/build/bin/theseus")).resolve()
    files = {}
    if "charges" in plan:
        pilot_effort(plan, inventory, ROOT)
        for rel, wanted in plan["charges"]["files"].items():
            files[rel] = digest(path(ROOT, rel))
            check(files[rel] == wanted, f"changed measured file: {rel}")
    for case in plan["cases"]:
        task = tasks[case["id"]]
        for name in link_sources(case, task, inventory) + task["modules"]:
            files[name] = digest(path(ROOT, name))
            if files[name] != inventory["files"][name]:
                check(name in task["modules"] and "launch_link" in case, f"changed source: {name}")
                extracted(name, plan, inventory, files)
        mods = [i["module"] for i in case["imports"]] + [case["link_module"]]
        mods.extend(attempt["module"] for attempt in case["attempts"])
        mods.extend(a["adapter_module"] for a in case["attempts"] if "adapter" in a)
        if "launch_module" in case:
            mods.append(case["launch_module"])
        for mod in mods:
            rel = str(module_file(mod))
            if mod == case["link_module"] and case.get("link_fixture"):
                files[rel] = digest(PROJECT / rel)
                check(files[rel] == case["link_fixture"], f"changed link fixture: {rel}")
                continue
            if mod == case.get("launch_module") and launch_fixture(case):
                files[rel] = digest(PROJECT / rel)
                check(files[rel] == launch_fixture(case), f"changed old fixture: {rel}")
                continue
            files[rel] = digest(ROOT / rel)
            if (all(a["class"] == "legacy" for a in case["attempts"])
                    or mod in [i["module"] for i in case["imports"]]):
                check(files[rel] == inventory["files"][rel], f"changed legacy input: {rel}")
            elif mod == case.get("launch_module") and files[rel] != inventory["files"][rel]:
                extracted(rel, plan, inventory, files)
        # Check all module budgets before starting even the first native import.
        for attempt in case["attempts"]:
            list(commands(case, attempt))
    # Some moved helpers occur only below the measured modules.
    for rel in plan.get("extractions", {}):
        files[rel] = digest(path(ROOT, rel))
        extracted(rel, plan, inventory, files)
    # Bind measurements to the whole proof implementation, including
    # shared tactics and private helpers erased from the elaborated term.
    for source in [ROOT / "Theseus.lean", *(ROOT / "Theseus").rglob("*.lean")]:
        files[str(source.relative_to(ROOT))] = digest(source)
    inputs = {"plan": plan, "files": files, "inventory": digest(INVENTORY),
              "harness": digest(Path(__file__)), "baseline": inventory["baseline"]}
    if execute_trials:
        destination.mkdir()
        write(destination / "inputs.json", inputs)
        write(destination / "machine.json", machine(cli))
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env.pop("LEAN_PATH", None)
        ambient = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                          env=env, cwd=ROOT, text=True).strip()
    else:
        check(read(destination / "inputs.json") == inputs, "stale trial inputs")
        info = read(destination / "machine.json")
        check(info["pins"] == digest(ROOT / "lake-manifest.json")
              and info["cli_sha256"] == digest(cli), "changed toolchain pins or CLI")
        check(info["stage_timeout_s"] == SECONDS and info["threads"] == 1, "changed budget")
    rows = []
    for i, case in enumerate(plan["cases"]):
        task = tasks[case["id"]]
        for j, attempt in enumerate(case["attempts"]):
            for label in ("fresh", "repeat"):
                folder = destination / f"{i:03d}-{j}-{label}"
                if execute_trials:
                    folder.mkdir()
                    modules = [entry["module"] for entry in case["imports"]]
                    if "adapter" in attempt:
                        modules.append(attempt["adapter_module"])
                    if launch_fixture(case):
                        modules.append(case["launch_module"])
                    build_overlay(folder, [*modules, attempt["module"], case["link_module"]])
                    (folder / "Trial.lean").write_text(audit_source(case, attempt, task))
                    stages = []
                    env["LEAN_PATH"] = f"{folder}:{ambient}"
                    for stage, command, artifact in commands(case, attempt):
                        stages.append(execute(folder, stage, command, artifact, env, cli))
                        if stages[-1]["returncode"] or stages[-1]["timeout"]:
                            break
                    write(folder / "stages.json", stages)
                outcome, failure, stages = checked(folder, case, attempt, task)
                common = (not j and outcome == "complete proof" and
                          attempt["class"] in {"contract", "specifications"})
                row = {key: task[key] for key in ("id", "kind", "capability", "family")}
                row.update({key: case[key] for key in ("target", "eligible", "shape", "structure")})
                row.update({"sources": ",".join(files[name] for name in task["sources"]),
                            "attempt": j, "pass": label, "class": attempt["class"],
                            "automatic": common and "adapter" not in attempt,
                            "outcome": outcome, "failure": failure,
                            "wall_s": sum(stage["wall_s"] for stage in stages),
                            "peak_kib": max((s["peak_kib"] for s in stages if s["peak_kib"]),
                                            default=None)})
                if attempt["class"] != "legacy":
                    row.update(claim=attempt["claim"], common_invocation=common,
                               proof_sha256=files[str(module_file(attempt["module"]))],
                               adapter=attempt.get("adapter"))
                rows.append(row)
    result = summary(rows, plan["scope"])
    if execute_trials:
        write(destination / "summary.json", result)
    else:
        check(read(destination / "summary.json") == result, "inconsistent proof summary")
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    count = actions.add_parser("effort")
    count.add_argument("--baseline-source", type=Path, default=ROOT)
    count.add_argument("--replacement", type=Path)
    count.add_argument("--pilot", type=Path)
    for name in ("run", "report"):
        action = actions.add_parser(name)
        action.add_argument("plan", type=Path)
        action.add_argument("directory", type=Path)
    args = parser.parse_args()
    inventory = read(INVENTORY)
    if args.action == "effort" and args.pilot:
        check(not args.replacement, "use a full replacement or a pilot")
        result = pilot_effort(read(args.pilot), inventory, args.baseline_source)
    elif args.action == "effort":
        result = effort(inventory, args.baseline_source)
        if args.replacement:
            after = effort(inventory, ROOT, read(args.replacement))
            result = {"before": result, "after": after, "matched": reductions(result, after)}
    else:
        result = measure(read(args.plan), inventory, args.directory.resolve(), args.action == "run")
    print(json.dumps(result, indent=2, sort_keys=True))
    if "rows" in result and any(r["failure"] for r in result["rows"]):
        sys.exit("one or more stages failed, retained in evidence")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
