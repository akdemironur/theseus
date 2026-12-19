"""Read the two completed meters and show inputs embedded in the frozen costs."""
from argparse import ArgumentParser
from collections import defaultdict
from contextlib import chdir, contextmanager
from pathlib import Path
import json
import math

import framework_cost as C
import framework_measure as M
from framework_measure import check, digest, read
from framework_stress import profile_units

# A second view of the frozen declaration charges. These labels never replace
# cost roles or create new attempts. Include *all* hints from the plan below.
ANNOTATIONS = {
    "reverse.body": {
        "Theseus.Applications.Range.Bounds": "loop state",
        "Theseus.Applications.Range.sweep": "loop annotation",
        "Theseus.Library.Reverse.Invariant": "invariant",
        "Theseus.Library.Reverse.variant": "decrease",
    },
    "mini.body": {
        "Theseus.Applications.Rebuild.Scan.Frame": "copy frame",
        "Theseus.Applications.Rebuild.Scan.Progress": "copy progress",
    },
}
PROFILED = ("proof", "adapter", "link")
ARMS = ("legacy", "framework")


def graph_at(folder):
    graph = {}
    for line in (folder / "terms.jsonl").read_text().splitlines():
        row = json.loads(line)
        if len(row) == 2:  # Module import edge, not a term.
            continue
        name, mod, kind, a, b, deps = row
        check(name not in graph, f"duplicate term {name}")
        graph[name] = (C.filename(mod), kind, a, b, deps)
    return graph


def guidance(folder, current):
    plan = current["plan"]
    info = read(folder / "inputs.json")
    check(info["plan"] == digest(C.DATA / "measurement-framework.json")
          and info["inventory"] == current["inventory"] and info["meter"] == current["harness"]
          and info["policy"] == digest(C.DATA / "cost-policy.json")
          and info["driver"] == digest(Path(C.__file__))
          and info["ranges"] == digest(C.DATA / "Ranges.lean")
          and info["scope"] == digest(Path(C.launch.__file__)), "different cost plan or tools")
    graph = graph_at(folder)
    expected = M.comparison(read(M.INVENTORY))
    roots, _, details = C.collect(plan, expected, read(C.DATA / "cost-policy.json"), graph)
    check(details == read(folder / "coverage.json")["tasks"], "changed root or hint coverage")
    spans = read(folder / "spans.json")
    check(spans["costs"].keys() == expected.keys() == roots.keys(), "different charged tasks")
    with chdir(M.ROOT):
        tasks = {k: C.expand(entries) for k, entries in spans["costs"].items()}
    files = {p for entries in tasks.values() for p, _ in entries}
    check(files <= spans["files"].keys(), "unhashed application input")
    for p, h in spans["files"].items():
        check(current["files"].get(p) == h, f"cost and current arm differ at {p}")
    chosen = {k: dict(v) for k, v in ANNOTATIONS.items()}
    for k, d in details.items():
        for name in d["hints"]:
            chosen.setdefault(k, {})[name] = "plan hint"

    sources = {}

    def subtotal(keys):
        amount = 0
        for path, i in keys:
            if path not in sources:
                f = M.path(M.ROOT, path)
                text = f.read_text()
                sources[path] = [len(M.WORD.findall(line)) for line in
                                 M.strip_comments(text, f.suffix).split("\n")][:len(text.splitlines())]
            check(0 < i <= len(sources[path]), f"unavailable line {path}:{i}")
            amount += sources[path][i-1]
        return dict(lines=len(keys), tokens=amount)

    totals = read(folder / "effort.json")["spans"]["after"]
    inv_by_task, union = {}, set()
    for task, entries in tasks.items():
        lines = {key for key, role in entries.items() if role == "invariant"}
        if lines:
            inv_by_task[task] = subtotal(lines)
            union.update(lines)
        check(inv_by_task.get(task) == totals["tasks"][task].get("invariant"),
              f"wrong invariant coverage {task}")
    check(subtotal(union) == totals["combined"]["invariant"], "wrong invariant union")
    rows, by_role, hints = [], defaultdict(set), set()
    for task, names in sorted(chosen.items()):
        reachable = C.launch.closure(graph, roots[task])
        for name, label in sorted(names.items()):
            check(name in reachable, f"unreachable annotation {name}")
            path, _, first, last, _ = graph[name]
            keys = {(path, i) for i in range(first, last + 1)}
            check(keys and keys <= tasks[task].keys(), f"unbilled annotation {name}")
            roles = {tasks[task][key] for key in keys}
            check(len(roles) == 1 and roles <= M.AUTHORED, f"unclassified annotation {name}")
            role, = roles
            by_role[role].update(keys)
            if label == "plan hint":
                hints.update(keys)
            rows.append(dict(task=task, label=label, name=name, role=role, path=path, first=first,
                             last=last, sha256=spans["files"][path], **subtotal(keys)))
    return dict(rows=rows, plan_hints=subtotal(hints), selected_by_role={k: subtotal(v) for k, v in by_role.items()},
                selected_union=subtotal(set().union(*by_role.values())), invariant_by_task=inv_by_task,
                invariant_union=subtotal(union))


@contextmanager
def meter_source(root):
    # The original meter resolves import/audit recipes under its own ROOT.
    # Use the same per-arm resolution in this single-process reader.
    previous = M.ROOT
    M.ROOT = root
    try:
        yield
    finally:
        M.ROOT = previous


def sources(data, tasks):
    inv = read(M.INVENTORY)
    check(data["baseline"] == inv["baseline"], "different launch commitment")
    paths = {"Theseus.lean"}
    paths.update(str(f.relative_to(M.ROOT)) for f in (M.ROOT / "Theseus").rglob("*.lean"))
    fixtures = set()
    for case in data["plan"]["cases"]:
        paths.update(M.link_sources(case, tasks[case["id"]], inv))
        if case.get("link_fixture"):
            fixtures.add(str(M.module_file(case["link_module"])))
        if M.launch_fixture(case):
            fixtures.add(str(M.module_file(case["launch_module"])))
    check(data["files"].keys() == paths | fixtures, "changed meter input inventory")
    for rel, h in data["files"].items():
        source = M.path(M.PROJECT if rel in fixtures else M.ROOT, rel)
        check(source.is_file() and digest(source) == h, f"different meter source {rel}")


def stage(folder, item):
    tag = item["stage"]
    check(type(item["wall_s"]) in (int, float) and math.isfinite(item["wall_s"])
          and item["wall_s"] > 0, "invalid wall time")
    rss = folder / (tag + ".rss")
    check(not rss.is_symlink() and rss.is_file(), f"missing RSS {rss}")
    value = rss.read_text().strip()
    check(value.isascii() and value.isdigit() and type(item["peak_kib"]) is int
          and item["peak_kib"] == int(value) > 0, f"wrong RSS {rss}")
    hb = None
    if tag in PROFILED:
        trace = folder / (tag + ".json")
        check(not trace.is_symlink() and digest(trace) == item["heartbeat_profile"], f"changed {trace}")
        hb = profile_units(trace)
        check(hb is None or (math.isfinite(hb) and hb > 0), f"invalid profile {trace}")
    return dict(stage=tag, peak_kib=item["peak_kib"], wall_s=item["wall_s"],
                bytes=item.get("bytes"), sampled_hb=hb)


def stage_name(s):
    for prefix in ("native", "freshness", "equality-input", "translation"):
        if s.startswith(prefix + "-"):
            return prefix
    return s


def timings(folder, arm, data):
    plan = data["plan"]
    check(plan == read(C.DATA / f"measurement-{arm}.json") and plan["scope"] == "comparison"
          and data["inventory"] == digest(M.INVENTORY) and data["harness"] == digest(Path(M.__file__)),
          f"unexpected meter inputs {arm}")
    tasks = M.comparison(read(M.INVENTORY))
    sources(data, tasks)
    machine = read(folder / "machine.json")
    check(machine["threads"] == 1 and machine["stage_timeout_s"] == M.SECONDS
          and machine["pins"] == digest(M.ROOT / "lake-manifest.json"), "changed budget or pins")
    summary = read(folder / "summary.json")
    check(len(summary["rows"]) == 2*len(plan["cases"]) == 54
          and M.summary(summary["rows"], "comparison") == summary, f"wrong meter summary {arm}")
    groups, rows = defaultdict(list), []
    for index, case in enumerate(plan["cases"]):
        attempt, = case["attempts"]
        for label in ("fresh", "repeat"):
            row = summary["rows"][len(rows)]
            key = case["id"]
            trial = folder / f"{index:03d}-0-{label}"
            outcome, failure, items = M.checked(trial, case, attempt, tasks[key])
            check(not failure and outcome == row["outcome"] == "complete proof" and not row["failure"]
                  and row["id"] == key and row["target"] == case["target"]
                  and row["pass"] == label and row["attempt"] == 0 and row["class"] == attempt["class"],
                  f"unmatched measurement {trial}")
            stages = [stage(trial, item) for item in items]
            check(max(s["peak_kib"] for s in stages) == row["peak_kib"]
                  and sum(s["wall_s"] for s in stages) == row["wall_s"], f"trial totals {trial}")
            rows.append(dict(task=key, target=row["target"], phase=label, stages=stages,
                             evidence=digest(trial / "stages.json")))
            for s in stages:
                groups[label, stage_name(s["stage"])].append(s)
    stats = []
    for (phase, tag), records in sorted(groups.items()):
        table = {}
        for field in ("wall_s", "peak_kib", "bytes", "sampled_hb"):
            values = [r[field] for r in records if r[field] is not None]
            table[field] = M.distribution(values) if values else None
        stats.append(dict(phase=phase, stage=tag, **table))
    return dict(rows=rows, stages=sum(len(r["stages"]) for r in rows), distributions=stats,
                summary=digest(folder / "summary.json"), inputs=digest(folder / "inputs.json"),
                machine=digest(folder / "machine.json"), source_count=len(data["files"]))


def report(cost, legacy, framework, launch):
    inputs = {a: read(f / "inputs.json") for a, f in zip(ARMS, (legacy, framework), strict=True)}
    with meter_source(launch):
        old = timings(legacy, "legacy", inputs["legacy"])
    sections = dict(legacy=old, framework=timings(framework, "framework", inputs["framework"]))
    check(all((x["task"], x["target"], x["phase"]) == (y["task"], y["target"], y["phase"])
              for x, y in zip(sections["legacy"]["rows"], sections["framework"]["rows"], strict=True)),
          "different target order")
    return dict(schema=1, timing=sections, guidance=guidance(cost, inputs["framework"]),
                cost={f: digest(cost / f) for f in ("terms.jsonl", "spans.json", "effort.json", "coverage.json")})


def markdown(data):
    guide = data["guidance"]
    lines = ["# Supplement to the matched proof comparison", "", "## Embedded guidance", "",
             "These declarations are already charged. Each row names the original accounting role. "
             "The plan hints are complete. The additional loop declarations are a selected breakdown. "
             "Neither changes a class or a score.", "",
             "| Task | Declaration | Detail | Role | Lines | Tokens |",
             "|---|---|---|---|---:|---:|"]
    for row in guide["rows"]:
        lines.append("| {task} | `{name}` | {label} | {role} | {lines} | {tokens} |".format(**row))
    lines += ["", "Plan hints occupy {lines} lines and {tokens} tokens.".format(**guide["plan_hints"]),
              "Across the selected declarations the physical union is {lines} lines and {tokens} tokens."
              .format(**guide["selected_union"]), "",
              "The full frozen invariant category has {lines} lines and {tokens} tokens."
              .format(**guide["invariant_union"]) + " The two counts overlap.", "",
              "| Task | Invariant lines | Invariant tokens |", "|---|---:|---:|"]
    for task, count in sorted(guide["invariant_by_task"].items()):
        lines.append(f"| {task} | {count['lines']} | {count['tokens']} |")
    lines += ["", "## Measured stages", "",
              "Seconds cover whole processes. Proof, adapter and link stages include elaboration, "
              "kernel checking and serialization. HB uses only "
              "sampled elaboration heartbeats. HB medians use only stages with samples. "
              "A dash indicates unavailable data. No timing sums are inferred for shared modules.", "",
              "| Arm | Pass | Stage | N | Median s | Max s | Peak KiB | Median bytes | Stages with HB | Median HB |",
              "|---|---|---|---:|---:|---:|---:|---:|---:|---:|"]
    for arm in ARMS:
        table = data["timing"][arm]
        for r in table["distributions"]:
            w = r["wall_s"]
            size = r["bytes"]["median"] if r["bytes"] else "—"
            hb = r["sampled_hb"]
            lines.append(f"| {arm} | {r['phase']} | {r['stage']} | {w['n']} | {w['median']:.3f} | "
                         f"{w['max']:.3f} | {r['peak_kib']['max']} | {size} | "
                         f"{hb['n'] if hb else 0} | {round(hb['median'], 2) if hb else '—'} |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("cost", "legacy", "framework"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--launch", type=Path, required=True)
    args = parser.parse_args()
    result = report(args.cost, args.legacy, args.framework, args.launch.resolve())
    print(json.dumps(dict(result, markdown=markdown(result)), sort_keys=True, indent=2, allow_nan=False))
