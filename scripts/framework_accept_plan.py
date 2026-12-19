"""Final acceptance stages. Each branch revalidates the saved evidence on resume."""
from collections import Counter
import csv
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import shutil

SEEDS = {"20261218": 6, "8731209": 6, "20261219": 3}
FRESH = 71849361
GROUPS = ["scalar", "guard", "reverse", "selected", "search", "fifo"]
ARMS = ["legacy", "framework"]
REPLAY = [*SEEDS, *GROUPS]
DENOMINATORS = {
    "reference": 17, "branch": 18, "framed": 17, "loop": 19, "guard": 17,
    "reverse": 20, "queue": 20, "dynamic": 21, "unique": 19, "list": 19,
    "mini": 19, "history": 19, "refarray": 20, "search": 23, "ring": 20, "fifo": 21,
}
STAGES = ["pins", "launch-build", "current-build", "translations", "tutorial", "ordinary",
          "generator-checks", "central-replay", "synthetic-replay", "differential",
          "measurement-legacy", "measurement-framework", "effort", "stress",
          *["proof-" + s for s in SEEDS], "proof-report", "frozen", "fresh",
          *["replay-" + k for k in REPLAY], "aggregate",
          *["fresh-replay-" + k for k in GROUPS], "fresh-aggregate", "tables"]
# Future additions require real generation, independent report checks and closure
# assertions in execute(), with their stage names in STAGES. A pending gate can
# never produce a green full run.
PENDING = ["transfer", "extensions"]
RUST = [[1, 0, 5], [5, 1, 0], [55, 0, 203], [168, 90, 0]]
# Explicit launch inventories guard against a zero-test run or a changed
# case replacing another while preserving the aggregate count.
ORDINARY = (
    "frontend: 46 translation checks, 1 low-fuel check, 9 lifetime executions, "
    "4 rollback histories, 334 object and exception executions, 12 template, constant and "
    "floating executions, 4 library executions, 177 rejection checks passed",
    "CLI passed 67 single-file examples, 1 module example, 131 saved regressions, "
    "18 trace/fuel checks and 207 other probes",
    "Exploration passed 222 CLI checks",
)
CONTROL_NAMES = {
    "reference": "stale_source edited_id return cell range",
    "branch": "",
    "framed": "stale alias",
    "loop": "wrong_invariant",
    "guard": "omitted_outcome",
    "reverse": "stale_source edited_id wrong_cell_result wrong_callee",
    "queue": "stale_source edited_id stale_header wrong_fifo_result changed_receiver",
    "dynamic": "stale_source edited_id stale_header wrong_result wrong_extent",
    "unique": "stale_source edited_id stale_header wrong_result extra_release",
    "list": "stale_source edited_id stale_header wrong_result aliased_output",
    "search": "stale_source edited_id stale_header stale_selection wrong_result wrong_capacity foreign_end",
    "ring": "stale_source edited_id stale_header stale_selection reject_on_full stale_element",
    "refarray": "stale_source edited_id stale_header stale_ref_array stale_mini_vector "
                "wrong_result wrong_capacity foreign_dictionary",
    "mini": "stale_source edited_id stale_header wrong_result no_copy_failure stale_borrow",
    "history": "stale_source edited_id stale_header wrong_result uncaught_limit edited_handler",
    "fifo": "stale_source edited_id stale_header wrong_size aliased_output",
}
PY = ["python3", "-B"]
METER = "scripts/framework_measure.py"
CHECKER = "scripts/framework_replay.py"


def inventory():
    return dict(stages=STAGES, pending=PENDING, families=DENOMINATORS,
                launch=SEEDS, boundaries=69, proof_inputs=309, fresh_seed=FRESH,
                fresh_per_family=6, fresh_inputs=96, rust_pass_ignore_filtered=RUST,
                arms=ARMS, tasks=21, targets=27, repetitions=["fresh", "repeat"],
                stress=40, generated_replay=[618, 96], ordinary=list(ORDINARY), controls=CONTROL_NAMES)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def obj(p):
    return json.loads(p.read_bytes())


def hash_text(text):
    return sha256(text.encode()).hexdigest()


def manifest(src):
    with (src / "verification/draws.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require(Counter(r["family"] for r in rows) == DENOMINATORS
            and len({r["source_sha256"] for r in rows}) == 308
            and len({(r["family"], r["structure_sha256"]) for r in rows}) == 138
            and Counter((r["seed"], r["kind"]) for r in rows)
            == {("20261218", "draw"): 96, ("8731209", "draw"): 96,
                ("20261219", "draw"): 48, ("20261219", "edge"): 69}, "frozen inventory")
    return rows


def build(c, src):
    for args in (["Iris"], []):
        c.call("lake", "--no-cache", "build", *args, cwd=src)
    c.call("sha256sum", "-c", "--quiet", "docs/LogicVersion.sha256", cwd=src)
    exe, pin = src / ".lake/build/bin/theseus", c.out / "theseus"
    if not c.replay:
        shutil.copy2(exe, pin)
    value = digest(pin)
    require(value == digest(exe) and os.access(pin, os.X_OK), "CLI mismatch")
    return dict(cli_sha256=value, version_sha256=digest(src / "docs/LogicVersion.sha256"))


def digest(file):
    with file.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def extra_imports():
    yield "Trial/Program", "Theseus/Trial/penalty.cpp", "Trial.program", []
    yield "Trial/Tariff/Program", "Theseus/Trial/Tariff/meter.cpp", "Trial.Tariff.program", []
    yield "Trial/Dial/Program", "Theseus/Trial/Dial/dial.cpp", "Trial.Dial.program", []
    def application(name, stem, key, *flags):
        return "Applications/" + name, "tests/framework/" + stem, "Applications." + key, list(flags)
    yield application("SignedProgram", "signed.cpp", "signedProgram")
    for key in ("strict", "permitted", "gate", "declined"):
        yield application("Stop" + key.capitalize(), key + ".cpp", "Stop." + key)
    yield application("HistoryGuard", "history_guard.cpp", "historyGuard",
                      "--link", "examples/library/mini_vector.hpp", "--include", "examples/library")
    yield application("SeekGuarded", "search_guarded.cpp", "SeekClient.guardedProgram",
                      "--link", "examples/library/search.hpp", "--include", "examples/library",
                      "--instantiate", "examples/library/search_selection.cpp")
    yield application("StrideHeader", "stride.hpp", "Stride.library", "--library")
    external = ("_Z10enter_roomv", "_Z9exit_roomv", "_Z11launch_tickRi", "_Z11launch_pairRi",
                "_Z9wait_tickv", "_Z9wait_pairv")
    yield application("StrideProgram", "stride.cpp", "Stride.program", "--link", "tests/framework/stride.hpp",
                      *(a for key in external for a in ("--external", key)))


def translations(c):
    folder = c.src / "Theseus"
    generated = {str(p.relative_to(folder)): digest(p) for p in folder.rglob("*.lean")
                 if "-- Generated by theseus import" in p.read_text().splitlines()[:5]}
    count = sum(p.startswith("Library/") for p in generated)
    log = c.call(*PY, "scripts/library_imports.py")
    require(f"Regenerated and checked {count} library translations" in log.read_text().splitlines(),
            "library manifest")
    remaining = {p for p in generated if not p.startswith("Library/")}
    cli = c.done["current-build"] / "theseus"
    for module, source, name, flags in extra_imports():
        key = module + ".lean"
        remaining.remove(key)
        target = c.out / key.replace("/", "-")
        options = ["--name", "Theseus." + name, *flags]
        c.call(cli, "import", source, target, *options, "--write")
        c.call(cli, "import", source, folder / key, *options)
        require(digest(target) == generated[key], f"regeneration mismatch for {key}")
    require(count > 0 and not remaining, f"unregenerated translations {remaining}")
    c.call(*PY, "tests/library_probes.py", "--native")
    c.call(*PY, "tests/framework_import.py")
    return generated


def tutorial(c):
    c.call(*PY, "scripts/logic_tutorial.py", "--clean")
    tools = c.mkdir("tools")
    names = ("bash", "dirname", "cat", "cp", "mv", "mkdir", "grep", "sed", "wc", "timeout",
             "cmp", "mktemp", "rm", "git", "sha256sum", "clang++-22")
    for name in names:
        p = tools / name
        if not c.replay:
            p.symlink_to(shutil.which(name))
        require(os.readlink(p) == shutil.which(name), f"changed {name}")
    prefix = Path(c.call("lean", "--print-prefix").read_text().strip())
    path = os.pathsep.join(map(str, [prefix / "bin", tools]))
    require(not any(shutil.which(s, path=path) for s in ("python", "python3")), "Python on path")
    log = c.call("bash", "tests/framework_driver.sh", PATH=path)
    require("External driver checked both answers, stale inputs, reports and evidence controls"
            in log.read_text().splitlines(), "external driver")
    return dict(clean=True, external=True, python_on_user_path=False)


def suite(c, fuzz):
    opts = {"EPHYRA_SEED": "20261218"} if fuzz else {}
    log = c.call("scripts/check.sh", *(["--fuzz"] if fuzz else []), **opts)
    text = log.read_text()
    audits = re.findall(r"^Audited (\d+) declarations and (\d+) C\+\+ proof scripts$", text, re.M)
    claims = re.findall(r"^#print axioms (\S+)", (c.src / "tests/Audit.lean").read_text(), re.M)
    require(len(audits) == 1 and int(audits[0][0]) == len(set(claims)) > 0
            and int(audits[0][1]) > 0, "ordinary audit inventory")
    for marker, expected in zip(("frontend: ", "CLI passed ", "Exploration passed "), ORDINARY, strict=True):
        require([s for s in text.splitlines() if s.startswith(marker)] == [expected],
                f"changed ordinary inventory {marker}")
    result = dict(claims=len(set(claims)), scripts=int(audits[0][1]))
    if fuzz:
        rows = re.findall(r"^test result: ok\. (\d+) passed; 0 failed; (\d+) ignored; "
                          r"0 measured; (\d+) filtered out;", text, re.M)
        require([list(map(int, row)) for row in rows] == RUST, f"Rust inventory {rows}")
        result["rust"] = RUST
        c.call(*PY, "fuzz/coverage.py", "--check", log)
    return result


def central(c):
    c.mkdir("tests")
    target = c.out / "tests/Audit.olean"
    c.call("lake", "env", "lean", "-o", target, "tests/Audit.lean")
    env = dict(LEAN_PATH=c.out, LEAN_NUM_THREADS=2)
    log = c.call("lake", "env", "lean", "--run", "scripts/ReplayInventory.lean",
                 "--closure", "tests.Audit", **env)
    lines = log.read_text().splitlines()
    paths = dict(line.split("\t") for line in lines)
    require(len(paths) == len(lines) and Path(paths["tests.Audit"]) == target, "shadowed audit")
    expected = {"Theseus." + str(p.relative_to(c.src / "Theseus").with_suffix("")).replace("/", ".")
                for part in ("Framework", "Applications")
                for p in (c.src / "Theseus" / part).rglob("*.lean")}
    expected.add("Theseus.Framework")
    require(expected <= paths.keys(), f"unreplayed modules {sorted(expected - paths.keys())}")
    for mod in expected:
        target_file = c.src / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".olean")
        require(Path(paths[mod]).resolve() == target_file.resolve(), f"shadowed {mod}")
    replay = c.call("lake", "env", "leanchecker", "--fresh", "-v", "tests.Audit", **env)
    require(replay.read_text().splitlines() == ["replaying tests.Audit with --fresh"],
            "fresh replay acknowledgement")
    return dict(modules=len(paths), project=sum(m.startswith("Theseus.") for m in paths),
                scoped=len(expected), root_sha256=digest(target))


def measure(c, arm):
    src = c.launch if arm == "legacy" else c.src
    pinned = c.done["launch-build" if arm == "legacy" else "current-build"] / "theseus"
    env = dict(THESEUS_PROJECT=src, THESEUS=pinned, THESEUS_BASELINE=c.launch)
    plan = f"verification/measurement-{arm}.json"
    out = c.out / "runs"
    logs = [c.call(*PY, METER, action, plan, out, **env) for action in ("run", "report")]
    summary = obj(out / "summary.json")
    require(logs[0].read_bytes() == logs[1].read_bytes() and obj(logs[0]) == summary,
            "measurement report drift")
    cases = obj(c.src / plan)["cases"]
    expected = {(r["id"], r["target"], label) for r in cases for label in ("fresh", "repeat")}
    rows = summary["rows"]
    require(summary["scope"] == "comparison" and summary["eligible"]["completed_tasks"] == 21
            and len(expected) == len(rows) == 54 and expected ==
            {(r["id"], r["target"], r["pass"]) for r in rows}
            and all(r["outcome"] == "complete proof" and not r["failure"] for r in rows),
            f"incomplete {arm} trial")
    return summary["eligible"]


def effort(c):
    out = c.out / "cost"
    env = dict(THESEUS_BASELINE=c.launch)
    c.call(*PY, "scripts/framework_cost.py", "verification/measurement-framework.json", out,
           "--baseline-source", c.launch, **env)
    c.call(*PY, "tests/framework_cost.py", "--calibrate", out, **env)
    baseline = c.call(*PY, METER, "effort", "--baseline-source", c.launch, **env)
    require(baseline.read_bytes() == (c.src / "verification/baseline-effort.json").read_bytes(),
            "legacy cost mismatch")
    metrics = obj(out / "effort.json")
    for name in ("spans", "replacement"):
        log = c.call(*PY, METER, "effort", "--baseline-source", c.launch,
                     "--replacement", out / f"{name}.json", **env)
        require(obj(log) == metrics[name] and len(metrics[name]["matched"]["tasks"]) == 21,
                f"cost mismatch for {name}")
    c.call(*PY, "scripts/framework_shared.py", out, **env)
    return {key: {role: data["median"] for role, data in metrics[key]["matched"]["family"].items()}
            for key in ("spans", "replacement")}


def one_dir(folder):
    entries = [p for p in folder.iterdir() if p.is_dir()]
    require(len(entries) == 1 and not entries[0].is_symlink(), f"expected one result in {folder}")
    return entries[0]


def legacy_run(folder):
    path = Path((folder / "000.log").read_text().splitlines()[0])
    require(path.parent == folder / "tmp" and path.is_dir() and not path.is_symlink(), "redirected proof")
    return path


def launch_controls(row):
    if row["kind"] == "draw" and row["index"] == "0":
        return CONTROL_NAMES[row["family"]].split()
    return []


def validate_controls(expected, results):
    count = 0
    for row, result in zip(expected, results, strict=True):
        names = launch_controls(row)
        require(result["controls"] == names,
                f"launch controls changed for {row['family']} {row['kind']} {row['index']}")
        count += len(names)
    require(count == 71, "launch controls")
    return count


def launch(c, seed):
    c.call(*PY, "fuzz/proof_campaign.py", *(["--boundaries"] if seed == "20261219" else []),
           EPHYRA_SEED=seed, EPHYRA_TESTS=SEEDS[seed])
    folder = legacy_run(c.out)
    results = obj(folder / "results.json")
    expected = [r for r in manifest(c.src) if r["seed"] == seed]
    for record, row in zip(results, expected, strict=True):
        case = record["case"]
        point = row["index"] if row["kind"] == "edge" else seed + ":" + row["index"]
        require(record["kind"] == row["kind"] and record["point"] == point
                and all(case[k] == int(row[k]) for k in ("shape", "n", "k"))
                and case["family"] == row["family"] and record["sha256"] == row["source_sha256"]
                and hash_text(json.dumps(record["spec"], sort_keys=True, separators=(",", ":")))
                == row["spec_sha256"] and hash_text(record["structure"]) == row["structure_sha256"]
                and record["stage"] == "complete" and record["after"] == "pass"
                and len(record["native"]) == 4 and "error" not in record, f"mismatch {row}")
    count = validate_controls(expected, results)
    return dict(cases=len(results), controls=count, witnesses=sum(r["witnesses"] for r in results))


def framework(c, fresh):
    out = c.out / "campaign"
    settings = ["--seed", str(FRESH), "--tests", "6"] if fresh else ["--frozen"]
    for action in ("run", "check"):
        c.call(*PY, "fuzz/framework_campaign.py", action, out, *settings)
    data = obj(out / "report.json")
    expected = {k: 6 for k in DENOMINATORS} if fresh else DENOMINATORS
    n = sum(expected.values())
    require(data["families"] == expected and set(data["parts"]) == set(GROUPS)
            and data["complete_frozen"] == (not fresh) and data["totals"]["passed"] == n
            and data["planned"] == n and data["totals"]["native"] == 4*n,
            "incomplete generated campaign")
    return {k: v for k, v in data.items() if k != "parts"}


def replay(c, group, fresh):
    if group in SEEDS:
        folder = legacy_run(c.done["proof-" + group])
        n = len(obj(folder / "results.json"))
    else:
        campaign = c.done["fresh" if fresh else "frozen"] / "campaign"
        folder = one_dir(campaign / group)
        n = obj(campaign / group / "report.json")["passed"]
    out = c.out / "checked"
    c.call(*PY, CHECKER, "cases", folder, out)
    result = obj(out / "summary.json")
    require(result["planned"] == result["passed"] == len(result["rows"]) == n and
            result["complete"] and not result["failures"], "case replay incomplete")
    return dict(cases=n, modules=result["module_count"])


def aggregate(c, fresh):
    groups = GROUPS if fresh else REPLAY
    args = [c.done[("fresh-" if fresh else "") + "replay-" + g] / "checked" for g in groups]
    if not fresh:
        args += ["--require-framework", "--require-launch"]
    out = c.out / "checked"
    c.call(*PY, CHECKER, "fresh", out, *args)
    data = obj(out / "summary.json")
    require(data["complete"] and data["fresh"] and not data["failures"]
            and data["passed"] == (96 if fresh else 618), "aggregate replay incomplete")
    if fresh:
        expected = sorted((family, f"{FRESH}:{i}") for family in DENOMINATORS for i in range(6))
        actual = sorted((row["family"], row["point"]) for item in args
                        for row in obj(item / "summary.json")["rows"])
        require(expected == actual, "fresh seed replay key mismatch")
    else:
        require(all(data["coverage"][key]["full"] for key in ("framework", "launch")),
                "frozen replay key mismatch")
    return dict(cases=data["passed"], closure=len(data["closure"]), modules=data["module_count"])


def tables(c):
    c.call("git", "diff", "--check", "8772193d19f1f150ca49e62bc7a63001c370762a", "HEAD")
    c.call("git", "status", "--porcelain", "--ignored")
    arms = [obj(c.done["measurement-" + arm] / "runs/summary.json") for arm in ARMS]
    metrics = obj(c.done["effort"] / "cost/effort.json")
    lines = ["# Matched judgments", "",
             "Times sum all target rows in a task. Repeats use the same sources and warm dependencies.",
             "Automatic credit requires success on every target of the task.", "",
             "| Task | Targets | Automatic | Classes | Launch s | Repeat s | Current s | Repeat s |",
             "|---|---:|---|---|---:|---:|---:|---:|"]
    keys = ("id", "target", "pass", "sources", "shape", "eligible")
    for left, right in zip(arms[0]["rows"], arms[1]["rows"], strict=True):
        require(all(left[k] == right[k] for k in keys), f"arms differ at {left['target']}")
    tasks = sorted({row["id"] for row in arms[0]["rows"]})
    for task in tasks:
        current = [r for r in arms[1]["rows"] if r["id"] == task and r["pass"] == "fresh"]
        times = [sum(r["wall_s"] for r in arm["rows"] if r["id"] == task and r["pass"] == p)
                 for arm in arms for p in ("fresh", "repeat")]
        classes = ", ".join(sorted({r["class"] for r in current}))
        credit = "yes" if all(r["automatic"] for r in current) else "no"
        lines.append(f"| {task} | {len(current)} | {credit} | {classes} | "
                     + " | ".join(f"{t:.3f}" for t in times) + " |")
    for view, label in (("spans", "By declaration range"), ("replacement", "By full module")):
        table = metrics[view]["matched"]
        require(sorted(table["tasks"]) == tasks, "inconsistent cost denominator")
        lines += ["", "## " + label, "", "| Scope | Family | Mechanical tokens | Reduction | "
                  "All authored tokens | Reduction |", "|---|---|---:|---:|---:|---:|"]
        for kind, summary in sorted(table["family"].items()):
            for family, row in sorted(summary["rows"].items()):
                cells = [kind, family]
                for category in ("mechanical", "authored"):
                    x = row[category]
                    reduction = "n/a" if x["reduction"] is None else f"{x['reduction']:.1%}"
                    cells += [f"{x['before']} → {x['after']}", reduction]
                lines.append("| " + " | ".join(cells) + " |")
            med = summary["median"]
            lines.append(f"| {kind} | Median | | {med['mechanical']:.1%} | | {med['authored']:.1%} |")
    lines += ["", "## Generated inputs", "",
              "| Sample | Rows | Sources | Shapes | Automatic clients | Assisted clients | Native runs |",
              "|---|---:|---:|---:|---:|---:|---:|"]
    for phase in ("frozen", "fresh"):
        r = obj(c.done[phase] / "campaign/report.json")
        lines.append(f"| {phase} | {r['planned']} | {r['sources']} | {r['shapes']} | "
                     f"{r['totals']['automatic_clients']} | {r['assisted_clients']} | {r['totals']['native']} |")
    text = "\n".join(lines) + "\n"
    c.save("comparison.md", text)
    return dict(tasks=len(tasks), table_sha256=hash_text(text))


def execute(name, c):
    if name == "pins":
        for src in (c.src, c.launch):
            c.call("sha256sum", "-c", "--quiet", "SHA256SUMS", cwd=src / "third_party/ring-span-lite")
        c.call("git", "diff", "--check", cwd=c.src)
        return dict(frozen_inputs=len(manifest(c.src)))
    if name in ("current-build", "launch-build"):
        return build(c, c.src if name == "current-build" else c.launch)
    if name == "translations":
        return translations(c)
    if name == "tutorial":
        return tutorial(c)
    if name in ("ordinary", "differential"):
        return suite(c, name == "differential")
    if name == "generator-checks":
        rust = ["--manifest-path", "fuzz/Cargo.toml"]
        c.call("cargo", "fmt", *rust, "--", "--check")
        c.call("cargo", "clippy", *rust, "--locked", "--all-targets", "--", "-D", "warnings")
        tests = c.call(*PY, "fuzz/proof_campaign.py", "--check")
        families = re.findall(r"^(\w+) generator, shrinker, diversity and replay passed$",
                              tests.read_text(), re.M)
        require(sorted(families) == sorted(DENOMINATORS), "generator inventory")
        c.call(*PY, "scripts/framework_draws.py")
        return dict(families=families, draws=len(manifest(c.src)))
    if name == "central-replay":
        return central(c)
    if name == "synthetic-replay":
        log = c.call(*PY, "tests/framework_replay.py", "--smoke")
        require("two conflicting synthetic cases and one fresh root checked"
                in log.read_text().splitlines(), "synthetic control")
        return dict(synthetic=True, cases=2)
    if name.startswith("measurement-"):
        return measure(c, name.removeprefix("measurement-"))
    if name == "effort":
        return effort(c)
    if name == "stress":
        out = c.out / "paired"
        for action in ("--run", "--check"):
            c.call(*PY, "scripts/framework_stress.py", action, out)
        summary = obj(out / "summary.json")
        require(summary["mode"] == "paired" and len(summary["rows"]) == 40
                and all(r["status"] == "proved and witnessed" for r in summary["rows"]), "stress cases")
        return dict(measurements=40)
    if name == "proof-report":
        folders = [legacy_run(c.done["proof-" + seed]) for seed in SEEDS]
        log = c.call(*PY, "fuzz/proof_report.py", *folders)
        expected = {"all 309 308 138 339 213", "native 1236 header links 201",
                    "complete sequential 288 of which coalesced 78",
                    "scheduled FIFO paths 34 exhaustive FIFO cases 4 histories 36"}
        require(expected <= set(log.read_text().splitlines()), "launch totals")
        return dict(cases=309, witnesses=339, controls=213, native=1236)
    if name.startswith("proof-"):
        return launch(c, name.removeprefix("proof-"))
    if name in ("fresh", "frozen"):
        return framework(c, name == "fresh")
    if name.startswith(("replay-", "fresh-replay-")):
        return replay(c, name.split("replay-", 1)[1], name.startswith("fresh-"))
    if name in ("aggregate", "fresh-aggregate"):
        return aggregate(c, name.startswith("fresh-"))
    if name == "tables":
        return tables(c)
    raise ValueError(f"no committed implementation for {name}")
