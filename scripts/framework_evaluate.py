"""Freeze and evaluate independent proof groups serially. See docs/FrameworkEvaluation.md."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path
import re
import shutil

from axiom_report import check_axioms
import framework_measure as M
from framework_measure import ROOT, check, digest, read, write
from framework_stress import environment, profile_units

CLI = ROOT / ".lake/build/bin/theseus"
DIRECT = {"body": "specifications", "client": "contract"}
LEVELS = {"contract": 0, "specifications": 0, "invariants": 1, "lemmas": 2, "interactive": 3}
CPP = {".hpp", ".h", ".cpp"}
ROLES = {"body", "client", "law", "link", "safety", "witness", "control", "contract"}
SIMPLE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
NAME = re.compile(r"[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)*")
FORBIDDEN = re.compile(r"\b(?:maxHeartbeats|warningAsError|sorry|sorryAx|admit|unsafe|axiom|partial|"
                       r"implemented_by|native_decide|ofReduceNat|ofReduceBool|elab|macro|syntax|"
                       r"run_cmd|initialize|register_option)\b|#(?:eval|run|check|print)\b")
MACHINE = re.compile(r"\b(?:Memory|Instr|State|Block|Step|Steps|Stack|Segment|outgoing|run|"
                     r"explore|traverse|fuel|fixed|initial_sound|bindRef|putInt|HasInt|Expr|Stmt|"
                     r"Func|mkAddr)\b|\"(?:d\d+|0x[\da-fA-F]+|[^\"]*:\d+:\d+)\"|\.blocks?\b|#\[")


def same_json(a, b):
    """Counts, status flags and per-case classifications have distinct JSON types."""
    return json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(b, sort_keys=True, allow_nan=False)


def effort(file):
    text = file.read_text()
    code = M.strip_comments(text, file.suffix)
    return dict(sha256=digest(file), lines=len(text.splitlines()), tokens=len(M.WORD.findall(code)))


def files(folder):
    result = {}
    for file in sorted(folder.rglob("*")):
        check(not file.is_symlink(), f"symlink {file}")
        if file.is_dir():
            continue
        name = str(file.relative_to(folder))
        check(file.is_file() and re.fullmatch(r"[a-zA-Z0-9_.\-/]+", name), f"invalid file {file}")
        check(file.suffix in CPP | {".md", ".txt", ".json", ".lean", ".py", ".rs"},
              f"unexpected input {file}")
        result[name] = effort(file)
    return result


def manifest(folder):
    """No native imports, execution or proof elaboration in either freeze command."""
    spec = read(folder / "cases.json")
    check(set(spec) == {"round", "cases"} and spec["round"] and spec["cases"], "empty round")
    names = set()
    for c in spec["cases"]:
        key = c["id"]
        check(SIMPLE.fullmatch(key) and key not in names | {"archive"}, f"invalid or repeated case {key}")
        names.add(key)
        check(set(c) == {"id", "family", "shape", "source", "spec", "oracle", "namespace",
                         "answer", "header", "program", "groups"} and all(
            isinstance(c[k], str) and c[k].strip() for k in ("family", "shape", "source")),
            f"missing case metadata {key}")
        check(NAME.fullmatch(c["namespace"]) and type(c["answer"]) is int, "invalid target")
        case = folder / key
        for p in case.rglob("*"):
            if p.suffix not in CPP:
                continue
            cpp = M.strip_comments(p.read_text(), p.suffix)
            for directive in re.findall(r"^\s*#\s*include[ \t]*(.*)", cpp, re.M):
                check(re.fullmatch(r'"[\w./-]+"\s*', directive) and ".." not in directive
                      and not directive.startswith('"/'), f"external include in {p}")
        for field in ("spec", "oracle"):
            check(M.path(case, c[field]).is_file(), f"missing {field} for {key}")
        modules = set()
        for field in ("header", "program"):
            mod, const, file, *flags = c[field]
            check(SIMPLE.fullmatch(mod) and SIMPLE.fullmatch(const) and mod not in modules,
                  f"invalid import {field}")
            modules.add(mod)
            check(M.path(case, file).is_file() and Path(file).suffix in CPP, f"missing {file}")
            while flags:
                flag = flags.pop(0)
                if flag == "--declarations":
                    continue
                check(flag in {"--include", "--instantiate", "--external"} and flags, f"flag {flag}")
                arg = flags.pop(0)
                if flag == "--external":
                    check(field == "program" and re.fullmatch(r"\w+", arg), "bad external")
                else:
                    check(M.path(case, arg).exists(), f"bad option path {arg}")
        groups = c["groups"]
        counts = Counter(g["role"] for g in groups.values())
        claims = [g["name"] for g in groups.values() if "name" in g]
        check(len(claims) == len(set(claims)), "duplicate claim")
        check(counts["client"] == 1, f"expected one client per case {key}")
        check(counts["body"] and counts["control"] and
              all(counts[k] == 1 for k in ("link", "witness", "safety")),
              f"incomplete case {key}")
        frozen = set()
        for mod, g in groups.items():
            role = g["role"]
            check(SIMPLE.fullmatch(mod) and mod not in modules and role in ROLES, f"invalid group {mod}")
            if role in {"control", "contract"}:
                frozen.add(mod + ".lean")
                if role == "control":
                    check(set(g) == {"role", "expect"} and isinstance(g["expect"], list) and g["expect"] and
                          all(isinstance(s, str) and s.strip() for s in g["expect"]), f"control {mod}")
                else:
                    check(set(g) <= {"role", "instances"} and isinstance(g.get("instances", []), list)
                          and all(SIMPLE.fullmatch(name) for name in g.get("instances", [])),
                          f"contract {mod}")
                continue
            fields = {"name", "role", "type", "requires", "ban"}
            if role == "client":
                fields.add("judgment")
                check(g.get("judgment", "verified") in {"complete", "verified"}, f"unsupported client {mod}")
            if role == "link":
                fields.add("header")
                check(SIMPLE.fullmatch(g.get("header", "header")), "bad link declaration")
            check(SIMPLE.fullmatch(g["name"]) and set(g) <= fields,
                  f"invalid claim {mod}")
            check(all(NAME.fullmatch(s) for s in g.get("requires", []) + g.get("ban", [])), f"rules {mod}")
            if role in DIRECT or role == "law":
                check(g.get("requires") and g.get("type") and "\n" not in g["type"] and
                      not re.search(r"\b(?:by|example|theorem|sorry|axiom|admit)\b|--|/-|#|;|:=",
                                    g["type"]), f"missing exact specification or rules for {mod}")
            else:
                check("type" not in g, f"closed target is generated for {mod}")
        check({str(p.relative_to(case)) for p in case.rglob("*.lean")} == frozen,
              f"unexpected Lean input in {key}")
    check(set(p.name for p in folder.iterdir()) == names | {"cases.json"}, "unexpected case files")
    return files(folder)


def save(source, path, document):
    path.mkdir()
    shutil.copytree(source, path / "sources")
    write(path / "freeze.json", document)


def freeze(source, path):
    pinned = manifest(source)
    save(source, path, pinned)
    write(path / "engine.json", engine())
    check(manifest(path / "sources") == pinned, "inputs changed during freeze")


def groups(c, plan):
    result = {}
    for role in ("header", "program"):
        mod, name, source, *flags = c[role]
        opts = ["--library"] if role == "header" else ["--link", c["header"][2]]
        result[mod] = dict(role=role, name=name, source=source, flags=opts + flags)
    for mod, group in c["groups"].items():
        if group["role"] in {"control", "contract"}:
            check(mod not in plan, f"attempted to replace {mod}")
        else:
            check(mod in plan, f"missing proof {mod}")
        result[mod] = dict(group, level=plan.get(mod, "contract"))
    for mod, level in plan.items():
        check(level in LEVELS and mod not in (c["header"][0], c["program"][0]), f"bad class {mod}")
        if mod not in result:
            check(LEVELS[level] > 0 and SIMPLE.fullmatch(mod), f"unbilled helper {mod}")
            result[mod] = dict(role="helper", level=level)
        role = result[mod]["role"]
        if role == "law":
            check(level in {"lemmas", "interactive"}, f"undeclared mathematical assistance {mod}")
        check(LEVELS[level] > 0 or DIRECT.get(role) == level, f"misclassified module {mod}")
    for mod in result:
        check(mod not in {"Theseus", "Lean", "Init", "Std", "Iris", "Batteries", "Inspect"} and
              not (ROOT / f"{mod}.lean").exists(), f"reserved module {mod}")
    return result


def proof_files(root, c, plan):
    proofs = root / "proofs" / c["id"]
    check(set(p.name for p in proofs.iterdir()) == {m + ".lean" for m in plan},
          f"extra or missing proof in {proofs}")
    units = groups(c, plan)
    graph = {}
    for mod, g in units.items():
        path = proofs / (mod + ".lean") if mod in plan else root / "sources" / c["id"] / (mod + ".lean")
        g["input"] = None
        if g["role"] in {"header", "program"}:
            g["imports"] = []
            continue
        g["input"] = str(path.relative_to(root))
        code = M.strip_comments(path.read_text(), ".lean")
        check(not FORBIDDEN.search(code), f"forbidden proof command or budget override {mod}")
        imports = []
        lines = re.findall(r"^\s*import[ \t]+([^\n]+)", code, re.M)
        check(len(re.findall(r"\bimport\b", code)) == len(lines), f"one import per line in {mod}")
        for line in lines:
            dep = line.strip()
            if dep in units:
                imports.append(dep)
            else:
                check(re.fullmatch(r"Theseus\.(?:Framework|Logic)(?:\.\w+)*|"
                                   r"Theseus\.(?:Header|Examples|Library\.Execution)", dep),
                      f"undeclared import {mod} -> {dep}")
        check(len(imports) == len(set(imports)), f"repeated local imports {mod}")
        g["imports"] = imports
        if g["role"] == "contract":
            instances = re.findall(r"^\s*instance[ \t]+([\w]+)\b", code, re.M)
            check(instances == g.get("instances", []) and len(instances) == len(re.findall(r"\binstance\b", code)),
                  f"declare every named instance in {mod}")
            check(not re.search(r"\b(?:theorem|lemma|example|by|attribute|local|notation|"
                                r"opaque|initialize|mutual)\b", code) and not MACHINE.search(code),
                  f"put assistance in a separately charged module {mod}")
        if g["role"] in DIRECT and LEVELS[g["level"]] == 0:
            check(not MACHINE.search(code) and M.explicit_invocation(code, g["name"], g["role"]),
                  f"bad automatic surface {mod}")
            before, _, invocation = code.partition(":=")
            g["statement_tokens"] = len(M.WORD.findall("theorem " + before.split("theorem ", 1)[-1]))
            g["invocation_tokens"] = len(M.WORD.findall(":= " + re.split(r"\bend\b", invocation)[0]))
    while len(graph) < len(units):
        before = len(graph)
        for mod, g in units.items():
            if mod in graph or not set(g["imports"]) <= graph.keys():
                continue
            deps = set(g["imports"])
            for dep in g["imports"]:
                deps.update(graph[dep]["closure"])
            g["closure"] = sorted(deps)
            if g["role"] not in {"header", "program", "control"}:
                check(all(LEVELS[units[d].get("level", "contract")] <= LEVELS[g["level"]]
                          for d in deps), f"hidden assistance imported by {mod}")
            graph[mod] = g
        check(len(graph) > before, f"cyclic units {set(units) - graph.keys()}")
    return graph


def inventory(folder):
    frozen, proofs = folder / "sources", folder / "proofs"
    cases = read(frozen / "cases.json")["cases"]
    plan = read(proofs / "plan.json")
    check(set(plan) == {c["id"] for c in cases} and
          {p.name for p in proofs.iterdir()} == set(plan) | {"plan.json"}, "attempt differs from case list")
    return dict(sources=manifest(frozen), proofs=files(proofs),
                groups={c["id"]: proof_files(folder, c, plan[c["id"]]) for c in cases})


def prepare(source, proofs, path, after=None):
    pinned = read(source / "freeze.json")
    check(manifest(source / "sources") == pinned, "changed source freeze")
    previous = None
    if after:
        previous = prior(after, pinned)
    else:
        check(same_json(engine(), read(source / "engine.json")), "engine changed before first attempt")
    path.mkdir()
    shutil.copytree(source / "sources", path / "sources")
    shutil.copytree(proofs, path / "proofs", symlinks=True)
    data = inventory(path)
    check(data["sources"] == pinned, "changed input")
    write(path / "attempt.json", dict(**data, previous=previous, engine=engine_id(engine())))


BANS = {
    "contract": {"header", "program", "helper", "law", "body", "client", "link", "safety", "witness", "control"},
    "law": {"header", "program", "body", "client", "link", "safety", "witness", "control"},
    "body": {"program", "client", "link", "safety", "witness", "control"},
    "client": {"header", "body", "link", "safety", "witness", "control"},
    "link": {"safety", "witness", "control"},
    "safety": {"witness", "control"},
    "witness": ROLES | {"header", "helper"},
    "helper": {"link", "safety", "witness", "control"},
}

BOUNDED = ["Theseus.run", "Theseus.explore", "Theseus.traverse", "Theseus.coalesce",
           "Theseus.Steps", "Theseus.Reaches", "Theseus.OutcomeOf", "Theseus.CoreLife.Accepted",
           "Theseus.CoreLife.ground", "Theseus.AllocationTrace.record", "Theseus.RollbackTrace.record"]


def checker(c, units, mod, traversal):
    """Keep goal types in the source freeze. Check actual origins, type and full term closures."""
    g = units[mod]
    role = g["role"]
    ns = c["namespace"]
    value = c["answer"]
    library, program = c["header"][1], c["program"][1]
    by_role = {r: [ns + "." + u["name"] for u in units.values() if u["role"] == r]
               for r in ("body", "client", "link")}

    def names(seq):
        return "[" + ", ".join("`" + n for n in seq) + "]"

    forbidden = [m for m, u in units.items() if m != mod and u["role"] in BANS[role]]
    banned = ["Theseus.explore", "Theseus.traverse", "Theseus.Logic.wp", "Theseus.Logic.VerifiedMain",
              "Theseus.Logic.adequacy"] if role == "witness" else BOUNDED.copy()
    if role == "safety":
        banned.remove("Theseus.Reaches")
    if role not in ("safety", "witness"):
        banned.append("Theseus.Logic.adequacy")
    banned.extend(g.get("ban", []))
    direct = f"  clientBoundary [`{mod}]\n" if role in DIRECT or role == "contract" else ""
    typ, root, report = "", "", ""
    if role not in {"contract", "helper"}:
        name = g["name"]
        required = list(g.get("requires", []))
        if role == "body":
            required += [ns + "." + library, "Theseus.Header.Linked"]
        elif role != "law":
            required.append(ns + "." + program)
        if role == "client":
            required.append("Theseus.Framework.Automatic.Complete" if g.get("judgment") == "complete"
                            else "Theseus.Logic.VerifiedMain")
        if role == "link":
            if any(u.get("judgment") == "complete" for u in units.values()):
                required.append("Theseus.Framework.Automatic.Complete.verified")
            required += [ns + "." + library, ns + "." + g.get("header", "header"),
                         "Theseus.Header.Linked", "Theseus.Logic.VerifiedMain",
                         *by_role["body"], *by_role["client"]]
        if role == "safety":
            required += [*by_role["link"], "Theseus.Logic.adequacy"]
        if role == "witness":
            required += ["Theseus.initial_sound", "Theseus.run", "Theseus.OutcomeOf"]
        target = {"link": f"VerifiedMain {program} (· = ({value})) (fun _ => False)",
                  "witness": f"OutcomeOf {program} (.normal ({value}))",
                  "safety": f"NormalResult {program} ({value})"}.get(role, g.get("type"))
        typ = f"example : type_of% (@{name}) = ({target}) := rfl\n"
        if role == "link":
            header = g.get("header", "header")
            typ += f"example : type_of% (@{header}) = Header.Linked {library} {program} := rfl\n"
        root = f"""
  let root := ``{name}
  let some idx := env.getModuleIdxFor? root | throwError "missing proof"
  unless env.header.moduleNames[idx.toNat]! == `{mod} do throwError "wrong proof origin"
  let some (.thmInfo _) := env.checked.get.find? root | throwError "expected theorem"
  audit "contract" [root] {names(banned)} {names(required)}
"""
        report = f"#print axioms {name}\n"
    origins = [(ns + "." + units[m]["name"], m) for m in g["closure"]
               if units[m]["role"] in ("header", "program")]
    origins.extend((ns + "." + n, mod) for n in g.get("instances", []))
    origins = ", ".join(f"(`{name}, `{module})" for name, module in origins)
    return f"""import {mod}
import Lean
import Theseus.Logic.Action
import Theseus.Logic.Normal
open Lean Theseus Theseus.Logic
{traversal}
namespace {ns}
{typ}
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := env.header.moduleNames.toList.filter fun m =>
    [`Theseus.Applications, `Theseus.Trial, `Theseus.Logic.Witnesses].any (·.isPrefixOf m)
  importBarrier [`{mod}] (old ++ {names(forbidden)})
  for (name, module) in ([{origins}] : List (Name × Name)) do
    let some idx := env.getModuleIdxFor? name | throwError "missing source"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "wrong source"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == `{mod} then
      audit "all helpers" (d.constants.toList.map (·.name)) {names(banned)} []
{direct}{root}
  IO.println "audited {mod}"
{report}end {ns}
"""


def commands(mod, g):
    here = ["/usr/bin/env", "-C", "{out}"]
    lean = [*here, "lean", "-j1", f"-DmaxHeartbeats={M.HEARTBEATS}", "-DwarningAsError=true",
            "-R", "{out}"]
    native = g["role"] in {"header", "program"}
    output = mod + ".olean"
    if native:
        cmd = [*here, "{cli}", "import", g["source"], mod + ".lean", "--name", g["constant"], *g["flags"]]
        yield "import", cmd + ["--write"], mod + ".lean"
        yield "freshness-import", cmd, None
        yield "translation", [*lean, "-o", output, mod + ".lean"], output
    else:
        stage = "link" if g["role"] == "link" else "proof"
        flags = ["--profile", "-Dtrace.profiler=true", "-Dtrace.profiler.useHeartbeats=true",
                 "-Dtrace.profiler.threshold=100000", f"-Dtrace.profiler.output={{out}}/{stage}.json"]
        yield stage, [*lean, *flags, "-o", output, mod + ".lean"], output
        if g["role"] == "control":
            return
        yield "audit", [*lean, "-o", "Inspect.olean", "Inspect.lean"], "Inspect.olean"
    replay = [mod] if native else [mod, "Inspect"]
    yield "kernel", [*here, "leanchecker", *replay], None


def stage_result(row, job, folder, g, c):
    stage, cmd, output = job
    log = folder / (stage + ".log")
    check(type(row["returncode"]) is int and type(row["timeout"]) is bool and
          type(row["wall_s"]) in (float, int) and isfinite(row["wall_s"]) and row["wall_s"] > 0 and
          (row["stage"], row["command"]) == (stage, cmd) and
          digest(log) == row["log"], f"changed command, time or log {folder}/{stage}")
    memory = folder / (stage + ".rss")
    raw = memory.read_text().splitlines() if memory.exists() else []
    rss = int(raw[-1]) if raw and raw[-1].isdigit() else None
    check(row["peak_kib"] == rss, f"wrong memory {folder}/{stage}")
    text = log.read_text(errors="replace")
    failed = row["timeout"] or row["returncode"] != 0
    if stage in ("proof", "link"):
        trace = folder / (stage + ".json")
        check(row["self_seconds"] == M.profile(text)["self_seconds"] and
              row.get("heartbeat_profile") == (digest(trace) if trace.exists() else None),
              f"changed profile {folder}")
        check(failed or trace.is_file(), f"missing profile {folder}")
    if g["role"] == "control":
        # Lean can also tag an error, e.g. error(lean.unknownIdentifier).
        errors = re.findall(r"error(?:\([^)\r\n]*\))?:", text)
        ok = (not row["timeout"] and row["returncode"] == 1 and errors == ["error:"] and
              "error: unsolved goals" in text and "⊢" in text and all(s in text for s in g["expect"])
              and g["expect"][-1] in text.rsplit("⊢", 1)[-1].split("cumulative profiling", 1)[0])
        return "matched control" if ok else "unexpected control outcome"
    if failed:
        status = M.classify(row, text)
        if status == "infrastructure failure" and re.search(r": error\([^)]+\):", text):
            status = "elaboration failure"
        if stage == "import" and "unsupported" in text.lower():
            status = "unsupported translation"
        if stage == "kernel":
            status = "failed replay"
        return status
    check(rss and "error:" not in text, f"wrong success {folder}/{stage}")
    if output:
        file = folder / output
        check(not file.is_symlink() and file.stat().st_size == row["bytes"] > 0 and
              digest(file) == row["artifact"], f"invalid artifact {file}")
    if stage in {"import", "freshness-import"}:
        check(text.strip() == f"Checked {cmd[5]} as {cmd[8]} in {cmd[6]}", "wrong translation")
        translation = (folder / cmd[6]).read_text()
        for source in [g["source"], *([c["header"][2]] if g["role"] == "program" else [])]:
            check(f"-- {source} SHA256 {digest(folder / source)}" in translation, f"stale {source}")
    if stage == "audit":
        source = (folder / "Inspect.lean").read_text()
        check(f"audited {folder.name}" in text.splitlines(), "missing audit marker")
        check_axioms(source, text, c["namespace"])
    return None


def engine_id(info):
    return sha256(json.dumps(info, sort_keys=True).encode()).hexdigest()


def attempt_keys(path):
    data = read(path / "attempt.json")
    check(same_json(data, dict(**inventory(path), previous=data["previous"], engine=data["engine"])), "changed frozen attempt")
    return data


def prior(folder, pinned, exact=None):
    info = read(folder / "inputs.json")
    previous = info["attempt"]
    check(same_json(previous, attempt_keys(folder / "archive")), "previous attempt differs")
    check(previous["sources"] == pinned and (exact is None or previous == exact),
          "recheck requires the identical frozen input")
    check(same_json(evaluate(folder, info), read(folder / "summary.json")), "inconsistent previous report")
    return {p: digest(folder / p) for p in ("inputs.json", "summary.json")}


def save_or_check(file, payload, producing):
    if producing:
        with file.open("xb") as f:
            f.write(payload)
    check(not file.is_symlink() and file.read_bytes() == payload, f"changed evidence {file}")


def unit(folder, mod, g, c, info, blocked, env):
    producing = env is not None
    if producing:
        folder.mkdir()
    if blocked:
        check(not any(folder.iterdir()), f"unexpected products for blocked group {mod}")
        return dict(status="blocked", blocked=blocked, stages=[], residuals=0)
    root = folder.parents[1] / "archive"
    saved = info["attempt"]
    g = g.copy()
    if g["input"]:
        save_or_check(folder / (mod + ".lean"), (root / g["input"]).read_bytes(), producing)
        if g["role"] != "control":
            audit = checker(c, saved["groups"][c["id"]], mod, info["traversal"])
            save_or_check(folder / "Inspect.lean", audit.encode(), producing)
    else:
        g["constant"] = c["namespace"] + "." + g["name"]
        base = root / "sources" / c["id"]
        for file in base.rglob("*"):
            if file.is_file() and file.suffix in CPP:
                dest = folder / file.relative_to(base)
                if producing:
                    dest.parent.mkdir(parents=True, exist_ok=True)
                save_or_check(dest, file.read_bytes(), producing)
    path = folder / "stages.json"
    rows = [] if producing else read(path)
    if producing:
        paths = [str(folder)] + [str(folder.parent / dep) for dep in g["closure"]]
        env = dict(env, LEAN_PATH=":".join([*paths, env["LEAN_PATH"]]))
    result = dict(status="pass", stages=rows, residuals=0)
    for i, job in enumerate(commands(mod, g)):
        if producing:
            rows.append(M.execute(folder, *job, env, CLI))
        check(i < len(rows), f"missing stage {folder}/{job[0]}")
        row = rows[i]
        status = stage_result(row, job, folder, g, c)
        stage = row["stage"]
        if stage in {"proof", "link"} and not row["timeout"] and not row["returncode"]:
            result["profile_units"] = profile_units(folder / (stage + ".json"))
        if status:
            result.update(status=status, stage=stage)
            text = (folder / (stage + ".log")).read_text(errors="replace")
            result["residuals"] = len(re.findall(r"^⊢ ", text, re.M))
            break
    check(len(rows) == i + 1, f"continued after terminal outcome {folder}")
    if producing:
        write(path, rows)
    return result


def evaluate(folder, info, env=None):
    archive = folder / "archive"
    attempt = info["attempt"]
    check(files(archive / "sources") == attempt["sources"] and files(archive / "proofs") == attempt["proofs"],
          "changed archived inputs")
    cases = read(archive / "sources" / "cases.json")["cases"]
    rows = []
    if env is None:
        check(set(p.name for p in folder.iterdir()) == {c["id"] for c in cases} |
              {"inputs.json", "archive", "machine.json", "summary.json"}, "wrong case ledger")
    for c in cases:
        key = c["id"]
        case = folder / key
        if env is not None:
            case.mkdir()
        units = attempt["groups"][key]
        statuses = {}
        # JSON object key order is immaterial. Resolve the declared prerequisites.
        todo = sorted(units)
        while todo:
            mod = next((m for m in todo if set(units[m]["imports"]) <= statuses.keys()), None)
            check(mod, f"cyclic plan {key}")
            todo.remove(mod)
            g = units[mod]
            blocked = sorted(m for m in g["imports"] if statuses[m] != "pass")
            evidence = unit(case / mod, mod, g, c, info, blocked, env)
            statuses[mod] = evidence["status"]
            stages = evidence.pop("stages")
            rows.append(dict(case=key, family=c["family"], shape=c["shape"], module=mod,
                             role=g["role"], level=g.get("level"), **evidence,
                             ledger=digest(case / mod / "stages.json") if stages else None,
                             wall_s=sum(s["wall_s"] for s in stages),
                             peak_kib=max((s["peak_kib"] or 0 for s in stages), default=None),
                             artifact_bytes=sum(s.get("bytes", 0) for s in stages)))
        check({p.name for p in case.iterdir()} == set(units), f"wrong group count {key}")
        complete = all(v == ("matched control" if units[m]["role"] == "control" else "pass")
                       for m, v in statuses.items())
        for row in rows[-len(units):]:
            role = row["role"]
            row["complete_case"] = complete
            row["direct"] = role in DIRECT and row["level"] == DIRECT[role]
            row["automatic"] = complete and info["pass"] == "first" and row["direct"]
    return dict(round=read(archive / "sources" / "cases.json")["round"], mode=info["pass"],
                planned=len(cases), complete=len({r["case"] for r in rows if r["complete_case"]}),
                groups=len(rows), outcomes=dict(Counter(r["status"] for r in rows)),
                roles=dict(Counter(r["role"] for r in rows)),
                automatic_bodies=sum(r["automatic"] for r in rows if r["role"] == "body"),
                automatic_clients=sum(r["automatic"] for r in rows if r["role"] == "client"),
                wall_s=sum(r["wall_s"] for r in rows), records=rows)


def engine():
    helpers = ["framework_measure.py", "framework_stress.py", "axiom_report.py"]
    scripts = Path(M.__file__).parent
    paths = [ROOT / name for name in ("Theseus.lean", "lean-toolchain", "lake-manifest.json",
                                     "tests/LogicDependencies.lean")]
    paths += sorted((ROOT / "Theseus").rglob("*.lean"))
    return {"files": {str(p.relative_to(ROOT)): digest(p) for p in paths},
            "driver": digest(Path(__file__)), "helpers": {s: digest(scripts / s) for s in helpers},
            "cli": digest(CLI), "threads": 1, "heartbeats": M.HEARTBEATS, "timeout_s": M.SECONDS}


def run(path, folder, producing, recheck=None):
    data = attempt_keys(path)
    older = prior(recheck, data["sources"], data) if recheck else None
    mode = "recheck" if older else "assisted" if data["previous"] else "first"
    text = (ROOT / "tests/LogicDependencies.lean").read_text()
    traversal = text[text.index("private def dependencies"):text.index("/-- Coverage follows")]
    info = {"attempt": data, "pass": mode, "recheck": older, "traversal": traversal, "engine": engine()}
    check(older or data["engine"] == engine_id(info["engine"]), "engine changed after attempt freeze")
    settings = folder / "inputs.json"
    report = folder / "summary.json"
    if producing:
        folder.mkdir()
        shutil.copytree(path, folder / "archive")
        write(settings, info)
        write(folder / "machine.json", M.machine(CLI))
        env = environment()
    else:
        env = None
    check(same_json(read(settings), info) and same_json(attempt_keys(folder / "archive"), data), "wrong inputs, engine or pass")
    machine = read(folder / "machine.json")
    check(machine["cli_sha256"] == digest(CLI) and machine["stage_timeout_s"] == M.SECONDS and
          machine["pins"] == digest(ROOT / "lake-manifest.json") and same_json(machine["threads"], 1),
          "changed machine or limits")
    result = evaluate(folder, info, env)
    if producing:
        check(info["engine"] == engine() and data == attempt_keys(path), "engine or inputs changed during run")
        write(report, result)
    check(same_json(read(report), result), "inconsistent proof report")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("freeze", "prepare", "run", "check"):
        cmd = sub.add_parser(name)
        cmd.add_argument("inputs", type=Path)
        if name == "prepare":
            cmd.add_argument("proofs", type=Path)
            cmd.add_argument("--after", type=Path)
        if name in {"run", "check"}:
            cmd.add_argument("--recheck", type=Path)
            cmd.add_argument("--complete", action="store_true")
        cmd.add_argument("directory", type=Path)
    args = parser.parse_args()
    src, dest = args.inputs.resolve(), args.directory.resolve()
    check(src != dest and src not in dest.parents, "use a separate results directory")
    if args.command == "freeze":
        freeze(src, dest)
    elif args.command == "prepare":
        proofs = args.proofs.resolve()
        check(proofs != dest and proofs not in dest.parents, "use a separate attempt directory")
        prepare(src, proofs, dest, args.after)
    else:
        result = run(src, dest, args.command == "run", args.recheck)
        print(json.dumps({k: v for k, v in result.items() if k != "records"}, sort_keys=True))
        if args.complete and result["complete"] != result["planned"]:
            raise SystemExit("incomplete evaluation")


if __name__ == "__main__":
    main()
