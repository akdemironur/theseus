"""Read-only cross-check of the A, B and Both installer and verifier records."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RECIPES = HERE.parent / "packages"
GROUPS = {"A": ["A"], "B": ["B"], "Both": ["A", "B", "Both"]}
TOOLS = ["tests.framework." + m for m in ("KernelDeps", "AuditModules", "AuditParts", "PackageScope")]
PINS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/SourcePackage.lean",
        "Theseus/Frontend/Import.lean", "Theseus/Frontend/Header.lean", "Theseus/Declarations.lean",
        *(m.replace(".", "/") + ".lean" for m in TOOLS)]
ALLOWED = {
    "public": {"public"},
    "selector": {"public", "native", "selector"},
    "provider": {"public", "native", "selector", "provider"},
    "link": {"public", "native", "selector", "provider", "link"},
    "witness": {"native", "witness"},
    "result": {"public", "native", "selector", "provider", "link", "witness", "result"},
    "audit": {"public", "native", "selector", "provider", "link", "witness", "result", "audit", "tool"},
}
EXTERNAL = {"Init", "Lean", "Std", "Lake", "Iris", "Qq", "Batteries", "Theseus"}


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def encoded(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def same(got, expected, field):
    need(encoded(got) == encoded(expected), f"changed {field}")


def canonical(p):
    p = Path(p).absolute()
    need(p == p.resolve(strict=True), f"indirect path {p}")
    return p


def regular(p):
    p = canonical(p)
    need(stat.S_ISREG(p.lstat().st_mode), f"special file {p}")
    return p


def digest(p):
    with regular(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def parse(data, p):
    def unique(fields):
        obj = dict(fields)
        need(len(obj) == len(fields), f"duplicate field in {p}")
        return obj
    result = json.loads(data, object_pairs_hook=unique)
    encoded(result)
    return result


def read(p):
    return parse(regular(p).read_bytes(), p)


def exact(folder, expected):
    """Check both files and directories, including empty directories."""
    files = set(expected)
    need(len(files) == len(expected), "duplicate inventory path")
    allowed = {str(d) for p in files for d in Path(p).parents}
    pending = [canonical(folder)]
    found = set()
    while pending:
        for path in pending.pop().iterdir():
            name = str(path.relative_to(folder))
            mode = path.lstat().st_mode
            if stat.S_ISDIR(mode):
                need(name in allowed, f"unexpected directory {name}")
                pending.append(path)
            else:
                need(stat.S_ISREG(mode) and name in files, f"unexpected or special file {name}")
                found.add(name)
    need(found == files, f"missing members {sorted(files - found)}")


def units(plan):
    for part in plan["parts"]:
        for m in part["modules"]:
            yield part["role"], m, str(Path(part["root"]) / (m.replace(".", "/") + ".lean"))


def inputs(t):
    return ([t["client"]] if t["client"] else []) + t["headers"]


def recipe(name):
    plan = read(RECIPES / (name + ".json"))
    same([plan["schema"], plan["name"], plan["version"]], [1, name, 1], "recipe version")
    same(plan["needs"], [{"name": n, "version": 1} for n in GROUPS[name][:-1]], "requirements")
    return plan


def sources(plan):
    return [*plan["sources"], *(s for _, _, s in units(plan))]


def pins():
    return [[p, digest(ROOT / p)] for p in PINS]


def inventory(name, trusted=None):
    """Freeze portable expectations separately from the installed package."""
    plan = recipe(name)
    base = trusted if trusted and name in ("A", "Both") else ROOT
    return dict(plan=plan, pins=pins(), files=[[p, digest(base / p)] for p in sources(plan)])


def quoted(available, t):
    """Reconstruct first-hit traversal for the fixed quoted-header profile."""
    order = []
    def visit(s):
        need(s in available, f"absent source {s}")
        if s in order:
            return
        order.append(s)
        for line in regular(available[s]).read_text().splitlines():
            line = line.strip()
            if not line.startswith("#") or line == "#pragma once":
                continue
            match = re.fullmatch(r'#include\s+"([\w./-]+)"', line)
            need(match and ".." not in match[1].split("/"), f"unsupported directive in {s}")
            dirs = [Path(s).parent, *map(Path, t["includes"])]
            resolved = next((str(d / match[1]) for d in dirs if str(d / match[1]) in available), None)
            need(resolved, f"missing include in {s}")
            visit(resolved)
    visit(inputs(t)[0])
    same(order, inputs(t), "transitive include order for " + t["mod"])


def declarations(files, plans):
    """The selected sources have contiguous ordinary import lines at the top."""
    owner = {m: ("", "tool") for m in TOOLS}
    deps, claims, exports, used = {}, set(), set(), set()
    for p in plans:
        name = p["name"]
        available = {s: files[s] for dep in plans if dep["name"] in GROUPS[name] for s in dep["sources"]}
        for label, bucket, values in (("source", used, sources(p)), ("export", exports, p["exports"]),
                                      ("claim", claims, p["roots"] + p["controls"])):
            for value in values:
                need(value not in bucket, f"duplicate {label} {value}")
                bucket.add(value)
        for t in p["translations"]:
            quoted(available, t)
            need(t["decl"] not in claims, "translation declaration conflict")
            claims.add(t["decl"])
        same(sorted(set(p["sources"]) - {f for t in p["translations"] for f in inputs(t)}),
             [], "unused package input")
        modules = [("native", t["mod"]) for t in p["translations"]] + [(r, m) for r, m, _ in units(p)]
        for r, m in modules:
            need(m not in owner and m.split(".")[0] not in EXTERNAL, f"module collision {m}")
            owner[m] = name, r
    for p in plans:
        for role, m, source in units(p):
            text = regular(files[source]).read_text()
            imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", text, re.M)
            need(imports and text.splitlines()[:len(imports)] == ["import " + n for n in imports],
                 f"unsupported import header {m}")
            for line in text.splitlines()[len(imports):]:
                need(not re.match(r"\s*(?:(?:public|meta)\s+)*import\b", line), f"nonstandard import {m}")
            need(not re.search(r"\[\s*cpp_(?:ledger|operation|resource|initializer)\b", text),
                 f"package registration in {m}")
            deps[m] = imports
            for n in imports:
                if n.split(".")[0] in EXTERNAL:
                    continue
                need(n in owner, f"unresolved application import {n}")
                provider, r = owner[n]
                need((not provider or provider in GROUPS[p["name"]]) and r in ALLOWED[role],
                     f"forbidden import {m} -> {n}")
    return deps


def installed(project, target, expected):
    packages = canonical(project / "packages")
    names = GROUPS[target]
    same(sorted(f.name for f in packages.iterdir()), names, "installed packages")
    plans, files = [], {}
    for name in names:
        package = packages / name
        b = read(package / "bundle.json")
        plan = recipe(name)
        same(b["plan"], plan, "plan " + name)
        same(b["pins"], pins(), "engine pins " + name)
        same([p for p, _ in b["files"]], sources(plan), "source order " + name)
        same(b, expected[name], "authorized bundle " + name)
        exact(package, ["bundle.json", *("src/" + s for s in sources(plan))])
        for s, h in b["files"]:
            path = package / "src" / s
            same(digest(path), h, "installed source " + s)
            files[s] = path
        plans.append(plan)
    return plans, files, declarations(files, plans)


def native(path, unit, folder):
    """Reconstruct public metadata from files on disk, including the declaration term."""
    name = unit["decl"]
    text = regular(path).read_text()
    lines = text.splitlines()
    same(lines[:3], ["import Theseus.Declarations", "", "-- Generated by theseus import"], "native header")
    need(re.fullmatch(r"-- Clang .*clang version 22\.1\.2(?: .*)?", lines[3]), "wrong Clang version")
    flags = "-x c++ --target=x86_64-pc-linux-gnu -std=c++20 -pedantic-errors -ffp-contract=off -fno-color-diagnostics"
    same(lines[4], "-- Flags " + flags + "".join(" -I" + p for p in unit["includes"]), "ordered search flags")
    marker = f"\ndef {name}_declarations : Theseus.Declarations {name} :=\n  ⟨"
    need(text.count(marker) == 1 and text.endswith("⟩\n"), f"invalid declaration table {name}")
    declarations = text.split(marker)[1][:-2].encode()
    hashes = [f"-- {s} SHA256 {digest(folder / s)}" for s in inputs(unit)]
    signatures = hashlib.sha256(declarations).hexdigest()
    same(lines[5:7 + len(hashes)], ["-- Declarations SHA256 " + signatures,
                                  *hashes, f"def {name} : Theseus.Program :="], "native inputs " + name)
    same(re.findall(r"^import (.*)$", text, re.M), ["Theseus.Declarations"], "native visibility")
    same(re.findall(r"^def (\S+) :", text, re.M), [name, name + "_declarations"], "translation names")
    return signatures


def module_list(plan, app_only=False):
    return [t["mod"] for t in plan["translations"]] + [
        m for r, m, _ in units(plan) if r != "audit" or not app_only]


def audit_source(plans, modules):
    """Require the exact scope, owner, theorem, dependency and report checks."""
    def names(ns):
        return "[" + ",".join("`" + n for n in ns) + "]"
    code = ["import " + m for m in modules + TOOLS]
    start = "run_cmd Lean.Elab.Command.liftCoreM do"
    code += ["open Lean Theseus.Tests", "set_option maxHeartbeats 12000000", start,
             "  checkScope (← getEnv) " + names(modules)]
    for p in plans:
        claims = p["roots"] + p["controls"]
        code += [start, "  let env ← getEnv", "  let modules := " + names(module_list(p, True)),
                 "  let roots := " + names(claims), "  for r in roots do",
                 '    let some idx := env.getModuleIdxFor? r | throwError "unresolved {r}"',
                 "    unless modules.contains env.header.moduleNames[idx.toNat]! do",
                 '      throwError "foreign root {r}"',
                 '    let some (.thmInfo _) := env.checked.get.find? r | throwError "expected theorem {r}"',
                 "  checkParts env modules [] roots", *("#print axioms " + c for c in claims)]
    return "\n".join(code) + "\n"


def integrated(module):
    root = "InvokeCases.CombinedAB"
    def status(action, *names):
        return dict(root=root, schema="theseus.invoke/1", install=action,
                    declarations=[root + "." + part for part in names])
    if module == "tests.framework.invoke.Combined":
        return [status("required", "caller", "selected", "lookup", "linked", "witness")]
    if module == "tests.framework.invoke.InstallCombined":
        return [status("closed", "installed", "verified", "safe", "outcome"),
                ["Combined.Install.specAB", "Combined.Install.lifeAB", "@Combined.Install.stableAB",
                 "Eq.refl Combined.Install.lifeAB.installed.blocks[0]?",
                 "Eq.refl Combined.Install.lifeAB.installed.constantFloor", "Owner.Native.combinedAB.ops",
                 "Combined.Install.active Owner.Native.abIds.field",
                 "Combined.Install.destroyAB", "Combined.Install.declareAB"]]
    return []


def audit_text(module, source, output, universe):
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    reports, occurrences, endpoints, commands = [], [], [], []
    lines = iter(output.splitlines())
    for line in lines:
        if line.startswith(("{", "[")):
            commands.append(parse(line, module))
            continue
        if line.startswith("matched "):
            endpoints.append(line.removeprefix("matched "))
            continue
        if match := re.fullmatch(r"proof occurrence (\S+) in (\S+) also resolves in (\S+)", line):
            decl, local, resolved = match.groups()
            need(local != resolved and local in universe and
                 (resolved in universe or resolved.split(".")[0] in EXTERNAL), "bad duplicate origin")
            occurrences.append([decl, local, resolved])
            continue
        while "depends on axioms:" in line and not line.endswith("]"):
            continuation = next(lines, "")
            need(continuation.startswith(" "), "incomplete axiom record")
            line += " " + continuation.strip()
        match = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        need(match, f"unrecognized output from {module}: {line[:140]}")
        name = match[1]
        axioms = (match[2] or "").split(", ") if match[2] else []
        need(len(set(axioms)) == len(axioms) and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
             f"unexpected axioms for {name}")
        reports.append([name, axioms])
    need(len(expected) == len(reports), f"missing or extra axiom records in {module}")
    for n, (actual, _) in zip(expected, reports, strict=True):
        need(n == actual or (module != "PackageAudit" and actual.endswith("." + n)),
             f"wrong axiom declaration {actual}")
    needed = []
    if module == "tests.framework.invoke.AuditCombined":
        needed = ["InvokeCases.CombinedAB." + n for n in
                  ("outcome", "verified", "safe", "witness", "linked", "lookup", "caller", "installed")]
    same(endpoints, needed, "integrated endpoint matches")
    same(commands, integrated(module), "integrated command output")
    return dict(axioms=reports, duplicateOccurrences=occurrences, endpoints=endpoints, commands=commands)


def default_prefix():
    toolchain = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    return Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / toolchain


def search_roots(prefix):
    return [canonical(p) for p in [*(ROOT / ".lake/packages" / n / ".lake/build/lib/lean"
                                      for n in ("Qq", "batteries", "iris/Iris")),
                                   ROOT / ".lake/build/lib/lean", prefix / "lib/lean"]]


def schedule(plans, selection):
    """Yield role, job ID, exact command, local visibility and relative artifact."""
    public, normal = ["proofs"], ["proofs", "native"]
    full = normal + ["witness"]

    def compile_job(role, m, root, dest, visible):
        leaf = m.replace(".", "/")
        obj = f"{dest}/{leaf}.olean"
        return role, m, "lean", ["-j1", "-R", root, "-o", obj, f"{root}/{leaf}.lean"], visible, obj

    def phase(role, visible):
        for p in plans:
            for g in p["parts"]:
                if g["role"] == role:
                    for m in g["modules"]:
                        yield compile_job(role, m, g["root"], "witness" if role == "witness" else "proofs", visible)

    yield from phase("public", public)
    for p in plans:
        for t in p["translations"]:
            m = t["mod"]
            src = f"native/{m}.lean"
            mode = ["--link", t["headers"][0]] if t["client"] else ["--library"]
            args = ["import", inputs(t)[0], src, "--name", t["decl"], *mode, "--declarations",
                    *(a for d in t["includes"] for a in ("--include", d))]
            for action, tail in (("write", ["--write"]), ("check", [])):
                yield action, action + "-" + m, str(ROOT / ".lake/build/bin/theseus"), args + tail, [], src
            yield compile_job("native", m, "native", "native", [])
    yield from phase("selector", normal)
    if selection:
        return
    yield from phase("provider", normal)
    yield from phase("link", normal)
    yield from phase("witness", ["native", "witness"])
    yield from phase("result", full)
    for m in TOOLS:
        yield compile_job("tool", m, ".", "proofs", public)
    yield from phase("audit", full)
    yield compile_job("scope", "PackageAudit", ".", "proofs", full)
    replay = ["PackageAudit", *(m for p in plans for m in module_list(p)), *TOOLS]
    yield "replay", "replay", "leanchecker", ["-v", *replay], full, None


def check_logs(out, roots, plans, deps, selection, members):
    modules = [m for p in plans for m in module_list(p)]
    for m in [*modules, *TOOLS, "PackageAudit"]:
        obj = m.replace(".", "/") + ".olean"
        need(not any(os.path.lexists(p / obj) for p in roots), f"shadowed Lake module {m}")
    tables = {t["mod"]: t for p in plans for t in p["translations"]}
    compiled, logs, stats, audit, signatures = {}, {}, Counter(), {}, {}
    last = 0
    replayed = []
    for role, job, cmd, args, local, artifact in schedule(plans, selection):
        log = out / "logs" / job
        names = ["command.json", "status.json", "stdout", "stderr"]
        members.update(f"logs/{job}/{n}" for n in names)
        if artifact:
            members.add(artifact)
        if cmd == "lean":
            args[4] = str(out / artifact)
        search = [*(out / s for s in local), *roots]
        same(read(log / names[0]), dict(cmd=cmd, args=args, cwd=str(out), LEAN_PATH=os.pathsep.join(map(str, search))),
             "invocation or visibility for " + job)
        status = read(log / names[1])
        start, end = status["startMs"], status["endMs"]
        need(type(start) is type(end) is int and 0 < start <= end and start >= last, f"invalid order at {job}")
        last = end
        sha = digest(out / artifact) if artifact else None
        same(status, dict(exit=0, sha256=sha, startMs=start, endMs=end, elapsedMs=end-start), "status " + job)
        need(not regular(log / "stderr").read_bytes(), f"diagnostic at {job}")
        text = regular(log / "stdout").read_text()
        if role in ("write", "check"):
            t = tables[job.split("-", 1)[1]]
            same(text, f"Checked {inputs(t)[0]} as {t['decl']} in {artifact}\n", "native acknowledgement")
            if role == "check":
                sig = native(out / artifact, t, out)
                key = t["headers"][0], *t["includes"]
                same(signatures.setdefault(key, sig), sig, "header / client declarations")
        elif role == "replay":
            replayed = args[1:]
            need(set(compiled) == set(replayed) and len(compiled) == len(replayed), "incomplete replay plan")
            need(Counter(text.splitlines()) == Counter(f"replaying {m}" for m in replayed),
                 "incomplete or extra kernel replay")
        else:
            source = regular(out / args[-1]).read_text()
            imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", source, re.M)
            if job in deps:
                same(imports, deps[job], "copied import list")
            for imp in imports:
                if imp.split(".")[0] not in EXTERNAL:
                    need(imp in compiled and compiled[imp] in local, f"invisible or late import {job} -> {imp}")
            need(job not in compiled, f"duplicate compile {job}")
            with (out / artifact).open("rb") as f:
                header = f.read(16)
            need(header.startswith(b"olean") and header[7:].startswith(b"4.37.1\0"), f"invalid object {job}")
            compiled[job] = artifact.split("/")[0]
            audit[job] = audit_text(job, source, text, set(modules))
        need(job not in logs, f"duplicate invocation {job}")
        logs[job] = dict(role=role, files={n: digest(log / n) for n in names}, artifact=artifact,
                         sha256=sha, startMs=start, endMs=end)
        stats[role] += end-start
    return dict(invocations=logs, totalChildMs=dict(stats), modules=compiled, replay=replayed, audit=audit)


def check_output(out, prefix, plans, files, imports, expected, selection):
    members = {"inputs.json", "lean-toolchain", "lakefile.toml", "lake-manifest.json", *files}
    same(read(out / "inputs.json"), [expected[p["name"]] for p in plans], "ordered inputs")
    same(digest(out / "lean-toolchain"), digest(ROOT / "lean-toolchain"), "Lean toolchain")
    same(regular(out / "lakefile.toml").read_text(), 'name = "consumer"\n', "consumer")
    same(read(out / "lake-manifest.json"), dict(version="1.3.0", packagesDir=".lake/packages", packages=[],
          name="consumer", lakeDir=".lake", fixedToolchain=False), "consumer Lake manifest")
    for path, original in files.items():
        same(digest(out / path), digest(original), "copied source " + path)
    if not selection:
        members.update(["PackageAudit.lean", "verified.json"])
        for tool in TOOLS:
            src = tool.replace(".", "/") + ".lean"
            members.add(src)
            same(digest(out / src), digest(ROOT / src), tool)
        modules = [m for p in plans for m in module_list(p)]
        same(regular(out / "PackageAudit.lean").read_text(), audit_source(plans, modules), "generated audit")
        same(read(out / "verified.json"), [n for p in plans for n in p["roots"] + p["controls"]],
             "verified claims")
    report = check_logs(out, search_roots(prefix), plans, imports, selection, members)
    exact(out, members)
    report["inventory"] = {path: digest(out / path) for path in sorted(members)}
    report["coverage"] = dict(compiled=len(report["modules"]), replayAcknowledgements=len(report["replay"]),
                              individuallyFresh=False, newBodyCredits=0,
                              measuredClaims=0 if selection else len(read(out / "verified.json")))
    return report


def expectations(target, trusted=None, frozen=None):
    if frozen:
        data = read(frozen)
        same([data["schema"], data["target"], sorted(data["inventory"])],
             ["theseus-source-inputs-1", target, GROUPS[target]], "source snapshot")
        return data["inventory"]
    return {name: inventory(name, trusted) for name in GROUPS[target]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("freeze", "installed", "select", "verify"))
    parser.add_argument("target", choices=GROUPS)
    parser.add_argument("project", nargs="?", type=canonical)
    parser.add_argument("output", nargs="?", type=canonical)
    parser.add_argument("--prefix", type=canonical, default=default_prefix())
    auth = parser.add_mutually_exclusive_group()
    auth.add_argument("--trusted-source", type=canonical,
                      help="authorized source root for the complete A and Both inputs")
    auth.add_argument("--frozen", type=regular, help="independently retained source inventory")
    args = parser.parse_args()
    if args.action == "freeze":
        if args.project or args.output or args.frozen:
            parser.error("freeze TARGET [--trusted-source DIR]")
    elif not args.project or bool(args.output) != (args.action in ("select", "verify")):
        parser.error("installed TARGET PROJECT, or select/verify TARGET PROJECT OUTPUT")
    if args.trusted_source:
        for p in (args.project, args.output):
            if p:
                need(not p.is_relative_to(args.trusted_source) and not args.trusted_source.is_relative_to(p),
                     "keep the trusted source separate from consumer data")
    target = args.target
    expected = expectations(target, args.trusted_source, args.frozen)
    if args.action == "freeze":
        print(encoded(dict(schema="theseus-source-inputs-1", target=target, inventory=expected)).decode())
        return
    plans, files, imports = installed(args.project, target, expected)
    report = dict(schema="theseus-package-audit-1", target=target, action=args.action, imports=imports,
                  sources={s: digest(f) for s, f in files.items()},
                  bundlePins={k: hashlib.sha256(encoded(v)).hexdigest() for k, v in expected.items()})
    if args.output:
        report.update(check_output(args.output, args.prefix, plans, files, imports, expected, args.action == "select"))
        if args.action == "verify":
            report["claims"] = read(args.output / "verified.json")
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, IndexError) as exc:
        sys.exit(f"package audit failed: {exc}")
