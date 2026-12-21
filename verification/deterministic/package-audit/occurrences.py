"""Read one Occurrences.lean report against an existing A, B or Both output.

Run with python3 -I -B occurrences.py TARGET OUTPUT REPORT.json. No compiler,
package command or replay is run. Keep the observer and execution records
independently authenticated. Python does not decode proof terms from oleans.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
from check import digest, need, read, regular, same

FIELDS = set("index name kind unsafe partial hasValue origin originIndex identical "
             "owners matches prior disposition check".split())
KINDS = {"theorem", "definition", "opaque", "inductive", "constructor", "recursor"}


def reference(target, output):
    """Recover package, role, artifact, direct imports and replay scope without the observer."""
    out = c.canonical(output)
    bundles = [c.inventory(n) for n in c.GROUPS[target]]
    same(read(out / "inputs.json"), bundles, "current package inputs")
    plans = [b["plan"] for b in bundles]
    claims = {n: p["name"] for p in plans for n in p["roots"] + p["controls"]}
    same(read(out / "verified.json"), list(claims), "claims")
    packages = {m: p["name"] for p in plans for m in c.module_list(p)}
    translations = {t["mod"]: t["decl"] for p in plans for t in p["translations"]}
    sources = {s: h for b in bundles for s, h in b["files"] + b["pins"]}
    audit = c.audit_source(plans, list(packages))
    same(regular(out / "PackageAudit.lean").read_text(), audit, "package audit")
    scope = c.audit_text("PackageAudit", audit,
                         regular(out / "logs/PackageAudit/stdout").read_text(), set(packages))
    roots = c.search_roots(c.default_prefix())
    modules, files, claim_modules = {}, defaultdict(list), {}
    for role, name, cmd, args, local, obj in c.schedule(plans, False):
        if cmd not in ("lean", "leanchecker"):
            continue
        log = out / "logs" / name
        if obj:
            args[4] = str(out / obj)
        path = os.pathsep.join(map(str, [*(out / d for d in local), *roots]))
        same(read(log / "command.json"), dict(cmd=cmd, args=args, cwd=str(out), LEAN_PATH=path),
             "role or visibility " + name)
        status = read(log / "status.json")
        sha = digest(out / obj) if obj else None
        same([status["exit"], status["sha256"], regular(log / "stderr").read_text()],
             [0, sha, ""], "artifact or status " + name)
        if cmd == "leanchecker":
            order = args[1:]
            same(sorted(order), sorted(modules), "replay request")
            same(Counter(regular(log / "stdout").read_text().splitlines()),
                 Counter("replaying " + m for m in order), "replay acknowledgements")
            continue
        src = out / args[-1]
        if role == "native":
            imports = ["Theseus.Declarations"]
            files["native"].append(src.name)
        else:
            if role != "scope":
                same(digest(src), sources[str(src.relative_to(out))], "module source " + name)
            source = regular(src).read_text()
            imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", source, re.M)
            if role == "result":
                namespace, = re.findall(r"^namespace ([\w.]+)$", source, re.M)
                declared = [namespace + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M)]
            elif c.integrated(name):
                events = c.audit_text(name, source, regular(log / "stdout").read_text(), set(packages))
                declared = events["commands"][0]["declarations"]
            else:
                declared = []
            for n in declared:
                if n in claims:
                    need(n not in claim_modules and claims[n] == packages[name], "claim source " + n)
                    claim_modules[n] = name
        folder, leaf = obj.split("/", 1)
        files[folder].append(leaf)
        need(not any(os.path.lexists(r / leaf) for r in roots), "shadowed module " + name)
        for dep in imports:
            if dep.split(".")[0] not in c.EXTERNAL:
                need(dep in modules and (role not in c.ALLOWED or
                     modules[dep]["role"] in c.ALLOWED[role]), f"forbidden import {name} -> {dep}")
        modules[name] = dict(role=role, package=packages.get(name), file=str(out / obj),
                             sha256=sha, imports=["Init", "Init", *imports])
    for folder, members in files.items():
        c.exact(out / folder, members)
    same(sorted(claim_modules), sorted(claims), "claim source inventory")
    return dict(output=str(out), target=target, order=order, modules=modules, claims=claim_modules,
                translations=translations, duplicates=scope["duplicateOccurrences"])


def local_order(modules, root):
    """Project private import postorder onto the package and verification modules."""
    seen, order = set(), []

    def visit(name):
        if name in seen or name not in modules:
            return
        seen.add(name)
        for child in modules[name]["imports"]:
            visit(child)
        order.append(name)
    visit(root)
    return order


def disposition(row):
    if row["unsafe"]:
        return "skip-unsafe"
    if row["partial"]:
        return "skip-partial"
    if row["prior"] is not None:
        return "skip-duplicate"
    return row["kind"] if row["kind"] in ("constructor", "recursor") else "submit"


def owner_list(rows, modules, field):
    need(type(rows) is list and rows, "missing " + field)
    names = []
    for pair in rows:
        need(type(pair) is list and len(pair) == 2, "bad " + field)
        m, i = pair
        need(type(m) is str and (m in modules or m.split(".")[0] in c.EXTERNAL)
             and type(i) is int and i >= 0 and m not in names, "invalid owner in " + field)
        names.append(m)
    return names


def verify(data, ref):
    modules, order = ref["modules"], ref["order"]
    same(sorted(data), ["modules", "ordinaryCredits", "output", "schema"], "observer fields")
    same([data["schema"], data["output"], data["ordinaryCredits"]],
         ["theseus.package.occurrences/1", ref["output"], 0], "observer identity or credits")
    rows = data["modules"]
    same([m["module"] for m in rows], order, "ordered module coverage")
    all_names, counts, totals, skipped = defaultdict(dict), {}, Counter(), []
    for obj in rows:
        m, cs = obj["module"], obj["constants"]
        need(type(cs) is list, "constants " + m)
        info = modules[m]
        need(cs or info["role"] in ("scope", "audit"), "empty payload " + m)
        same({k: v for k, v in obj.items() if k != "constants"},
             dict(module=m, file=info["file"], sha256=info["sha256"],
                  imports=info["imports"], numConstants=len(cs)), "module metadata " + m)
        counts[m] = Counter()
        for i, row in enumerate(cs):
            need(type(row) is dict and set(row) == FIELDS, "constant fields " + m)
            name, kind = row["name"], row["kind"]
            need(type(name) is str and name and m not in all_names[name], "duplicate or empty name " + m)
            same(row["index"], i, "index " + name)
            need(kind in KINDS and all(type(row[k]) is bool for k in ("unsafe", "partial", "identical")),
                 "invalid flags " + name)
            need((not row["partial"] or kind == "definition" and not row["unsafe"]) and
                 (not row["unsafe"] or kind != "theorem"), "invalid safety class " + name)
            same(row["hasValue"], kind in ("definition", "theorem", "opaque"), "value " + name)
            same(row["disposition"], disposition(row), "disposition " + name)
            if row["disposition"].startswith("skip-"):
                skipped.append(dict(module=m, role=info["role"], **row))
            counts[m][row["disposition"]] += 1
            all_names[name][m] = row
        totals.update(counts[m])
    base = {m: local_order(modules, m)[:-1] for m in modules}
    full = [*base["PackageAudit"], "PackageAudit"]
    same(sorted(full), sorted(order), "aggregate scope")
    seen, repeats, nonorigin = {}, [], []
    for name, group in all_names.items():
        first = next(iter(group.values()))
        owners, matches = first["owners"], first["matches"]
        names = owner_list(owners, modules, "owners")
        owner_list(matches, modules, "matches")
        same([a for a in owners if a[0] in modules],
             [[m, group[m]["index"]] for m in full if m in group], "owner coverage " + name)
        same(matches, [a for a in owners if a in matches], "payload matches " + name)
        same(matches[-1], owners[-1], "resolved payload " + name)
        for m, i in owners:
            need(seen.setdefault((m, i), name) == name, "owner index collision " + name)
        duplicate = len(owners) > 1
        for m, row in group.items():
            same([row["owners"], row["matches"], [row["origin"], row["originIndex"]],
                  row["identical"], row["check"]],
                 [owners, matches, owners[0], [m, row["index"]] in matches,
                  "duplicate-checked" if duplicate else "metadata"], "resolution " + name)
            prior = row["prior"]
            local = [n for n in base[m] if n in group]
            if prior is None or prior in modules:
                same(prior, local[0] if local else None, "isolated prior " + name)
            else:
                need(prior in names, "unknown external prior " + name)
            if duplicate:
                need(row["kind"] == "theorem" and not row["unsafe"] and not row["partial"],
                     "ineligible duplicate " + name)
                if m != names[0] and modules[m]["role"] not in ("scope", "audit", "tool"):
                    nonorigin.append([name, m, names[0]])
                repeats.append(dict(module=m, role=modules[m]["role"], **row))
    same(sorted(nonorigin), sorted(ref["duplicates"]), "aggregate audit duplicate occurrences")
    claims = {}
    for name, expected in ref["claims"].items():
        group = all_names[name]
        need(len(group) == 1, "claim coverage " + name)
        m, row = next(iter(group.items()))
        info = modules[m]
        need(m == expected and row["kind"] == "theorem" and len(row["owners"]) == 1
             and row["disposition"] == "submit",
             "claim identity " + name)
        claims[name] = [m, row["index"], info["role"]]
    for m, root in ref["translations"].items():
        for name in (root, root + "_declarations"):
            need(list(all_names[name]) == [m] and all_names[name][m]["kind"] == "definition"
                 and all_names[name][m]["disposition"] == "submit",
                 "translation identity " + name)
    return dict(schema="theseus.package.occurrence-audit/1", target=ref["target"], output=ref["output"],
                modules=[dict(module=m, **modules[m], numConstants=counts[m].total(),
                              dispositions=counts[m]) for m in order],
                claims=claims, repeatedOccurrences=repeats, skippedOccurrences=skipped, dispositions=totals,
                occurrences=totals.total(), moduleAcknowledgements=len(order),
                duplicateChecks=len(repeats), ordinaryCredits=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=c.GROUPS)
    parser.add_argument("output", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    raw = regular(args.report).read_bytes()
    result = verify(c.parse(raw, args.report), reference(args.target, args.output))
    print(c.encoded(dict(result, observationSha256=hashlib.sha256(raw).hexdigest())).decode())


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
        sys.exit(f"occurrence audit failed: {exc}")
