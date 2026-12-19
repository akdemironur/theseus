"""Data-only supplement for paired generated proof archives. Run from the project root."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
import json
from pathlib import Path

import framework_replay as replay
from framework_replay import digest, read, require
from framework_measure import WORD, strip_comments

PIN = "ed07647d203fb69c2442406c94fde555723fd906f13add75a5863a17be39e1bd"
SEEDS = ("20261218", "8731209", "20261219")
GROUPS = {
    "scalar": replay.SCALARS,
    "guard": ("guard",), "reverse": ("reverse",), "search": ("search",), "fifo": ("fifo",),
    "selected": ("queue", "ring", "unique", "list", "history", "mini", "dynamic", "refarray"),
}
EXTRA = {
    "queue": "borrowed_clients", "ring": "circular_clients",
    "unique": "automatic_owner", "list": "automatic_owner",
    "history": "history_clients", "mini": "history_clients",
    "dynamic": "array_clients", "refarray": "array_clients",
    "guard": "guard_comparison automatic_guard", "reverse": "range_clients range_proofs",
    "search": "search_launch search_clients", "fifo": "fifo_launch",
    **{name: "scalar_comparison" for name in replay.SCALARS},
}
GUARD = """Programs GuardModel Witnesses GuardSpec RestoreMain RestoreClient GuardLifecycle
           GuardBorrow GuardExit Guard GuardFrames GuardIris GuardLink GuardActions RestoreVerified"""
DEPENDENCIES = "tests/LogicDependencies.lean"
SLICES = {
    "visit": ("private def dependencies", "/-- A public tactic"),
    "barrier": ("/-- A public tactic", "/-- Coverage follows"),
}


def recipes(arm):
    """Whole source units, except the two disjoint pieces of the common audit traversal."""
    for family in replay.TARGETS:
        base = "scalar" if family in ("reference", "branch", "framed") else family
        codes = ["proof_" + base]
        if family == "history":
            codes.append("proof_mini")
        files = {
            "fuzz/proof_campaign.py": "mixed_driver", "fuzz/examples/proofs.rs": "typed_driver",
            "fuzz/native.rs": "native_support", DEPENDENCIES + "#visit": "audit_template",
        }
        if family == "guard":
            files["tests/fixtures/logic/restore.cpp"] = "cpp_template"
            files["fuzz/GuardCut.lean"] = "family_template"
        if family in ("reverse", "fifo"):
            cpp = "reverse" if family == "reverse" else "parallel"
            files[f"examples/library/{cpp}.cpp"] = "cpp_template"
        if arm == "launch":
            files["fuzz/ProofAudit.lean"] = "audit_template"
            if family != "fifo":
                files["fuzz/Normal.lean"] = "witness_template"
            if family == "guard":
                for name in GUARD.split():
                    files[f"Theseus/Logic/{name}.lean"] = "borrowed_lean"
        else:
            for name in ("framework_campaign", "comparison_cases", "source_views"):
                files[f"fuzz/{name}.py"] = "mixed_driver"
            codes += EXTRA[family].split()
            if family in GROUPS["selected"]:
                files["fuzz/selected_clients.py"] = "mixed_driver"
            if family in ("reverse", "guard", "queue", "ring"):
                files[DEPENDENCIES + "#barrier"] = "audit_template"
            if family in replay.SCALARS:
                files["fuzz/Normal.lean"] = "witness_template"
            if family == "reverse":
                files["tests/framework_range.py"] = "family_driver"
                files["Theseus/Applications/ReverseNative.lean"] = "borrowed_lean"
            if family == "guard":
                files["Theseus/Logic/RestoreMain.lean"] = "borrowed_lean"
                for name in "RecoverContracts RecoverActivated RecoverLifecycle RecoverProvider".split():
                    files[f"Theseus/Applications/{name}.lean"] = "borrowed_lean"
            templates = {
                "guard": "CutScope CutMode CutThrough CutRoute CutApi CutImplementation",
                "fifo": "FifoContract FifoOpen FifoUse",
                "refarray": "BorrowArguments", "dynamic": "DynamicArguments",
            }
            for name in templates.get(family, "").split():
                files[f"fuzz/{name}.lean"] = "family_template"
        files.update({f"fuzz/{name}.py": "family_driver" for name in codes})
        yield family, files


def measure(raw, suffix):
    text = raw.decode("utf-8")
    return dict(sha256=sha256(raw).hexdigest(), lines=len(text.splitlines()), bytes=len(raw),
                tokens=len(WORD.findall(strip_comments(text, suffix))))


def catalog(root, arm, pins):
    entries, paths = {}, {}
    for family, units in recipes(arm):
        paths[family] = sorted(units)
        for key, role in units.items():
            if key in entries:
                require(entries[key]["role"] == role, f"conflicting role for {key}")
                continue
            name, _, piece = key.partition("#")
            path = root / name
            h = digest(path)
            if pins is not None and path.suffix != ".cpp":
                require(pins[name] == h, f"changed campaign source {name}")
            raw = path.read_bytes()
            if piece:
                a, b = SLICES[piece]
                raw = raw[raw.index(a.encode()):raw.index(b.encode())]
                require(raw, f"empty traversal {piece}")
            entries[key] = dict(measure(raw, path.suffix), role=role, whole_sha256=h)
    return entries, paths


def totals(values):
    records = list(values)
    return dict(files=len(records), **{k: sum(r[k] for r in records) for k in ("lines", "tokens", "bytes")})


def unique(values):
    return list({r["sha256"]: r for r in values}.values())


def breakdown(records):
    return {role: totals(r for r in records if r["role"] == role)
            for role in sorted({r["role"] for r in records})}


def generated_role(name):
    if name in ("Program", "ImplementationInput"):
        return "translation"
    if name in ("Audit", "Checks", "Comparison", "Final", "BodyAudit", "LinkAudit", "LegacyData"):
        return "audit_and_comparison"
    if name == "Witness":
        return "witness"
    if name in ("Link", "Linked"):
        return "link"
    if name == "FifoContract":
        return "contract_and_tactic"
    if name in ("Facts", "Arguments", "RecoverContracts"):
        return "contract_or_facts"
    if name == "Client":
        return "legacy_mixed"
    if name in ("Use", "Caller", "Trace") or name.endswith(("Open", "Use")):
        return "open_or_client"
    require(name in replay.PROVIDER.split() + ["Body", "Increment", "GuardFamily"],
            f"unclassified generated module {name}")
    return "provider"


def output(root, label, row, arm, modules, originals):
    """Use the exact positive inventory. Keep embedded translations as a subset, never added."""
    keys = []
    translation = root / row["directory"] / "Program.lean"
    if arm == "launch":
        digest(translation)
    embedded = translation.read_bytes() if arm == "launch" else None
    for mod, entry in row["files"].items():
        rel = Path(entry["directory"]) / f"{mod}.lean"
        key = f"{label}/{rel}"
        keys.append(key)
        if key not in modules:
            raw = (root / rel).read_bytes()
            data = dict(measure(raw, ".lean"), role=generated_role(mod))
            data["copy_of"] = originals.get(data["sha256"])
            if embedded and embedded in raw:
                require(raw.count(embedded) == 1, f"repeated translation in {key}")
                data["embedded"] = measure(embedded, ".lean")
            modules[key] = data
        require(modules[key]["sha256"] == entry["source_sha256"], f"changed generated source {key}")
    require(sum("embedded" in modules[k] for k in keys) == int(arm == "launch"),
            f"{label}: translation not embedded exactly once")
    return sorted(keys)


def summarize(rows, modules, sources, paths):
    expanded = [k for row in rows for k in row["modules"]]
    files = [modules[k] for k in sorted(set(expanded))]
    source_paths = sorted({p for row in rows for p in paths[row["family"]]})
    authored = unique(sources[k] for k in source_paths)
    translations = [d.get("embedded", d) for d in files if "embedded" in d or d["role"] == "translation"]
    cpp = [row["cpp"] for row in rows]
    return dict(cases=len(rows), distinct_cpp=len(unique(cpp)), cpp=totals(cpp), cpp_unique=totals(unique(cpp)),
                excluded_controls=sum(len(row["excluded"]) for row in rows),
                source_units=source_paths, emitters=totals(authored), emitter_roles=breakdown(authored),
                uses=totals(modules[k] for k in expanded), generated=totals(files),
                generated_roles=breakdown(files), distinct=totals(unique(files)),
                translation_subset=totals(translations), literal_copy_subset=totals(f for f in files if f["copy_of"]))


def validate_prediction(base, label, record, expected, source):
    family, point = record["family"], record["point"]
    if label in SEEDS:
        data = read(base / "manifest.json")
        require(data["versions"]["api"] == digest(source / "docs/LogicVersion.sha256"), "launch API mismatch")
        spec = sha256(json.dumps(data["spec"], sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        structure = sha256(data["structure"].encode()).hexdigest()
    elif label == "selected":
        data = read(base / "selection.json")
        spec, structure = data["spec"], data["structure"]
    else:
        data = read(base / "result.json")
        spec, structure = data["spec_sha256"], data["structure_sha256"]
    require((spec, structure) == expected[family, point], f"changed prediction for {family} {point}")


def arm_report(kind, roots, source, pins, checks, expected):
    emitters, paths = catalog(source, kind, pins)
    originals = {v["sha256"]: k for k, v in emitters.items()}
    archives, rows, modules = {}, [], {}
    for label, path in roots.items():
        root = path.resolve()
        header, jobs = replay.case_plan(root)
        require(header["kind"] == kind, f"wrong arm for {label}")
        del header["input"]
        if checks is not None:
            report = checks.pop(root)
            header["replay_sha256"] = report["digest"]
            records = report["rows"]  # replay.validated already matched the exact input files
        else:
            records = [dict(job, **replay.files(root, job, kind)) for job in jobs]
        archives[label] = header
        for record in records:
            family, point = record["family"], record["point"]
            if kind == "framework":
                require(family in GROUPS[label], f"misrouted {family}")
            else:
                seed = "20261219" if point.startswith("edge-") else point.split(":")[0]
                require(seed == label, f"{point} in wrong seed archive {label}")
            validate_prediction(root / record["directory"], label, record, expected, source)
            keys = output(root, label, record, kind, modules, originals)
            base = root / record["directory"]
            cpp = measure((base / "case.cpp").read_bytes(), ".cpp")
            require(cpp["sha256"] == record["source_sha256"], f"changed C++ for {point}")
            outside = {str(p.relative_to(base)): digest(p) for p in sorted(base.rglob("*.lean"))
                       if f"{label}/{p.relative_to(root)}" not in keys and p != base / "Program.lean"}
            require(set(outside) <= {"Wrong.lean", "Ambiguous.lean", "Duplicate.lean",
                                     "Capacity.lean", "Missing.lean"}, f"unclassified output {outside}")
            rows.append(dict(family=family, point=point, case=record["case"], cpp=cpp, excluded=outside,
                             source_sha256=record["source_sha256"], record_sha256=record["record_sha256"],
                             archive=label, directory=record["directory"], modules=keys,
                             generated=totals(modules[k] for k in keys),
                             emitters=totals(unique(emitters[p] for p in paths[family]))))
    coverage = replay.coverage(rows)
    require(coverage["full"], f"incomplete {kind} pairing {coverage}")
    summary = summarize(rows, modules, emitters, paths)
    require(summary["uses"]["files"] == (856 if kind == "launch" else 2144), "unexpected uses")
    families = {f: summarize([r for r in rows if r["family"] == f], modules, emitters, paths)
                for f in sorted(paths)}
    return dict(archives=archives, coverage=coverage, rows=rows, modules=modules, sources=emitters,
                families=families, totals=summary)


def one_dir(group):
    found = [p for p in group.iterdir() if p.is_dir()]
    require(len(found) == 1 and not found[0].is_symlink(), f"ambiguous archive {group}")
    return found[0]


def compute(args):
    require(digest(replay.MANIFEST) == PIN, "wrong draw manifest")
    frozen = read(args.campaign / "inputs.json")
    require(frozen["files"]["verification/draws.tsv"] == PIN and
            all(frozen[k] is None for k in ("point", "seed", "tests")), "need a frozen campaign")
    summary = read(args.campaign / "report.json")
    require(summary["complete_frozen"] and summary["totals"]["passed"] == summary["planned"] == 309,
            "campaign incomplete")
    checks = None
    if args.checked:
        require(args.legacy_source.resolve() == args.framework_source.resolve() == replay.ROOT,
                "acceptance replay needs both generator paths from the same detached checkout")
        checks = {}
        for directory in args.checked:
            data = replay.validated(directory)
            root = Path(data["input"])
            require(root not in checks, "duplicate replay")
            checks[root] = dict(rows=data["rows"], digest=digest(directory / "summary.json"))
    with replay.MANIFEST.open() as stream:
        expected = {(r["family"], ("edge-" if r["kind"] == "edge" else r["seed"] + ":") + r["index"]):
                    (r["spec_sha256"], r["structure_sha256"]) for r in csv.DictReader(stream, delimiter="\t")}
    roots = {label: one_dir(args.campaign / label) for label in GROUPS}
    launch = dict(zip(SEEDS, args.legacy, strict=True))
    old = arm_report("launch", launch, args.legacy_source, frozen["files"] if checks else None, checks, expected)
    new = arm_report("framework", roots, args.framework_source, frozen["files"], checks, expected)
    require(not checks and new["coverage"]["by_family"] == summary["families"], "campaign mismatch")
    all_sources = unique(list(old["sources"].values()) + list(new["sources"].values()))
    prior = {r["sha256"] for r in old["sources"].values()}
    additional = totals(r for r in all_sources if r["sha256"] not in prior)
    return dict(schema=1, manifest=PIN, replay_bound=args.checked is not None, launch=old, framework=new,
                inputs_sha256=digest(args.campaign / "inputs.json"), report_sha256=digest(args.campaign / "report.json"),
                combined_emitters=totals(all_sources), additional_emitters=additional)


def validate(expected, saved):
    require(json.dumps(expected, sort_keys=True) == json.dumps(saved, sort_keys=True),
            "stale or inconsistent emitter inventory")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("write", "check"))
    cli.add_argument("output", type=Path)
    cli.add_argument("--legacy", nargs=3, type=Path, required=True, metavar=SEEDS)
    cli.add_argument("--campaign", type=Path, required=True)
    cli.add_argument("--legacy-source", type=Path, default=Path.cwd())
    cli.add_argument("--framework-source", type=Path, default=Path.cwd())
    cli.add_argument("--checked", type=Path, nargs=9, help="all nine case replay reports")
    args = cli.parse_args()
    data = compute(args)
    if args.mode == "write":
        with args.output.open("x") as stream:
            json.dump(data, stream, sort_keys=True, indent=2)
            stream.write("\n")
    else:
        require(not args.output.is_symlink(), "indirect inventory")
        validate(data, read(args.output))
    print(json.dumps(dict(replay_bound=data["replay_bound"],
                          **{k: data[k]["totals"] for k in ("launch", "framework")},
                          combined_emitters=data["combined_emitters"], additional_emitters=data["additional_emitters"]),
                     sort_keys=True))


if __name__ == "__main__":
    main()
