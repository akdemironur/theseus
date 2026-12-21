"""Measure one checked development sample and replay just its new modules."""
import argparse
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
from check import HERE, ROOT, require

sys.path.insert(0, str(ROOT / "scripts"))
import framework_replay as replay


def layout(axis, arm):
    main = "provider" if axis == "branches" else "caller"
    owners = {"Proof": [main], "Link": ["header", "linked", "safe"],
              "Witness": ["witness"], "Audit": ["exactResult", "wrong"]}
    if axis == "branches":
        owners["Caller"] = ["caller"]
    if axis == "prefix":
        owners["Link"].append("unique")
        owners["Audit"].extend(["exactTrace", "reachable", "wrongOrder"])
    plans = dict(calls="QueuePlan", live="QueuePlan", branches="BranchPlan", prefix="PrefixPlan")
    targets = sorted([*owners, "Library", "Program"] + ([plans[axis]] if arm == "lazy" else []))
    support = ["CompositionMode", "tests.framework.KernelDeps"] if axis == "prefix" else []
    return targets, support, {f"Stress.{r}": m for m in owners for r in owners[m]}


def object_path(folder, name):
    return folder / (name.replace(".", "/") + ".olean")


def scan(lines, expected, objects):
    # Work from the submitted payloads, independent of global name resolution.
    require(len(lines) == len(objects), "wrong module count")
    rows, counts = {}, {}
    for line, (name, path) in zip(lines, objects.items(), strict=True):
        mod = json.loads(line)
        require(mod["path"] == str(path) and mod["declarations"], "empty or crossed module")
        counts[name] = dict(constants=len(mod["declarations"]), imports=mod["imports"],
                            bytes=path.stat().st_size, sha256=replay.digest(path))
        for entry in mod["declarations"]:
            key = entry["name"]
            if key in expected:
                require(name == expected[key] and key not in rows, "wrong or repeated owner " + key)
                require(entry["theorem"] and entry["body"] is not None, "missing theorem " + key)
                for part in [entry["type"], entry["body"]]:
                    info = part["expanded"]
                    require(0 < part["distinct"] <= info["nodes"] and
                            0 <= info["binders"] < info["depth"] <= info["nodes"], "invalid term size")
                rows[key] = entry
    require(rows.keys() == expected.keys(), "incomplete theorem inventory")
    return rows, counts


def resolve(lines, folder, local):
    resolved = {}
    for line in lines:
        name, raw = line.split("\t")
        path = Path(raw)
        require(name not in resolved and path.is_file(), "ambiguous import " + name)
        require(path.is_relative_to(folder) == (name in local), "unexpected local import " + name)
        if name in local:
            require(path == object_path(folder, name), "shadowed " + name)
        resolved[name] = path
    require(set(local) <= resolved.keys(), "missing local imports")
    return resolved


def run(args, dest):
    folder = args.out.resolve()
    require(Path.cwd() == ROOT and not dest.is_relative_to(ROOT) and
            not dest.is_relative_to(folder), "use an external sibling for output")
    expected = c.expected(args)
    files = c.inventory(folder)
    receipt = c.validate(files, expected)
    targets, support, roots = layout(args.axis, args.arm)
    require(sorted(roots) == sorted("Stress." + k for k in receipt["roots"]), "missing root")
    local = targets + support
    objects = {n: object_path(folder, n) for n in targets}
    config = json.loads(files["input.json"])
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env.update(config["env"])
    lean = c.LEAN
    checker = lean.with_name("leanchecker")
    tools = [lean, checker, replay.INSPECTOR, Path(replay.__file__), HERE / "Terms.lean",
             HERE / "check.py", HERE / "observe.py"]
    pins = {str(p): replay.digest(p) for p in tools}
    dest.mkdir()
    stages = []
    bounds = argparse.Namespace(seconds=240, rss_mib=0)

    def invoke(tag, argv):
        return replay.invoke(dest / (tag + ".log"), list(map(str, argv)), env, bounds, stages)

    try:
        payload = invoke("terms", [lean, "-j1", "--run", HERE / "Terms.lean", *objects.values()])
        entries, counts = scan(payload, roots, objects)
        imports = invoke("imports", [lean, "-j1", "--run", replay.INSPECTOR, "--closure", "Audit"])
        paths = resolve(imports, folder, local)
        acks = invoke("kernel", [checker, "-v", *targets])
        replay.replay_outputs(acks, targets)
        require(c.inventory(folder) == files and all(replay.digest(Path(p)) == h for p, h in pins.items()),
                "changed sample or observer")
        primary = "Stress." + ("provider" if args.axis == "branches" else "caller")
        report = dict(schema="theseus.stress.observation/1", receipt=receipt, tools=pins, stages=stages,
                      primary=primary, terms=entries, modules=counts, resolved=len(paths), checked=targets,
                      localImports=support, fresh=False, acceptance=False)
        (dest / "report.json").write_bytes(c.encode(report))
        print(receipt["case"], primary, entries[primary]["body"], len(paths), len(targets))
    finally:
        (dest / "commands.json").write_bytes(c.encode(stages))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, add_help=False)
    parser.add_argument("--record", required=True, type=Path)
    params, rest = parser.parse_known_args()
    sys.argv[1:] = rest
    run(c.arguments(), params.record.resolve())
