"""Add the missing proof strategy to a previously observed public input."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as c
import observe as obs
from check import HERE, ROOT, require
from observe import object_path, replay

NEW = ["Proof", "Link", "Audit"]


def recipe_for(args, gen):
    family = "queue" if args.axis in ("calls", "live") else args.axis
    spec = importlib.util.spec_from_file_location("fixture", HERE / family / "fixtures.py")
    f = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    arm = {"eager": "lazy", "lazy": "eager"}[args.arm]
    if family == "branches":
        return f.fixture(gen, args.size, arm)
    return f.fixture(gen, args.axis, args.size, arm)


def match(old, new, files, src, header):
    require({old["arm"], new["arm"]} == {"eager", "lazy"}, "repeated strategy")
    for key in ("case", "statement", "answer", "roots"):
        require(c.encode(old[key]) == c.encode(new[key]), "different " + key)
    for row in (new, old):
        require(bool(row["nodes"]) == (row["arm"] == "lazy"), "wrong plan")
    fixed = {header, "case.cpp", "Link.lean", "Witness.lean"}
    if "Caller.lean" in files:
        fixed.add("Caller.lean")
    require(set(src) == fixed | {"Audit.lean", "Proof.lean", "Wrong.lean"}, "source inventory")
    for key in fixed:
        require(files[key] == src[key].encode(), "changed " + key)
    require(files["Proof.lean"] != src["Proof.lean"].encode(), "unchanged invocation")


def previous(args, files, receipt, report):
    targets, support, roots = obs.layout(args.axis, args.arm)
    require(report["schema"] == "theseus.stress.observation/1" and
            c.encode(report["receipt"]) == c.encode(receipt), "crossed receipt")
    require(report["checked"] == targets and report["localImports"] == support and
            sorted(report["modules"]) == targets and report["terms"].keys() == roots.keys(),
            "previous inventory")
    for mod in targets:
        path = mod + ".olean"
        require(c.digest(files[path]) == report["modules"][mod]["sha256"], "crossed object " + mod)
    # The terms here supply the prior measurements, never a proof of the other arm.
    primary = "Stress." + ("provider" if args.axis == "branches" else "caller")
    require(primary == report["primary"], "wrong primary")
    return primary


def inputs(args, files, arm):
    targets, support, roots = obs.layout(args.axis, arm)
    common = {}
    for mod in targets + support:
        if mod in NEW:
            continue
        name = mod.replace(".", "/") + ".olean"
        if mod == "PrefixPlan":
            # One original prefix job is eager and has no planner in its path.
            path = args.support / name
            require(path.is_file() and not path.is_symlink(), "missing planner")
            data = path.read_bytes()
            pins = (args.support / "PrefixPlan.inputs").read_text().split()
            require(pins == [replay.digest(HERE / "prefix/PrefixPlan.lean"), c.digest(data)],
                    "planner inputs")
            common[mod] = data
        else:
            common[mod] = files[name]
    return common, roots


def verify_local(dest, common, built):
    paths = {object_path(dest, mod) for mod in [*common, *built]}
    require(set(dest.rglob("*.olean")) == paths, "unexpected objects")
    for mod, data in common.items():
        path = object_path(dest, mod)
        require(not path.is_symlink() and path.read_bytes() == data, "changed import " + mod)
    for mod, digest in built.items():
        path = object_path(dest, mod)
        require(not path.is_symlink() and replay.digest(path) == digest, "changed output " + mod)


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(data)


def run(args, dest, observation):
    folder = args.out.resolve()
    require(Path.cwd() == ROOT and not dest.is_relative_to(ROOT) and
            not dest.is_relative_to(folder) and not dest.is_relative_to(args.support.resolve()),
            "use an external sibling for output")
    expectation = c.expected(args)
    _, gen, _, old, header, _ = expectation
    files = c.inventory(folder)
    receipt = c.validate(files, expectation)
    prior = observation.read_bytes()
    report = json.loads(prior)
    primary = previous(args, files, receipt, report)
    new, src = recipe_for(args, gen)
    match(old, new, files, src, header)
    require(json.loads(args.catalog.read_bytes())["entries"].count(new) == 1, "unlisted arm")
    common, roots = inputs(args, files, new["arm"])
    config = json.loads(files["input.json"])["env"]
    base, *libs = config["LEAN_PATH"].split(os.pathsep)
    require(base == str(folder) and str(folder) not in libs, "wrong input path")
    config.update(LEAN_PATH=os.pathsep.join([str(dest), *libs]), TMPDIR=str(dest))
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env.update(config)
    lean = c.LEAN
    checker = lean.with_name("leanchecker")
    tools = [lean, checker, replay.INSPECTOR, Path(replay.__file__), HERE / "Terms.lean",
             HERE / "Judgments.lean", HERE / "check.py", HERE / "observe.py", HERE / "pair.py"]
    pins = {str(p): replay.digest(p) for p in tools}
    dest.mkdir()
    stages = []
    bounds = argparse.Namespace(seconds=240, rss_mib=0)

    def invoke(tag, argv):
        return replay.invoke(dest / (tag + ".log"), list(map(str, argv)), env, bounds, stages)

    built, visible = {}, {}
    logs = {}
    schedule = {a: b for a, b, _ in c.schedule(dest, header, args.axis == "branches")}
    write(dest / "input.json", c.encode(dict(recipe=new, tools=pins, env=config,
        common={k: c.digest(v) for k, v in common.items()}, previous=c.digest(prior),
        receipt=receipt, folder=str(folder), catalog=replay.digest(args.catalog))))
    try:
        # The proof may see only its own inputs. Disclose the linked provider or
        # caller next, then the separate executable witness at the audit step.
        for mod in NEW:
            for name, data in common.items():
                role = {"Witness": "Audit", "tests.framework.KernelDeps": "Audit",
                        "Caller": "Link", "Library": "Link"}.get(name, "Proof")
                if args.axis == "branches" and name in ("Program", "Library"):
                    role = "Proof" if name == "Library" else "Link"
                if mod == role:
                    write(object_path(dest, name), data)
                    visible[name] = data
            verify_local(dest, visible, built)
            key = mod + ".lean"
            write(dest / key, src[key].encode())
            logs[mod] = invoke(mod.lower(), schedule[mod.lower()])
            built[mod] = replay.digest(object_path(dest, mod))
        verify_local(dest, common, built)
        require(logs["Audit"] == files["audit.log"].decode().splitlines(), "changed axiom report")
        gen.check_axioms(src["Audit.lean"], (dest / "audit.log").read_text(), "Stress")
        objects = {m: object_path(dest, m) for m in NEW}
        changed = {name: m for name, m in roots.items() if m in NEW}
        for mod, path in objects.items():
            names = [name for name, m in changed.items() if m == mod]
            if args.axis == "prefix" and mod == "Proof":
                names.append("Stress.expected")
            lines = invoke("same-" + mod, [lean, "-j1", "--run", HERE / "Judgments.lean",
                                          object_path(folder, mod), path, *names])
            require(lines == names, "statement inventory " + mod)
        payload = invoke("terms", [lean, "-j1", "--run", HERE / "Terms.lean", *objects.values()])
        entries, counts = obs.scan(payload, changed, objects)
        imports = invoke("imports", [lean, "-j1", "--run", replay.INSPECTOR, "--closure", "Audit"])
        paths = obs.resolve(imports, dest, [*common, *NEW])
        require(all(not p.is_relative_to(folder) for p in paths.values()), "previous path exposed")
        acks = invoke("kernel", [checker, "-v", *NEW])
        replay.replay_outputs(acks, NEW)
        verify_local(dest, common, built)
        require(all((dest / (m + ".lean")).read_bytes() == src[m + ".lean"].encode() for m in NEW)
                and c.inventory(folder) == files and observation.read_bytes() == prior
                and all(replay.digest(Path(p)) == h for p, h in pins.items()), "changed input")
        stats = {}
        for row, terms, mods, hb in (
                (old, report["terms"], report["modules"], c.sampled(files["proof.json"])),
                (new, entries, counts, c.sampled((dest / "proof.json").read_bytes()))):
            stats[row["arm"]] = dict(plan=len(row["nodes"]), tokens=row["counts"]["invocation_tokens"],
                term=terms[primary]["body"], proof_bytes=mods["Proof"]["bytes"], proof_hb=hb)
        result = dict(schema="theseus.stress.pair/1", primary=primary, case=old["case"], arms=stats,
                      checked=NEW, reused=sorted(common), terms=entries, modules=counts, roots=roots,
                      resolved=len(paths), added=new["arm"], stages=stages,
                      fresh=False, repeat=False, acceptance=False)
        write(dest / "pair.json", c.encode(result))
        print(old["case"], primary, new["arm"], stats)
    finally:
        write(dest / "commands.json", c.encode(stages))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, add_help=False)
    parser.add_argument("--record", required=True, type=Path)
    parser.add_argument("--observation", required=True, type=Path)
    params, rest = parser.parse_known_args()
    sys.argv[1:] = rest
    run(c.arguments(), params.record.resolve(), params.observation.resolve())
