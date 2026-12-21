"""One alternative on a completed prefix translation. No input proof on the import path."""
import argparse
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import fixtures as f
import sample
import pair
from pair import c, obs, replay, require, write, object_path


def helpers(strategy):
    return {"eager": [], "grouped": ["GroupedPrefix"], "split": ["GroupedPrefix", "SplitPrefix"]}[strategy]


def arm(gen, n, strategy):
    grouped = bool(helpers(strategy))
    recipe, src = f.fixture(gen, "prefix", n, "lazy" if grouped else "eager")
    if grouped:
        for file in ("Proof.lean", "Audit.lean"):
            src[file] = src[file].replace("import PrefixPlan", "import " + helpers(strategy)[-1])
            src[file] = src[file].replace("prefix_plan ", strategy + "_prefix_plan ")
        if n > 1:
            src["Audit.lean"] += """
namespace Stress
run_cmd Lean.Elab.Command.liftCoreM do
  Theseus.Tests.checkPass (← Lean.getEnv) [``caller] []
    [``GroupedPrefix.preserve, ``List.map_inj_left]
end Stress
"""
        if strategy == "split":
            src["Audit.lean"] += """
namespace Stress
run_cmd Lean.Elab.Command.liftCoreM do
  Theseus.Tests.checkPass (← Lean.getEnv) [``caller] [] [``PackedLeaf.packed]
end Stress
"""
    return recipe, src


def prepare(args, dest, strategy):
    grouped = bool(helpers(strategy))
    folder = args.out.resolve()
    require(Path.cwd() == c.ROOT and not dest.is_relative_to(c.ROOT) and
            not dest.is_relative_to(folder) and not dest.is_relative_to(args.support.resolve()),
            "use an external sibling for output")
    files = c.inventory(folder)
    expectation = c.expected(args)
    key, gen, _, original, _, _ = expectation
    require(key == ("prefix", args.size, "lazy"), "expected planned prefix")
    completed = "summary.json" in files
    require(grouped or not completed, "use pair.py for a completed original arm")
    receipt = (c.validate if completed else c.timeout)(files, expectation)
    recipe, source = arm(gen, args.size, strategy)
    for name in ("case", "answer", "statement", "roots"):
        require(recipe[name] == original[name], "changed task " + name)
    for path in ("case.cpp", "prefix.hpp", "Witness.lean", "Wrong.lean", "Link.lean"):
        require(source[path].encode() == files[path], "changed input " + path)
    intro = original["statement"].rsplit("\n", 1)[1] + " := by"

    def target(proof):
        before, sep, _ = proof.partition(intro)
        require(sep and before.count("namespace Stress") == 1, "missing original target")
        return before.split("namespace Stress")[1]

    require(target(source["Proof.lean"]) == target(files["Proof.lean"].decode()), "changed expected")
    config = json.loads(files["input.json"])["env"]
    base, *libs = config["LEAN_PATH"].split(os.pathsep)
    require(base == str(folder) and base not in libs, "unexpected input path")
    config.update(LEAN_PATH=os.pathsep.join([str(dest), *libs]), TMPDIR=str(dest))
    dest.mkdir()
    support = sample.isolate(args.support.resolve(), dest, "lazy" if grouped else "eager")
    common = {name.replace("/", "."): files[name + ".olean"] for name in support}
    for name in ("Library", "Program"):
        common[name] = files[name + ".olean"]
        write(object_path(dest, name), common[name])
    for name, data in source.items():
        write(dest / name, data.encode())
    for module in helpers(strategy):
        write(dest / (module + ".lean"), (HERE / (module + ".lean")).read_bytes())
    pair.verify_local(dest, common, {})
    write(dest / "input.json", c.encode(dict(input=receipt, grouped=grouped, folder=str(folder),
        env=config, support=support, common={k: c.digest(v) for k, v in common.items()},
        sources={p.name: replay.digest(p) for p in dest.glob("*.lean")})))
    return files, gen, recipe, common, dict(os.environ, **config), completed

def run(args, dest, strategy):
    grouped = bool(helpers(strategy))
    files, gen, recipe, common, env, completed = prepare(args, dest, strategy)
    schedule = list(sample.stages(c.LEAN, c.CLI, dest))[6:]
    for mod in reversed(helpers(strategy)):
        cmd = ["/usr/bin/env", "-C", str(dest), str(c.LEAN), "-j1", "-DmaxHeartbeats=25000000",
               "-R", str(dest), "-o", mod + ".olean", mod + ".lean"]
        stage = {"GroupedPrefix": "group", "SplitPrefix": "split"}[mod]
        schedule.insert(0, (stage, cmd, mod + ".olean"))
    rows, checks, built = [], [], {}
    limits = argparse.Namespace(seconds=240, rss_mib=0)

    def invoke(tag, argv):
        return replay.invoke(dest / (tag + ".log"), list(map(str, argv)), env, limits, checks)

    try:
        for name, command, artifact in schedule:
            row = gen.M.execute(dest, name, command, artifact, env, gen.CLI)
            rows.append(row)
            print(name, row["returncode"], row["wall_s"], flush=True)
            sample.observe(gen, dest, recipe, row)
            if artifact:
                built[Path(artifact).stem] = row["artifact"]
        c.wrong("prefix", (dest / "wrong.log").read_text(), (dest / "Wrong.lean").read_text())
        pair.verify_local(dest, common, built)
        targets, support, roots = obs.layout("prefix", "lazy" if grouped else "eager")
        targets.extend(helpers(strategy))
        objects = {name: object_path(dest, name) for name in targets}
        if completed:
            for name in ("Proof", "Link", "Witness", "Audit"):
                ids = [k for k, owner in roots.items() if owner == name]
                if name == "Proof":
                    ids.append("Stress.expected")
                result = invoke("same-" + name, [c.LEAN, "-j1", "--run", c.HERE / "Judgments.lean",
                                               object_path(args.out.resolve(), name), objects[name], *ids])
                require(result == ids, "changed judgments")
        data = invoke("terms", [c.LEAN, "-j1", "--run", c.HERE / "Terms.lean", *objects.values()])
        entries, modules = obs.scan(data, roots, objects)
        imports = invoke("imports", [c.LEAN, "-j1", "--run", replay.INSPECTOR, "--closure", "Audit"])
        paths = obs.resolve(imports, dest, targets + support)
        require(all(not p.is_relative_to(args.out.resolve()) for p in paths.values()), "old path")
        acks = invoke("kernel", [c.LEAN.with_name("leanchecker"), "-v", *targets])
        replay.replay_outputs(acks, targets)
        pair.verify_local(dest, common, built)
        require(c.inventory(args.out.resolve()) == files, "changed original")
        result = dict(case=recipe["case"], strategy=strategy,
                      matched=completed, roots=roots, checked=targets, resolved=len(paths),
                      terms=entries, modules=modules, replay="named", acceptance=False, fresh=False,
                      proof_hb=c.sampled((dest / "proof.json").read_bytes()))
        write(dest / "result.json", c.encode(result))
        print(result["strategy"], entries["Stress.caller"]["body"], result["proof_hb"])
    finally:
        write(dest / "records.json", c.encode(dict(stages=rows, checks=checks)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("size", type=int, choices=f.SIZES)
    parser.add_argument("strategy", choices=["grouped", "eager", "split"])
    parser.add_argument("--support", type=Path, required=True)
    parser.add_argument("--record", type=Path, required=True)
    opts = parser.parse_args()
    opts.axis, opts.arm = "prefix", "lazy"
    run(opts, opts.record.resolve(), opts.strategy)
