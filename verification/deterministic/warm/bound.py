"""Focus on the two edited public parents, including the declaration and scope checks."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_whole as reader
from check_whole import CASES, c, ranked, src, w, require, same, text, digest

EDITS = src.TESTS / "edits"
once = src.snapshots.once


def split(code, mark):
    require(code.count(mark) == 1, "missing or repeated boundary " + mark)
    return code.split(mark)


def binding(case):
    """Separate reusable laws from the actual instance. Never import an edited parent."""
    code = text(EDITS / ("Binding" + case.name + ".lean"))
    laws, rest = split(code, "def tape := ")
    before, tail = split(laws, "theorem current (a : Args) : ")
    instance, after = tail.split("\n\n", 1)
    kind, body = split(instance, " :=\n  ")
    if case.side == "B":
        kind = once(kind, " suffix", " Bound.suffix")
    end = "end " + case.namespace + ".Bound\n" + ("end\n" if case.side == "B" else "")
    sibling = split(rest, "  obtain ⟨ran,agrees,_,restored⟩ := ")[1].split("\n\n", 1)[0]
    return before + after + end, "Bound." + kind, body, sibling


def laws():
    result = {"BindingRead.lean": (EDITS / "BindingRead.lean").read_bytes()}
    for case in CASES:
        result["Bound" + case.name + ".lean"] = binding(case)[0].encode()
    return result


def parent(case, arm):
    _, kind, body, sibling = binding(case)
    code = w.plain(case, arm)
    code = once(code, "import Observers", "import Bound" + case.name + "\nimport Observers")
    code = once(code, "    choices come from the literal receipt. Resolve the changed branch",
                "    binder and scope checks share the receipt validation. Prove the changed branch")
    code = once(code, " external :=\n    validate% (by exact ⟨by decide,rfl,⟨rfl⟩⟩)",
                " external ∧\n      " + kind + " :=\n    validate% (by exact ⟨⟨by decide,rfl,⟨rfl⟩⟩," + body + "⟩)")
    before, tail = split(code, "  have current : Plan.Matches ")
    _, after = split(tail, "\n\n#print axioms exchanged")
    sibling = once(sibling, "old.exchange now.valid accepted ", "old.exchange now.valid accepted.1 ")
    if case.side == "A":
        sibling = once(sibling, "editedShape now", "Bound.editedShape now")
    else:
        same(sibling.count("(selected now)"), 3, "shared source")
        sibling = sibling.replace("(selected now)", "(Bound.selected now)")
    return (before + "  have now := accepted.2\n  obtain ⟨ran,agrees,_,restored⟩ := " + sibling +
            "\n\n#print axioms exchanged" + after)


def inputs(base, arm):
    result = {}
    for case in CASES:
        files = w.proposals(base, case, arm)
        header = "".join(f"-- {p.name} SHA256 {digest(p)}\n" for p in sorted(files))
        result.update({p.name: p.read_bytes() for p in files})
        result["Measured" + case.name + ".lean"] = (header + w.wrap(parent(case, arm))).encode()
    return result


def paths(base, meter, out):
    require(sys.flags.isolated and sys.dont_write_bytecode and Path.cwd() == src.ROOT, "python3 -IB from root")
    for p in [base, meter, out]:
        require(p.is_absolute() and p.resolve() == p and not p.is_relative_to(src.ROOT)
                and ":" not in str(p), "canonical external path")
    require(not any(out.is_relative_to(p) for p in [base, meter]), "overlap")
    same(sorted(p.name for p in meter.iterdir()), ["ModuleCost.lean", "ModuleCost.olean"], "meter directory")
    same(digest(meter / "ModuleCost.lean"), digest(ranked.SRC / "ModuleCost.lean"), "meter source")
    return dict(ranked=reader.support(base), meter=str(meter), object=digest(meter / "ModuleCost.olean"))


def produce(base, meter, out):
    before = paths(base, meter, out)
    out.mkdir()
    write = ranked.trial.write
    write(out / "support.json", ranked.trial.encode(before))
    shared, local = base / "support", out / "laws"
    use = w.search(local, meter, shared)
    for name, data in laws().items():
        write(local / name, data)
        ranked.compile_unit(out / "laws-logs", local, Path(name).stem, use)
    for arm in w.ARMS:
        target = out / arm
        for leaf, data in inputs(base, arm).items():
            write(target / leaf, data)
        for case in CASES:
            name = "Measured" + case.name
            log = ranked.compile_unit(out / (arm + "-logs"), target, name, use)
            view = reader.measure(case, arm, (target / (name + ".lean")).read_bytes(), log)
            print(case.name, arm, len(view["attempts"]), view["totals"], file=sys.stderr, flush=True)


def audits(target, arm):
    files = w.audit_files(target, arm)
    if arm == "subproof":
        del files["Retained.lean"]
        # Keep all ranking, resolution, and local plan checks. Replace the
        # exchange-site inspection to follow the two projections of the gate.
        code = files["RankAudit.lean"].decode()
        before, right = split(code, "private def inputs (value")
        _, after = split(right, "private def audit (env")
        helpers = text(EDITS / "BindingAudit.lean")
        tools = split(split(helpers, "private def args (")[1], "private def inspect (")[0]
        site = text(ranked.SRC / "RankUse.lean.in")
        after = once(after, "ofExcept (inputs parent.value candidate)", "inputs env j parent candidate")
        files["RankAudit.lean"] = (before + "private def args (" + tools + site +
                                   "\nprivate def audit (env" + after).encode()
    return files


def verify(base, meter, out):
    """Compile only the new audits and check their parents in the same visibility."""
    trial = ranked.trial
    common = [out / "laws", meter, base / "support"]
    trial.replay(out / "laws-logs", common[0], w.search(*common), [Path(n).stem for n in laws()])
    for arm in w.ARMS:
        target, logs = out / arm, out / (arm + "-logs")
        checks = out / (arm + "-checks")
        path = w.search(checks, target, *common, base / "libraries")
        modules = list(src.NAMES)
        for leaf, data in audits(target, arm).items():
            trial.write(checks / leaf, data)
            if leaf.endswith(".lean"):
                mod = Path(leaf).stem
                log = ranked.compile_unit(logs, checks, mod, path)
                reader.audit(mod, log)
                modules.append(mod)
        trial.replay(logs, checks, path, modules)
        if arm != "direct":
            for case in CASES:
                log, err = trial.job(logs, "goals" + case.name, src.ROOT, w.compare_args(out, case, arm))
                require(not err and log.splitlines() == case.roots(), "statement mismatch")


def report(base, meter, out):
    stamp = paths(base, meter, out)
    same(reader.read(out / "support.json"), stamp, "support identity")
    local = out / "laws"
    use = [local, meter, base / "support"]
    env = reader.read(out / "laws-logs/BindingRead.cmd")["env"]
    invoke, unit, replay, sources, records, artifacts, objects, replayed = reader.readers(
        out, env, measured=True)
    roots = ["laws", "laws-logs", "support.json"]
    law_names = sources(local, laws())
    results = {}
    checks = ["localAt_some", "sound", "projected", "matches"]
    expected = [f"'Theseus.Framework.Revalidate.BindingRead.{n}' depends on axioms: "
                + ("[propext, Classical.choice]" if i == 0 else "[propext, Classical.choice, Quot.sound]")
                for i, n in enumerate(checks)]
    for mod in law_names:
        log = unit("laws", local, mod, w.search(*use))
        same(log.splitlines(), expected if mod == "BindingRead" else [], "binding laws")
    for arm in w.ARMS:
        roots.extend([arm, arm + "-logs", arm + "-checks"])
        target = out / arm
        files = inputs(base, arm)
        same(sources(target, files), list(src.NAMES), "edited parents")
        results[arm] = {}
        for case in CASES:
            mod = "Measured" + case.name
            log = unit(arm, target, mod, w.search(*use))
            results[arm][case.name] = reader.measure(case, arm, files[mod + ".lean"], log)
    replay("laws", local, w.search(*use), law_names)
    sequence = [("laws", mod) for mod in law_names]
    sequence.extend((a, n) for a in w.ARMS for n in src.NAMES)
    sequence.append(("laws", "replay"))
    for arm in w.ARMS:
        target, folder = out / arm, out / (arm + "-checks")
        path = w.search(folder, target, *use, base / "libraries")
        modules = sources(folder, audits(target, arm))
        for name in modules:
            reader.audit(name, unit(arm, folder, name, path))
        replay(arm, folder, path, [*src.NAMES, *modules])
        if arm != "direct":
            for case in CASES:
                log = invoke(arm, "goals" + case.name, src.ROOT, w.compare_args(out, case, arm), None)
                same(log.splitlines(), case.roots(), "changed endpoint")
        sequence.extend((arm, tag) for tag in records[arm] if tag not in src.NAMES)
    reader.complete(out, roots, records, sequence)
    savings = {}
    for case in CASES:
        costs = {a: results[a][case.name]["totals"] for a in w.ARMS}
        savings[case.name] = {a: {k: costs[a][k] - costs["subproof"][k] for k in c.COSTS}
                              for a in ("direct", "declaration")}
    return dict(schema="theseus.current-edit/1", support=stamp, inputs=artifacts, records=records,
                objects=objects, replay=replayed, measurements=results, savings=savings,
                acceptance=False, scope="focused-edited-commands")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("action", choices=["run", "check"])
    for key in ("base", "meter", "out"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--against", type=Path)
    options = parser.parse_args()
    directories = options.base, options.meter, options.out
    if options.action == "run":
        produce(*directories)
        verify(*directories)
    result = report(*directories)
    if options.against:
        same(result, reader.read(options.against), "different observation")
    sys.stdout.buffer.write(ranked.trial.encode(result))
