"""Role and dependency accounting and isolated paired Lean probes."""
from collections import Counter
from itertools import combinations
import os
import re
import shutil
from time import monotonic_ns
from types import SimpleNamespace

from axiom_report import check_axioms
from checkpoints import publish
import framework_measure
import framework_replay_parts as parts
from predecessor import digest, read, require, same
from proof_campaign import Case
import scalar_comparison


def role(name):
    short = name.rsplit(".",1)[-1]
    if short in ("Program","ImplementationInput"):
        return "translation"
    if short in ("Link","Linked","RemitLink"):
        return "link"
    if short in ("Witness","RemitWitness"):
        return "witness"
    if short in ("Audit","Checks","LinkAudit","BodyAudit"):
        return "audit"
    if short in ("RemitExact","Final","Comparison"):
        return "conclusion"
    if short in ("Caller","Use","Open","FifoUse","FifoOpen","Remit") or short.endswith("Open"):
        return "caller"
    if short == "Client":
        return "legacy bundled"
    if short in ("Body","RecoverProvider","CutImplementation","Credit","Owner","GuardFamily","Increment"):
        return "provider"
    return "support"


def intersections(expected):
    """Count a multi-role command once. Intersect exact external module names."""
    imports, counts, times = {}, {}, {}
    for label, row in expected.items():
        imports[label] = set(row["external"])
        counts[label] = dict(Counter(role(m) for m in row["modules"]))
        times[label] = {}
        for stage, command in zip(("inventory","kernel"), row["stages"], strict=True):
            times[label][stage] = dict(wall_s=command["wall_s"], arguments=counts[label])
    shared = [{"a":a,"b":b,"names":sorted(imports[a] & imports[b])}
              for a,b in combinations(imports,2)]
    return dict(commands_by_case=times, commands=sum(map(len,times.values())),
                arguments=sum(sum(c.values()) for c in counts.values())*2,
                direct_external_intersections=shared)


def sources(root):
    # Regenerate exactly the audit paid for in the scalar fixture. Separate
    # the helpers from executing the dependency traversal with two probes.
    case = Case(**read(root/"result.json")["case"])
    controls = case.render("controls")
    start = monotonic_ns()
    audit = scalar_comparison.audit(case,controls)
    elapsed = monotonic_ns()-start
    same(audit,(root/"Audit.lean").read_text(),"audit generator output")
    result = {"empty":("Empty", "")}
    for name in ("Body","Caller","Link","Witness","Audit"):
        source = (root/(name+".lean")).read_text()
        imports = "".join(re.findall(r"^import [^\n]+\n", source, re.MULTILINE))
        require(imports and source.startswith(imports), "missing leading imports")
        result[name+"-imports"] = (name,imports)
        result[name+"-profile"] = (name,source)
    result["Body-unprofiled"] = ("Body",result["Body-profile"][1])
    result["Audit-helpers"] = ("Audit",audit[:audit.index("run_cmd ")])
    result["Audit-traversal"] = ("Audit",audit[:audit.index("namespace Campaign")])
    return result, elapsed


def report(A, src, environment, path, scalar, expected, folder, writing):
    r = parts.frozen(src)
    row = expected["scalar.000-reference"]
    root = scalar / row["directory"]
    tasks, elapsed = sources(root)
    if writing:
        folder.mkdir()
        publish(folder/"generation.json",dict(audit_generation_ns=elapsed))
    generation = read(folder/"generation.json")
    require(generation["audit_generation_ns"] > 0,"audit generation time")
    costs = {}
    for label,(module,content) in tasks.items():
        dest = folder / label
        f = dest / (module+".lean")
        obj = f.with_suffix(".olean")
        log = dest/"probe.log"
        # Use only dependencies reachable from this role. The open caller
        # never sees its implementation in the staged search directory.
        required = set()
        def visit(name):
            for m in row["graph"][name]["imports"]:
                if m in row["graph"] and m not in required:
                    required.add(m)
                    visit(m)
        if module != "Empty":
            visit(module)
        require(module not in required,"cycle")
        if writing:
            dest.mkdir()
            f.write_text(content)
        same(f.read_text(),content,"probe source")
        for mod in sorted(required):
            target = dest/(mod+".olean")
            if writing:
                shutil.copyfile(root/target.name, target)
            same(digest(target),row["files"][mod]["olean_sha256"],"probe import")
        args = ["lean","-j1","-DmaxHeartbeats=4000000","-DmaxRecDepth=32768"]
        if label != "Body-unprofiled":
            args.append("--profile")
        args.extend(["-R",str(dest),"-o",str(obj),str(f)])
        env = dict(environment, LEAN_PATH=str(dest)+os.pathsep+path, TMPDIR=str(dest))
        if writing:
            stages = []
            r.invoke(log, args, env, SimpleNamespace(seconds=240, rss_mib=0), stages)
            publish(dest/"command.json",stages)
        stage, = read(dest/"command.json")
        same(stage,dict(command=args, status=0, log=log.name, log_sha256=digest(log),
                        wall_s=stage["wall_s"], peak_kib=stage["peak_kib"]), "probe command")
        require(0 < stage["wall_s"] <= 241 and stage["peak_kib"] > 0,"missing probe costs")
        same(sorted(p.stem for p in dest.glob("*.olean")),sorted(required|{module}),"probe objects")
        text = log.read_text()
        profile = framework_measure.profile(text)
        if label == "Audit-profile":
            same(check_axioms(content,text,"Campaign"),11,"scalar audit controls")
        costs[label] = dict(role=role(module), command=stage, source=digest(f), object=digest(obj),
                            object_bytes=obj.stat().st_size, **profile)
    return dict(index=intersections(expected), probes=costs, **generation,
                profile_overhead_s=costs["Body-profile"]["command"]["wall_s"]-
                                   costs["Body-unprofiled"]["command"]["wall_s"],
                traversal_delta_s=costs["Audit-traversal"]["command"]["wall_s"]-
                                  costs["Audit-helpers"]["command"]["wall_s"],
                seal=A.Tree().snapshot(folder))
