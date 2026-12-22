"""Bind extra B1 public proof gates. No trial creation or acceptance credit."""
import json
import os
from pathlib import Path
import sys

BASE = "verification/deterministic/"
SELF = BASE + "b1_public.py"
SELECTOR = BASE + "development/phases.py"
SCHEMA = "theseus.b1-public/1"
PARTIAL = "partial-source"
sys.path.insert(0, str(Path(__file__).resolve().parent))
import b1_coverage as coverage
import b1_registry
from b1_coverage import key, need
from development import phases
from development.phases import c, driver
from predecessor import canonical, digest, lock, read, same


def environment():
    elan = canonical(Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")))
    tool = (c.ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    return dict(PATH=f"{elan}/toolchains/{tool}/bin:/usr/bin:/bin", HOME=str(Path.home()),
                ELAN_HOME=str(elan), LANG="C.UTF-8", LC_ALL="C.UTF-8", TZ="UTC",
                CLANGXX="clang++-22", LEAN_NUM_THREADS="1")


def specs(src, names):
    """Use a separately reviewed selection, never derive it from submitted observations."""
    need(Path.cwd() == c.ROOT and sys.flags.isolated and sys.dont_write_bytecode, "use python3 -IB")
    need(isinstance(names, list) and names and len(set(names)) == len(names) and
         all(n in phases.JOBS and 1 <= phases.JOBS[n][0] <= 11 for n in names), "public roots")
    for path in [SELF, SELECTOR, BASE + "matrix/check.py", BASE + "pair/generate.py", b1_registry.SELF]:
        same(src["files"][path]["sha256"], digest(Path(__file__) if path == SELF else c.ROOT / path),
             "local adapter input " + path)
    result = {}
    for name in names:
        phase = phases.JOBS[name][0]
        job = phases.select(phase, name, True)
        with phases.register(name) as case:
            plan = c.manifest([name])
            same(plan["cases"], {name: case}, "registered proof")
            same(case["root"], job["driverRoot"], "root")
            order = case["order"]
            need(order and order[-1] == case["root"] and len(order) == len(set(order))
                 and set(job["required"]) <= set(order), "applications or controls")
            templates = driver.templates(plan, True)[name]
        for path, pin in plan["files"].items():
            same(pin, src["files"][path]["sha256"], "snapshot input " + path)
        # Detect the dependency through the actual closed import graph, including indirect users.
        files = plan["files"]
        uses = phases.LIBRARY in files or phases.PARTIAL in files
        if uses and PARTIAL not in result:
            definition = "Theseus.Tests.JointPartial.program"
            call = phases.select(3, PARTIAL, False)
            same(call["argv"], [c.BINARY, "import", phases.PARTIAL, phases.LIBRARY, "--name",
                                definition, "--library", "--declarations"], "partial readback")
            result[PARTIAL] = dict(phase=3, name=PARTIAL, selector=call,
                                   files={k: src["files"][k]["sha256"]
                                          for k in (phases.PARTIAL, phases.LIBRARY)})
        result[name] = dict(phase=phase, name=name, selector=job, manifest=plan,
                            stages=templates, limits=dict(driver.LIMITS, fresh=True), partial=uses)
    return result


def proposal(root, src, entries, fresh=True):
    """Append gates to scope, requires to review and jobs to separate serial waves."""
    need(isinstance(fresh, bool) and root.is_absolute() and canonical(root) == root and not root.is_relative_to(c.ROOT)
         and not set(":\n\r\\").intersection(str(root)), "external root")
    gates, requires, jobs = [], [], {}
    env = environment()
    for name, spec in entries.items():
        phase = str(spec["phase"])
        output = f"public-{phase}-{name}"
        need(coverage.label(output) and (not fresh or not os.path.lexists(root / output)), "job output")
        gate = dict(id=output, policy=key([SCHEMA, spec]))
        gates.append(gate)
        obligation = dict(policy=key(gate), revision=src["commit"], lane="serial")
        k = "new/" + output
        args = ["call", phase, name] if name == PARTIAL else [
            "run", phase, name, str(root / output / "trial"), "--fresh"]
        jobs[name] = dict(keys=[k], revision=src["commit"], policy=key([obligation]),
                          lane="serial", condition=None, output=output, env=env.copy(),
                          argv=[sys.executable, "-IB", SELECTOR, *args])
        requires.append(["registry", k])
        if spec.get("partial"):
            requires.append([jobs[PARTIAL]["keys"][0], k])
    return dict(gates=gates, requires=requires, jobs=jobs)


def routes(expected, review, actual):
    """Call after coverage.check. A supplemental gate can never own a matrix slot."""
    same([g for g in review["gates"] if g["id"].startswith("public-")],
         expected["gates"], "public gate inventory")
    same([k for k in actual if k.startswith("new/public-")],
         [j["keys"][0] for j in expected["jobs"].values()], "public order")
    for job in expected["jobs"].values():
        row = actual[job["keys"][0]]
        same([row[k] for k in ("kind", "output", "ordinal", "command")],
             ["driver", job["output"], 0, key(job)], "public route")
    for a, b in expected["requires"]:
        need([a, b] in review["requires"] and actual[a]["wave"] < actual[b]["wave"],
             "missing prerequisite " + a)


def checked_row(journal, name, plan):
    """Reconstruct the row from raw evidence without entering the driver's execute branch."""
    case = plan["cases"][name]
    trial, saved = journal.lookup(name, dict(context=key(plan), case=name, stage=key(case)))
    need(isinstance(saved, dict), "missing proof result")
    result = driver.replay.verify(trial.path, case, plan)
    same(saved, result, "proof result")
    stages = result["stages"]
    for record in stages:
        coverage.fields(record, "command status log log_sha256 wall_s peak_kib before after")
        same(record["status"], 0, "child exit type")
        need(type(record["wall_s"]) in (int, float) and type(record["peak_kib"]) is int and
             0 < record["wall_s"] <= plan["limits"]["seconds"] and
             0 < record["peak_kib"] <= plan["limits"]["rss_mib"] * 1024, "child resources")
    return dict(case=name, trial=trial.index, receipt=journal.certificate(name),
                path=str(trial.path), modules=result["checked"], fresh=result["fresh"],
                constants=sum(result["graph"][m]["constants"] for m in result["checked"]),
                stages=len(stages), elapsed_s=sum(r["wall_s"] for r in stages),
                peak_kib=max(r["peak_kib"] for r in stages), closure=key(result["closure"]))


def proof(out, spec, system, elapsed_ns):
    """Recheck a single initial run. Never resume, repair or use a declared ok as evidence."""
    name = spec["name"]
    plan = dict(spec["manifest"], directory=str(out), project=str(c.ROOT), limits=spec["limits"],
                system=system, pins=driver.replay.support_pins(spec["manifest"]))
    with lock(out / "lock"):
        same(sorted(p.name for p in out.iterdir()),
             ["events", "index.json", "jobs", "lock", "manifest.json"], "trial inventory")
        same(read(out / "manifest.json"), plan, "development context")
        journal = driver.Journal(out, plan, driver.Snapshot)
        same(dict(journal.history), {"begin": 1, "ok": 1}, "single attempt")
        same(sorted(p.name for p in journal.events.iterdir()),
             ["00000000.json", "00000001.json"], "events")
        need(not journal.writing and name in journal.valid, "unsealed job")
        row = checked_row(journal, name, plan)
        journal.check_complete()
        same(row["modules"], plan["cases"][name]["order"], "named replay coverage")
        same([row["trial"], row["fresh"], row["stages"]], [0, True, len(spec["stages"])],
             "replay policy")
        need(row["elapsed_s"] * 1e9 <= elapsed_ns, "child intervals exceed outer job")
        index = driver.index(plan, journal, [row])
        same(read(out / "index.json"), index, "checked index")
        response = dict(phase=spec["phase"], job=name, credit=False, result=index)
        return (json.dumps(response, sort_keys=True, indent=2)+"\n").encode()


def inspect(root, entries, jobs, pin, observations, system, registry_pin, registry_end):
    """The source and registry checkers supply the toolchain and predecessor seal independently."""
    same(sorted(observations), sorted(j["keys"][0] for j in jobs.values()), "observation identities")
    need(type(registry_end) is int and registry_end > 0, "registry time")
    end, seen = registry_end, {}
    for name, job in jobs.items():
        spec, k = entries[name], job["keys"][0]
        folder = canonical(root / job["output"])
        trial = folder / "trial"
        rec = coverage.read(folder / "receipt.json", observations[k])
        start, stop = rec["startNs"], rec["endNs"]
        need(type(start) is type(stop) is int and end <= start < stop, "public gate chronology")
        before = {"registry": registry_pin}
        if spec.get("partial"):
            dep = jobs[PARTIAL]["keys"][0]
            before[dep] = seen[dep]
        names = ["receipt.json", "stdout", "stderr"]
        fields = {}
        if name == PARTIAL:
            _, _, source, dest, _, definition, *_ = spec["selector"]["argv"]
            stdout = f"Checked {source} as {definition} in {dest}\n".encode()
            for path, value in spec["files"].items():
                same(digest(canonical(c.ROOT / path)), value, "partial input")
        else:
            names.append("trial")
            canonical(trial)
            stdout = proof(trial, spec, system, stop - start)
            fields = dict(manifest=digest(trial/"manifest.json"), index=digest(trial/"index.json"))
        same(sorted(p.name for p in folder.iterdir()), sorted(names), "writer inventory")
        same(rec, dict(schema=SCHEMA, review=pin, command=key(job), cwd=str(c.ROOT), before=before,
                       startNs=start, endNs=stop, exit=0, stdout=digest(folder/"stdout"),
                       stderr=digest(folder/"stderr"), **fields), "outer receipt")
        need((folder/"stdout").read_bytes() == stdout and not (folder/"stderr").read_bytes(), "public streams")
        end, seen[k] = stop, observations[k]
    return dict(schema=SCHEMA, status="checked-observations", acceptance=False, newBodyCredits=0,
                review=pin, observations=seen)


def prepare(release, snapshot, plan, review, pin, root, names, system, registry_pin):
    """system is a trusted, independently captured replay.toolchain() from the reviewed build."""
    actual = dict(coverage.check(release, snapshot, plan, review, pin)["final"])
    policy = coverage.read(review, pin)
    src = coverage.read(snapshot, policy["snapshot"])["source"]
    entries = specs(src, names)
    expected = proposal(root, src, entries, fresh=False)
    routes(expected, policy, actual)
    folder = root / actual["registry"]["output"]
    registry = coverage.read(folder / "receipt.json", registry_pin)
    reviewed = coverage.read(plan, policy["plan"])
    job, = [j for stage in reviewed["stages"] for j in stage["jobs"] if j["keys"] == ["registry"]]
    same(job["argv"], [sys.executable, "-IB", b1_registry.SELF, "run", str(folder), registry["review"],
                       "--plan-sha256", policy["snapshot"], "--expected-sha256", registry["expectedSha256"]],
         "reviewed registry command")
    same(b1_registry.stage(folder, Path(registry["review"]), policy["snapshot"],
                           registry["expectedSha256"], registry_pin), registry_pin, "registry proof")
    same([registry["revision"], registry["tree"], registry["planSha256"], registry["exit"]],
         [src["commit"], src["tree"], policy["snapshot"], 0], "registry identity")
    coverage.fields(system, "tools roots")
    coverage.fields(system["tools"], "lean lake checker importer clang")
    tools = registry["context"]["build"]["tools"]
    for role in ("lean", "lake", "importer"):
        tool = system["tools"][role]
        same(tool["sha256"], tools[tool["path"]], "registry tool")
    same(digest(Path(sys.executable).resolve()), tools[str(Path(sys.executable).resolve())], "Python")
    for tool in system["tools"].values():
        same(digest(Path(tool["path"]).resolve()), tool["sha256"], "changed tool")
    return entries, expected["jobs"], registry["end"], src


def check(release, snapshot, plan, review, pin, root, names, observations, system, registry_pin):
    entries, jobs, end, _ = prepare(release, snapshot, plan, review, pin, root, names, system, registry_pin)
    return inspect(root, entries, jobs, pin, observations, system, registry_pin, end)
