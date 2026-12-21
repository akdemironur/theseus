"""Reconcile two warm Lake arms with their common producer and focused audits."""
from pathlib import Path
import argparse
import json
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import trial as t
from trial import LIB, NAMES, CASES, require

ARMS = ("direct", "subproof")
ALLOWED = "[propext, Classical.choice, Quot.sound]"


def checked(logs, tag, cwd, expected):
    status = (logs / (tag + ".status")).read_bytes()
    command = (logs / (tag + ".cmd")).read_bytes()
    raw, cmd = json.loads(status), json.loads(command)
    require(t.encode(raw) == status and t.encode(cmd) == command, "noncanonical receipt " + tag)
    cmd, row = t.jobcost.successful(cmd, raw)
    outputs = {k: (logs / (tag + "." + k)).read_bytes() for k in ("stdout", "stderr")}
    require(type(row["code"]) is int and row["code"] == 0 and row["elapsedNs"] > 0 and
            row["timeout"] == 240 and row["cwd"] == str(cwd) and row["args"] == list(map(str, expected))
            and row["env"]["LEAN_NUM_THREADS"] == "1", "command record " + tag)
    for k, content in outputs.items():
        require(row[k] == t.sha(content), "changed log " + tag)
    require(set(cmd) == {"args", "cwd", "env", "timeout"} and
            t.encode(row) == t.encode(dict(cmd, code=0, elapsedNs=row["elapsedNs"],
                                           stdout=row["stdout"], stderr=row["stderr"])),
            "command mismatch " + tag)
    require(not outputs["stderr"], "unexpected stderr " + tag)
    return outputs["stdout"].decode().splitlines(), row["env"]


def replay(logs, cwd, modules, first):
    lines, env = checked(logs, "replay", cwd, ["leanchecker", "-v", *modules])
    require(sorted(lines) == sorted("replaying " + m for m in modules), "incomplete kernel coverage")
    paths = env["LEAN_PATH"].split(os.pathsep)
    require(paths[:len(first)] == list(map(str, first)), "replay search path")
    return paths


def produced(initial, data, audits):
    root = initial / "original"
    logs = initial / "prepare"
    pins = json.loads((logs / "support.json").read_bytes())
    t.check_support(root, pins, ["EditInputs", *NAMES])
    before = t.manifest(root)
    replay(audits / "prior", root, ["EditInputs", *NAMES], [root / LIB])
    for case in CASES:
        name = "Measured" + case
        require((root / (name + ".lean")).read_bytes() == t.consumer(case, "original", {}),
                "prior module " + case)
        lines, _ = checked(logs, name, root, ["lake", "-v", "build", "+" + name + ":olean"])
        require(sum(f" Built {name} (" in s for s in lines) == 1, "missing prior build")
        require(sum("depends on axioms: " + ALLOWED in s for s in lines) == 2, "prior axioms")
        path = data / "nodes" / ("Export" + case + ".lean")
        require(path.read_text() == t.src.exporter(case), "changed exporter")
        lines, env = checked(data / "export", case, path.parent,
                             ["lean", "-j1", "-DElab.async=false", path])
        require(len(lines) == 1 and env["LEAN_PATH"] == str(root / LIB)
                and env["THESEUS_ORIGINAL"] == case.lower(), "export selection")
        node = json.loads(lines[0])
        require(node["owner"] == name and node["parent"] == CASES[case][4] + ".exchanged"
                and node["source"]["consumerArgument"] == 8
                and node["rejectedControls"] == ["ambiguous", "extra binder", "detached"]
                and node["bytes"] == (path.parent / (case.lower() + ".dag.json")).stat().st_size,
                "missing export coverage")
        tape = case.lower() + ".json"
        require((path.parent / tape).read_bytes() == (t.src.SRC / tape).read_bytes(), "changed policy")
    export = data / "getters/ExportGetter.lean"
    require(export.read_bytes() == (t.HERE / export.name).read_bytes(), "getter reader changed")
    lines, env = checked(data / "export", "getters", export.parent,
                         ["lean", "-j1", "-DElab.async=false", export])
    require(len(lines) == 2 and env["LEAN_PATH"] == str(root / LIB), "getter path")
    for case, line in zip(CASES, lines, strict=True):
        side = CASES[case][0]
        row = json.loads(line)
        require(row["owner"] == "Measured" + case and row["parent"] == "Observers.retained" + side
                and row["file"] == "getter" + side + ".dag.json" and row["kernelChecked"] is True
                and row["rejectedDetached"] is True and row["bytes"] == (export.parent / row["file"]).stat().st_size,
                "detached or missing getter")
    return before, pins


def check_inputs(root, arm, case, payloads):
    mod = "Measured" + case
    require((root / (mod + ".lean")).read_bytes() == t.consumer(case, arm, payloads),
            "unbound module or proposal")
    for name, data in payloads.items():
        require((root / name).read_bytes() == data, "different source payload")
    dag = case.lower() + ".dag.json"
    if dag in payloads:
        require((root / LIB / dag).read_bytes() == payloads[dag], "different audit payload")


def compare_files(before, after, extra):
    require(after.keys() == before.keys() | extra, "unexpected build files")
    for filename in before:
        name = Path(filename).name.split(".", 1)[0]
        if name not in NAMES:
            require(before[filename] == after[filename], "changed support " + filename)
    for name in NAMES:
        for rel in [name + ".lean", LIB / (name + ".olean"), LIB / (name + ".trace")]:
            require(before[str(rel)] != after[str(rel)], "stale " + str(rel))


def audits_for(audits, root, arm):
    logs, out = audits / (arm + "-audit"), audits / (arm + "-checks")
    proofs = t.audit_inputs(root, arm)
    modules = [m for m in proofs if not m.endswith(".json")]
    paths = replay(logs, out, [*NAMES, *modules], [out, root / LIB])
    require(set(out.glob("*.olean")) == {out / (m + ".olean") for m in modules}, "audit object set")
    for name, data in proofs.items():
        path = out / (name + ".lean" if name in modules else name)
        require(path.read_bytes() == data, "changed check " + name)
        if name not in modules:
            continue
        lines, env = checked(logs, name, out, ["lean", "-j1", "-DElab.async=false",
                            "-R", out, "-o", path.with_suffix(".olean"), path])
        require(env["LEAN_PATH"].split(os.pathsep) == paths, "different audit scope")
        if name.startswith("Check"):
            require(not lines, "unexpected audit diagnostics")
        elif name == "Retained":
            for case, line in zip(CASES, lines, strict=True):
                row = json.loads(line)
                require(row["module"] == "Measured" + case and row["parent"] == CASES[case][4] + ".exchanged"
                        and row["sourceArgument"] == 8 and row["rejected"] == ["beta substitute", "unused binding"]
                        and row["bytes"] == (root / LIB / (case.lower() + ".dag.json")).stat().st_size,
                        "parent connection")
        else:
            require(lines == [f"'Maintenance.{n}' depends on axioms: {ALLOWED}"
                              for n in ("linksA", "linksB", "rejectA", "rejectB")], "caller assumptions")
    return [*NAMES, *modules]


def review(initial, data, builds, audits):
    import buildlog
    before, pins = produced(initial, data, audits)
    result = {}
    for arm in ARMS:
        root, logs = builds / arm, builds / (arm + "-logs")
        t.check_support(root, pins, ["EditInputs", *NAMES])
        after = t.manifest(root)
        require(t.encode(before) == (logs / "before.json").read_bytes()
                and t.encode(after) == (logs / "after.json").read_bytes(), "unmatched copies")
        extra, cases = set(), {}
        for case in CASES:
            payloads = t.payloads(data, case) if arm == "subproof" else {}
            check_inputs(root, arm, case, payloads)
            if payloads:
                extra.update(payloads)
                extra.add(str(LIB / (case.lower() + ".dag.json")))
            cases[case] = buildlog.read(root, logs, case, arm)
        compare_files(before, after, extra)
        result[arm] = dict(cases=cases, replay=audits_for(audits, root, arm), inventory=t.sha(t.encode(after)))
    for case, (side, _, _, _, ns, _, _) in CASES.items():
        arms = [builds / a / LIB / ("Measured" + case + ".olean") for a in ARMS]
        targets = [ns + ".exchanged", "Observers.retained" + side]
        lines, _ = checked(audits / "compare", "same-" + case, t.ROOT, ["lean", "-j1", "--run",
                           t.HERE.parent / "stress/Judgments.lean", *arms, *targets])
        require(lines == targets, "target comparison")
    return dict(schema="theseus.warm.modules/1", prior=t.sha(t.encode(before)),
                modules=list(NAMES), arms=result, acceptance=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    root = parser.parse_args().work.resolve()
    sys.stdout.buffer.write(t.encode(review(root, root, root, root)))
