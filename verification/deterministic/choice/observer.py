"""Pair a revalidated observer with two independently edited parents."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import probe
import reopen
from probe import CASES, ROOT, SRC, digest, require, run

BASE = ROOT / "tests/framework/observation"
ARMS = ("declaration", "choices", "subproof")


def source(case, arm):
    side = CASES[case][0]
    if arm == "subproof":
        src = reopen.source(case)
    else:
        src = probe.generate(case, "resolve" if arm == "declaration" else "reuse")
    first, rest = src.split("\n", 1)
    require(first in ("import Measured", "import MeasuredRecall"), "command import")
    head, hand = rest.split("  intro m site n support _" if side == "A" else "  intro m s h support")
    require(head.count("cost_theorem retained" + side) == 1, "observer placement")
    body, report = hand.split("#print axioms retained")
    require("sel.observe" in body and "preserve" + side in body, "original observer")
    return ("import GetterData\n" + head +
            f'  exact reopen_decl% "getter{side}.dag.json" [Pair.edit{side}, Pair.Edits.get{side}, '
            f'editedField{side}, sel]\n\n#print axioms retained' + report)


def read_export(path):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    require(len(rows) == 2, "producer record count")
    result = {}
    for side, row in zip("AB", rows, strict=True):
        name = "Observers.Store."
        require(set(row) == {"source", "usedBy", "payload"} and row["source"] == name + "carry" + side
                and row["usedBy"] == name + "original" + side, "wrong producer")
        result["getter" + side + ".dag.json"] = row["payload"].encode()
    return result


def material(arm, producers, nodes):
    inputs = read_export(producers)
    for name in CASES:
        inputs["Measured" + name + ".lean"] = source(name, arm).encode()
        inputs["Check" + name + ".lean"] = probe.audit(name).encode()
        if arm != "declaration":
            fname = name.lower() + ".json"
            inputs[fname] = (SRC / fname).read_bytes()
        if arm == "subproof":
            node = name.lower() + ".dag.json"
            inputs[node] = (nodes / node).read_bytes()
    return inputs


def environment():
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    roots = list(map(Path, env["LEAN_PATH"].split(os.pathsep)))
    require(all(r.is_absolute() and r.is_dir() for r in roots), "absolute search roots")
    for name in ("OldGetter", "GetterExport", "MeasuredCount", "MeasuredReset", "GetterAudit"):
        require(not any((r / (name + ".olean")).exists() for r in roots), "prior result visible " + name)
    return env


def consumers(arm, export, nodes, out):
    env = environment()
    inputs = material(arm, export, nodes)
    out.mkdir()
    for filename, data in inputs.items():
        (out / filename).write_bytes(data)
    flags = ["lean", "-j1", "-DElab.async=false", "-R", out]
    for case in CASES:
        label = "Measured" + case
        src = out / (label + ".lean")
        run(out, label, [*flags, "-o", src.with_suffix(".olean"), src], env)


def audits(arm, export, nodes, out):
    env = environment()
    env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
    for filename, data in material(arm, export, nodes).items():
        require((out / filename).read_bytes() == data, "changed input " + filename)
    flags = ["lean", "-j1", "-DElab.async=false", "-R", out]
    modules = ["Measured" + k for k in CASES]
    for label in ["CheckCount", "CheckReset", "GetterAudit"]:
        src = out / (label + ".lean")
        if label == "GetterAudit":
            shutil.copyfile(BASE / src.name, src)
        run(out, label, [*flags, "-o", src.with_suffix(".olean"), src], env)
        modules.append(label)
    run(out, "replay", ["leanchecker", "-v", *modules], env)
    pins = {p.name: digest(p) for p in sorted(out.iterdir())}
    (out / "pins.json").write_text(json.dumps(pins, sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("consumers", "audits"))
    parser.add_argument("arm", choices=ARMS)
    for field in ("export", "nodes", "out"):
        parser.add_argument(field, type=lambda s: Path(s).resolve())
    a = parser.parse_args()
    require(ROOT not in a.out.parents and a.out != ROOT, "choose an external folder")
    (consumers if a.action == "consumers" else audits)(a.arm, a.export, a.nodes, a.out)
