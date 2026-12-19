"""Opt-in regression for the evaluator's strict stateful contract and client arms.

Reuse two existing programs, public models and caller declarations. This exercises
the actual open checks only. Check providers, links, safety, witnesses and rejection
separately in tests/framework/PublicClass.lean. No transfer or round credit.
"""
from argparse import ArgumentParser
from pathlib import Path
import shutil

import framework_evaluate as E
from framework_measure import ROOT, check, write

NS = "Theseus.Applications.Mixed"
PROOFS = ROOT / NS.replace(".", "/")
AUTO = "Framework.Automatic."


def sample(family, header, source, name, model, query, result, change=None):
    required = ["Class.DefaultCtor.start", "Class.Query.inspect", "Table.Introduction.liftWith",
                "Table.Operation.liftWith", "Scalar.cleanupTail", "WithInt.declare", "WithInt.read"]
    if change:
        required.append("Class.IntCall.invoke")
    target = (f"∀ {{V : {AUTO}Class.Realization {model}.shape}}, "
              f"{AUTO}WithInt program ({AUTO}Class.table V) → {AUTO}Class.DefaultCtor program V → ")
    if change:
        target += f"{AUTO}Class.IntCall program V {model}.{change} → "
    target += f"{AUTO}Class.Query program V {model}.{query} → {AUTO}Complete program {result}"
    return dict(id=family, namespace=NS, answer=result,
                header=["Library", "library", header], program=["Program", "program", source],
                groups={"Contract": dict(role="contract"),
                        "Caller": dict(role="client", judgment="complete", name=name, type=target,
                                       requires=["Theseus." + AUTO + x for x in required])})


def prepare(root, c):
    src = root / "sources" / c["id"]
    proofs = root / "proofs" / c["id"]
    src.mkdir(parents=True)
    proofs.mkdir(parents=True)
    for arm in ("header", "program"):
        source = c[arm][2]
        shutil.copyfile(ROOT / "examples/library" / source, src / source)
    shutil.copyfile(PROOFS / "ClassModels.lean", src / "Contract.lean")
    # Only localize the imports and program constant. Keep the proof verbatim.
    text = (PROOFS / "ClassClients.lean").read_text()
    start = text.index("theorem " + c["groups"]["Caller"]["name"] + " ")
    claim = text[start:text.index("\n\n", start)].replace(c["id"] + ".withValue", "program")
    (proofs / "Caller.lean").write_text(
        f"import Contract\nimport Program\nnamespace {NS}\nopen Framework.Automatic\n{claim}\nend {NS}\n")
    return E.proof_files(root, c, {"Caller": "contract"})


def run(folder):
    folder.mkdir(exist_ok=True)
    check(not any(folder.iterdir()), f"expected empty destination {folder}")
    cases = [sample("IntList", "int_list.hpp", "list_value.cpp", "fromList",
                    "Chains", "vacant", 41, "insert"),
             sample("Unique", "unique_int.hpp", "unique_value.cpp", "fromOwner",
                    "Owner", "target", 42)]
    text = (ROOT / "tests/LogicDependencies.lean").read_text()
    groups = {c["id"]: prepare(folder / "archive", c) for c in cases}
    info = {"attempt": {"groups": groups},
            "traversal": text[text.index("private def dependencies"):text.index("/-- Coverage follows")]}
    write(folder / "inputs.json", dict(cases=cases, groups=groups))
    env = E.environment()
    for c in cases:
        work = folder / c["id"]
        work.mkdir()
        for mod, g in groups[c["id"]].items():
            row = E.unit(work / mod, mod, g, c, info, [], env)
            check(row["status"] == "pass", f"{work / mod}: {row['status']}")
            check(row == E.unit(work / mod, mod, g, c, info, [], None), f"changed evidence {work / mod}")
        print(f"Checked native import, contract, open client and replay for {c['id']}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    run(parser.parse_args().folder.resolve())
