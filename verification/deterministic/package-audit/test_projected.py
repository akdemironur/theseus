"""Use the same four paths as projected.py. All negative mutations stay in memory."""
from pathlib import Path
import json
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import projected as p
from check import need, same


def exercise(ref, data):
    valid = p.verify(ref, data)
    same([len(valid["opening"]), len(valid["inventory"]), len(valid["invocations"]),
          len(valid["replay"]), len(valid["audit"]), valid["newBodyCredits"]],
         [19, 81, 11, 8, 8, 0], "positive coverage")
    same(sum(len(a["axioms"]) for a in valid["audit"].values()), 18, "reported assumptions")
    rejected = {}

    def reject(label, action, reason):
        try:
            action()
        except ValueError as exc:
            need(reason in str(exc), f"wrong failure for {label}: {exc}")
            rejected[label] = str(exc)
            return
        raise AssertionError("accepted " + label)

    def change(label, item, reason, **fields):
        with patch.dict(item, fields):
            reject(label, lambda: p.verify(ref, data), reason)

    x = data["inputs"]
    change("wrong-root", x, "projected inputs", edit=str(ref["out"]))
    change("hidden-public-provider", x, "projected inputs", public=x["public"] + ["OwnerDestroy.olean"])
    change("missing-public-native", x, "projected inputs", public=x["public"][:-1])
    change("stage-order", x, "projected inputs", roles=x["roles"][::-1])
    change("wrong-source-order", x, "projected inputs", sources=x["sources"][::-1])
    change("incomplete", data, "completion marker", modules=data["modules"][:-1])
    inv, records = data["inventory"], data["records"]
    for leaf, reason in [("public/ClientAB.olean", "edited public object"),
                         ("src/ProjectedEdit.lean", "consumer source"),
                         ("objects/DerivedCombined.olean", "status DerivedCombined")]:
        change("stale-" + leaf, inv, reason, **{leaf: "0" * 64})
    change("missing-job", data, "job set", records={k: v for k, v in records.items() if k != "BridgeMode"})
    for name, extra in [("ProjectedOpen", "work/proofs"), ("check-open", "work/native"),
                        ("BridgeLink", "work/witness"), ("check-link", "controls")]:
        command = records[name]["command"]
        change("visibility-" + name, command, "command " + name,
               LEAN_PATH=x["edit"] + "/" + extra + ":" + command["LEAN_PATH"])
    change("stale-result-path", records["ProjectedEdit"]["command"], "command ProjectedEdit",
           LEAN_PATH=records["BridgeLink"]["command"]["LEAN_PATH"])
    job = records["DerivedCombined"]
    change("parallel", job["command"], "command DerivedCombined", args=["-j2", *job["command"]["args"][1:]])
    change("wrong-cwd", job["command"], "command DerivedCombined", cwd=x["edit"])
    change("stderr", job, "stderr DerivedCombined", stderr="warning")
    change("failed-command", job["status"], "status DerivedCombined", exit=1)
    change("boolean-exit", job["status"], "status DerivedCombined", exit=False)
    change("time", job["status"], "status DerivedCombined", elapsedMs=job["status"]["elapsedMs"] + 1)
    change("overlap", job["status"], "order DerivedCombined", startMs=records["DerivedShape"]["status"]["startMs"])
    change("premature", records["DerivedShape"]["status"], "order DerivedShape", startMs=ref["stop"] - 1)
    for name in ("check-open", "check-link", "check-results"):
        lines = records[name]["stdout"].splitlines()
        change("omission-" + name, records[name], "replay acknowledgements", stdout="\n".join(lines[:-1]))
        change("repeat-" + name, records[name], "replay acknowledgements", stdout="\n".join(lines + lines[:1]))
    for name, old, new, reason in [
        ("DerivedCombined", '"required"', '"closed"', "trace"),
        ("DerivedCombined", '{"declarations"', '{"root":"wrong","declarations"', "duplicate field"),
        ("BridgeLink", "Combined.Install.specAB", "Combined.Install.specBA", "trace"),
        ("BridgeControls", "Owner.Native.Installed.ops", "Owner.Native.combinedAB.ops", "trace"),
        ("BridgeResults", "matched DerivedPair.Consumer.caller", "matched DerivedPair.Consumer.safe", "trace"),
        ("ProjectedEdit", "'Edited.rejectOldPrefix'", "'Other.Edited.rejectOldPrefix'", "axiom report"),
        ("ProjectedEdit", "propext", "sorryAx", "unexpected axioms"),
        ("ProjectedOpen", "propext, ", "", "axiom report"),
    ]:
        output = records[name]["stdout"]
        need(old in output, "missing mutation site " + name)
        change(name + "-" + old, records[name], reason, stdout=output.replace(old, new, 1))
    graph = {"open": ["Public"], "Public": ["OwnerProvider"]}
    reject("hidden-indirect", lambda: p.closure(graph, "open", {"open", "Public"}), "invisible or late")
    same(p.verify(ref, data), valid, "unchanged evidence")
    return dict(schema="theseus-projected-reader-controls-1", rejected=rejected, count=len(rejected))


if __name__ == "__main__":
    basis = p.reference(p.arguments())
    print(json.dumps(exercise(basis, p.collect(basis)), sort_keys=True, indent=2))
