"""Use the same four paths as projected.py. All negative mutations stay in memory."""
from pathlib import Path
import json
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import projected as p
from check import need, same


def exercise(ref, data, *, initial=None, ordered=False):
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
    if initial is not None:
        old = p.collect(initial)
        first = p.verify(initial, old)
        both = p.compare(first, valid, ordered=ordered)
        same(sum(len(a["axioms"]) for a in first["audit"].values()), 17, "original assumptions")
        same(len(first["inventory"]), 81, "original coverage")
        def cross(label, item, reason, **fields):
            with patch.dict(item, fields):
                reject(label, lambda: p.compare(first, valid), reason)

        for job in ("DerivedCombined", "BridgeLink", "ProjectedOriginal"):
            cmd = old["records"][job]["command"]
            with patch.dict(cmd, LEAN_PATH=cmd["LEAN_PATH"] + ":" + x["edit"] + "/controls"):
                reject("early-controls-" + job, lambda: p.verify(initial, old), "command " + job)
        original_log = old["records"]["ProjectedOriginal"]
        with patch.dict(original_log, stdout=original_log["stdout"].replace("rejectEditedRead", "moved")):
            reject("wrong-initial-claim", lambda: p.verify(initial, old), "wrong axiom declaration ProjectedOriginal.moved")
        cross("different-prior", first["inputs"], "prior build", build=x["edit"])
        cross("different-consumer", first["inputs"], "changed caller", sources=x["sources"][1:])
        cross("wrong-origin", first["original"], "B proof origins", providers={})
        cross("wrong-role", first["opening"]["AB"], "opening role", role="link")
        cross("mixed-result", first["audit"], "audit across edit", BridgeResults={})
        cross("mixed-imports", first["imports"], "imports across edit", BridgeLink=[])
        cross("mixed-closures", first["closures"], "closures across edit", ProjectedOpen=[])
        cross("shared-view", first, "shared projection output", output=valid["output"])
        cross("stale-initial-AB", first["opening"]["AB"], "changed public objects",
              sha256=valid["opening"]["AB"]["sha256"])
        cross("different-public", first["opening"]["OwnerPublic"], "changed public objects", sha256="0"*64)
        # Synthetic boundary values test only the comparator. Preserve the actual chronology.
        with patch.dict(valid["edited"], relinkStartMs=both["initialFinishMs"] - 1):
            reject("relink-too-soon", lambda: p.compare(first, valid, ordered=True), "before relink")
        with patch.dict(valid["edited"], relinkStartMs=both["initialFinishMs"]):
            need(p.compare(first, valid, ordered=True)["initialBeforeRelink"], "adjacent intervals")
        same(p.compare(p.verify(initial, old), valid, ordered=ordered), both, "unchanged comparison")
    same(p.verify(ref, data), valid, "unchanged evidence")
    return dict(schema="theseus-projected-reader-controls-1", rejected=rejected, count=len(rejected))


if __name__ == "__main__":
    args = p.arguments()
    basis = p.reference(args)
    initial = None if args.initial is None else p.reference(args, initial=args.initial)
    print(json.dumps(exercise(basis, p.collect(basis), initial=initial, ordered=args.ordered),
                     sort_keys=True, indent=2))
