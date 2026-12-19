"""Shrink a synthetic wrong-observation goal with a fixed pair of receivers and a tie."""
from argparse import ArgumentParser
from pathlib import Path

from attempt import claims
from generators import prepare, replay, variants
from inputs import HERE, ROOT, E, check, control, digest, identifier, model, pattern, read, write
from predictions import generated
from streams import Draw, render

KEY = "RecordStream00"
TESTED = ("Program", "RecordModel", "Caller", "Witness", "Wrong")


def sample(item, work, producing):
    cpp = render("record", item)
    answer, = generated("record", item)["allowed"]
    expected, = [r for r in read(HERE/"selection.json")["cases"] if r["id"] == KEY]
    check(item[:3] == (1, 1, 0) and identifier(pattern(cpp)) == expected["shape"], "changed source feature")
    check(answer == 0, "changed tie behavior")
    if producing:
        work.mkdir()
    root = work/"archive"
    src = root/"sources"/KEY
    dst = root/"proofs"/KEY
    if producing:
        src.mkdir(parents=True)
        dst.mkdir(parents=True)
        (work/KEY).mkdir()
    template = read(work.parent/"inputs"/"cases.json")
    case, = [c for c in template["cases"] if c["id"] == KEY]
    program = case["program"][2]
    for name, data in {program: cpp, "record_pair.hpp": (HERE/"record/record_pair.hpp").read_text(),
                       "RecordModel.lean": model("record", "record"), "Wrong.lean": control("record", answer)}.items():
        E.save_or_check(src/name, data.encode(), producing)
    script = claims("record", answer)
    case["groups"] = {m: g for m, g in case["groups"].items() if m in TESTED}
    for mod in ("Caller", "Witness"):
        E.save_or_check(dst/(mod+".lean"), script[mod].encode(), producing)
    groups = E.proof_files(root, case, {"Caller": "contract", "Witness": "interactive"})
    env = E.environment() if producing else None
    text = (ROOT/"tests/LogicDependencies.lean").read_text()
    info = {"attempt": {"groups": {KEY: groups}},
            "traversal": text[text.index("private def dependencies"):text.index("/-- Coverage follows")]}
    results = {}
    for mod in TESTED:
        entry = E.unit(work/KEY/mod, mod, groups[mod], case, info, [], env)
        status = "matched control" if mod == "Wrong" else "pass"
        check(entry["status"] == status, f"stage or class changed at {work}/{mod}")
        if mod == "Wrong":
            check(entry["stage"] == "proof" and entry["residuals"] == 1, "lost the wrong-result goal")
        results[mod] = {"stage": entry.get("stage"), "status": status,
                        "log": digest(work/KEY/mod/"stages.json")}
    return dict(draw=list(item), digest=digest(src/program), results=results)


def campaign(folder, producing):
    from inputs import materialize, receipts
    if producing:
        folder.mkdir()
        materialize(folder/"inputs")
    check(E.same_json(receipts(folder/"inputs"), read(HERE/"selection.json")), "changed synthetic inputs")
    item = replay("record", 0)
    rounds = []
    while True:
        rounds.append(sample(item, folder / str(len(rounds)), producing))
        choices = variants("record", item)
        if not choices:
            break
        item = min(choices, key=lambda x: (sum(x), x))
    check(item == Draw(1, 1, 0, 0, 0) and len(rounds) > 1, "not minimal in the fixed-feature domain")
    confirmation = sample(item, folder/"confirm", producing)
    check(confirmation["digest"] == rounds[-1]["digest"], "changed minimum")
    expected, = [r for r in read(HERE/"selection.json")["cases"] if r["id"] == KEY]
    check(rounds[0]["digest"] == expected["source"], "changed original")
    result = dict(kind="synthetic", point="83712503:0", rounds=rounds, confirmation=confirmation,
                  minimum=list(item), engine=identifier(E.engine()))
    if producing:
        write(folder/"summary.json", result)
    check(E.same_json(result, read(folder/"summary.json")), "changed shrink report")
    print("Synthetic record tie", rounds[0]["draw"], "to", list(item), "checked", len(rounds)+1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["run", "check"])
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    prepare()
    campaign(args.directory.resolve(), args.action == "run")
