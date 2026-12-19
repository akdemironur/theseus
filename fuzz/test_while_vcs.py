"""Read-only sensitivity checks on an existing paired Ephyra run."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import while_vcs as vc


def controls(work):
    summary = vc.validate(work)
    with TemporaryDirectory() as tmp:
        _, _, pair = vc.plan(json.loads((work / "settings.json").read_text()), tmp)[0]
    folder = work / summary["rows"][0]["name"]
    record = json.loads((folder / "record.json").read_text())
    changes = [
        ("search", "native", []),
        ("list", "allocations", "allocation boundary 0\n"),
        ("search", "inputs", "case.cpp", "old"),
        ("WhileDrain", "closed", 4),
        ("commands", "WhileSearch", "stdout", record["commands"]["WhileDrain"]["stdout"]),
        ("commands", "WhileDrain", "cmd", []),
        ("commands", "Check", "stdout", ""),
        ("commands", "ReplayRank", "status", 0),
        ("rejected", "MissingRank", "goal", "True"),
        ("artifacts", "MissingRank.lean", "wrong span"),
        ("commands", "Concrete", "olean_bytes", 0),
    ]
    for *path, changed in changes:
        copy = deepcopy(record)
        sub = copy
        for name in path[:-1]:
            sub = sub[name]
        sub[path[-1]] = changed
        try:
            vc.check_pair(folder, copy, pair)
        except ValueError:
            continue
        raise AssertionError(path)
    print(len(changes), "stale while records rejected")


if __name__ == "__main__":
    controls(Path(sys.argv[1]).resolve())
