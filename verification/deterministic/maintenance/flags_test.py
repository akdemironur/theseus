"""Check recorded include-flag jobs and reject in-memory changes. No importer runs."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from flags import raw, read, require, review, same, settings


def controls(history, out):
    pins = settings(out)
    report = review(history, out, pins)
    same(read(out / "flags.json"), report, "flag record")
    rejected = {}
    original = Path.read_bytes

    def reject(label, file, new, reason):
        target = out / file
        require(raw(target) != new, "unchanged control " + label)
        with patch.object(Path, "read_bytes", lambda p: new if p == target else original(p)):
            try:
                review(history, out, pins)
            except ValueError as e:
                same(str(e), reason, "wrong rejection " + label)
                rejected[label] = reason
                return
        raise ValueError("accepted " + label)

    for name in ("HistBind", "HistLayout"):
        new, old = "lean/" + name + ".lean", "rejected/" + name + ".lean"
        reject(name + "-stale", new, raw(out / old), "unexpected change beyond flags")
        reject(name + "-rewritten", old, raw(out / new), "stale bytes changed")
        reject(name + "-term", new, raw(out / new).replace(b'id := "d1"', b'id := "d9"', 1),
               "unexpected change beyond flags")
        log = "logs/" + name + "-stale/command.json"
        row = read(out / log)
        reason = "command or result " + name + "-stale"
        reject(name + "-status", log, json.dumps(dict(row, exit=0)).encode(), reason)
        argv = row["argv"] + ["--include", report["jobs"][name]["removed"]]
        reject(name + "-arguments", log, json.dumps(dict(row, argv=argv)).encode(), reason)
    path = "HistBind/examples/deterministic/count.hpp"
    reject("header", path, raw(out / path).replace(b"needle", b"key"), "effective source or include probe")
    for label, key in [("toolchain", "/bin/lean"), ("compiler", "/clang++-22"), ("importer", "/bin/theseus")]:
        data = read(out / "inputs.json")
        item, = [tool for path, tool in data["binaries"].items() if path.endswith(key)]
        item["sha256"] = "0" * 64
        reject(label, "inputs.json", json.dumps(data).encode(), "binary or environment mismatch")
    return dict(schema="theseus.include-flags-controls/1", setup=report["setup"], rejected=rejected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    parser.add_argument("out", type=Path)
    a = parser.parse_args()
    print(json.dumps(controls(a.history.resolve(), a.out.resolve()), indent=2, sort_keys=True))
