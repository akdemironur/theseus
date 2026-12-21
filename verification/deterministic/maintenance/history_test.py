"""In-memory controls for history_check.py. Supply REFERENCE OUTPUT as for history.py."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from history_check import check, read, require, same


def controls(ref, out):
    report = check(ref, out)
    same(report["stale"], ["HistMove-stale", "HistCompare-stale", "HistDrop-stale"], "stale coverage")
    result = {}
    original = Path.read_bytes

    def reject(label, rel, data, expected):
        target = out / rel
        require(data != original(target), "unchanged negative " + label)
        with patch.object(Path, "read_bytes", lambda p: data if p == target else original(p)):
            try:
                check(ref, out)
            except ValueError as exc:
                require(str(exc).startswith(expected), f"wrong rejection for {label}: {exc}")
                result[label] = str(exc)
                return
        raise ValueError("accepted " + label)

    def change(label, rel, before, after, expected):
        reject(label, rel, original(out / rel).replace(before, after, 1), expected)

    source = "/examples/deterministic/count.hpp"
    change("binder", "HistBind" + source, b"needle", b"key", "source edit HistBind")
    change("movement", "HistMove" + source, b"\n\ntemplate<class Iterator", b"\ntemplate<class Iterator",
           "source edit HistMove")
    at = b'count.hpp:13:55" }\n' + 33 * b' '
    change("operator", "lean/HistCompare.lean", at + b'"=="', at + b'"!="',
           "unexpected translation delta HistCompare")
    change("location", "lean/HistLayout.lean", b"owner.hpp:11:", b"owner.hpp:13:",
           "unexpected translation delta HistLayout")
    change("dropped body", "lean/HistDrop.lean", b"Stmt.seq [Theseus.Stmt.block []]", b"Stmt.seq []",
           "unexpected translation delta HistDrop")
    change("declaration", "lean/HistDrop.lean", b'"~OwnerCell"', b'"~Owner"', "native labels")
    change("include root", "logs/HistBind-write/command.json", b"deterministic/a\"", b"deterministic/b\"",
           "command or result HistBind-write")
    change("false success", "logs/HistDrop-stale/command.json", b'"exit": 1', b'"exit": 0',
           "command or result HistDrop-stale")
    change("wrong failure", "logs/HistMove-stale/stderr", b"Missing or stale", b"Syntax error in",
           "diagnostic HistMove-stale")
    reject("wrong object", "oleans/HistMove.olean", original(out / "oleans/HistBind.olean"),
           "command or result HistMove-lean")
    manifest = read(out / "history.json")
    manifest["sequence"][0:2] = ["HistMove", "HistBind"]
    reject("reordered versions", "history.json", json.dumps(manifest).encode(), "history record")
    return dict(history=report["history"], rejected=result)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reference", type=Path)
    cli.add_argument("output", type=Path)
    a = cli.parse_args()
    print(json.dumps(controls(a.reference.resolve(), a.output.resolve()), indent=2, sort_keys=True))
