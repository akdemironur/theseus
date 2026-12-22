"""Mutate only the in-memory interpretation of a focused binding observation."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bound
from bound import reader, w, same, require


def mutations(base, meter, out):
    result = bound.report(base, meter, out)
    rejected = []

    def fails(key, f, message):
        try:
            f()
        except ValueError as exc:
            require(message in str(exc), f"unexpected error at {key}: {exc}")
            rejected.append(key)
            return
        raise ValueError("accepted " + key)

    for arm in w.ARMS:
        for case in bound.CASES:
            mod = "Measured" + case.name
            tag = arm + "/" + case.name
            code = (out / arm / (mod + ".lean")).read_bytes()
            lines = reader.text(out / (arm + "-logs") / (mod + ".stdout")).splitlines()
            i, = [i for i, line in enumerate(lines) if '"name":"' + case.roots()[0] + '"' in line]
            parent = reader.parse(lines[i])
            require(code.count(b"Bound.Current a ") == code.count(b"old.exchange now.valid accepted.1") == 1,
                    "source binding")
            same(b"reopen_file%" in code, arm == "subproof", "plan choice")
            same(b"resolve_file%" in code, arm != "subproof", "search choice")
            same(b"reopen_decl%" in code, arm != "direct", "observer choice")
            for key in ("search", "validation", "elaboration", "checking"):
                modified = lines.copy()
                modified[i] = json.dumps(dict(parent, **{key: parent[key] + 1}))
                fails(tag + "/" + key, lambda: reader.measure(case, arm, code, "\n".join(modified)),
                      "incorrect split" if arm == "subproof" else "heartbeat counters")
    records = result["records"]
    ordered = sorted(((f, k) for f, jobs in records.items() for k in jobs),
                     key=lambda p: records[p[0]][p[1]]["usage"]["startNs"])
    roots = [p.name for p in out.iterdir()]
    fails("missing", lambda: reader.complete(out, roots, records, ordered[1:]), "command inventory")
    fails("reversed", lambda: reader.complete(out, roots, records, ordered[::-1]), "nonserial")
    tag = ordered[-1]
    modified = deepcopy(records)
    modified[tag[0]][tag[1]]["usage"]["startNs"] = 0
    fails("overlap", lambda: reader.complete(out, roots, modified, ordered), "nonserial")
    log = reader.text(out / "subproof-logs/RankAudit.stdout")
    fails("missing rank", lambda: reader.audit("RankAudit", log.splitlines()[0]), "rank evidence")
    return rejected


if __name__ == "__main__":
    require(len(sys.argv) == 4, "supply ranked, meter and output directories")
    with patch("subprocess.Popen", side_effect=AssertionError("process")):
        print(json.dumps(mutations(*map(Path, sys.argv[1:])), indent=2))
