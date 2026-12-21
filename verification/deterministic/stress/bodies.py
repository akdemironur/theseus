"""Count each declaration in recorded proof modules. Does not launch Lean or certify a run."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


def need(condition, message):
    if not condition:
        raise ValueError(message)


def charge(parts):
    depth = binders = distinct = nodes = 0
    for part in parts:
        size = part["expanded"]
        n, d, h, b = size["nodes"], part["distinct"], size["depth"], size["binders"]
        need(all(type(x) is int for x in [n, d, h, b]) and
             0 < d <= n and 0 <= b < h <= n, "invalid expression counts")
        nodes += n
        distinct += d
        depth = max(depth, h)
        binders = max(binders, b)
    return dict(occurrences=nodes, distinctSum=distinct, maxDepth=depth, maxBinders=binders)


def measure(entries):
    names = [d["name"] for d in entries]
    need(len(names) == len(set(names)) and all(isinstance(n, str) and n for n in names),
         "duplicate or unnamed declaration")
    defs = [d for d in entries if d["body"] is not None]
    need(all(d["theorem"] is False or (d["theorem"] is True and d["body"] is not None)
             for d in entries), "missing theorem body")
    need(len(defs) > 0, "empty payload")
    return dict(declarations=len(names), values=len(defs), theorems=sum(d["theorem"] for d in entries),
                types=charge([d["type"] for d in entries]), bodies=charge([d["body"] for d in defs]))


def read(path, selected):
    tag = {"pair.json": "stages", "report.json": "stages", "result.json": "checks"}.get(path.name)
    need(tag and path.resolve() == path.absolute() and path.is_file(), "expected a direct report")
    report = json.loads(path.read_bytes())
    need(report["fresh"] is False and report["acceptance"] is False, "unexpected scope")
    folder = path.resolve().parent
    jobs = report[tag] if tag == "stages" else json.loads((folder / "records.json").read_bytes())[tag]
    stages = [j for j in jobs if j["log"] == "terms.log"]
    data = (folder / "terms.log").read_bytes()
    need(len(stages) == 1 and stages[0]["status"] == 0 and "limit" not in stages[0]
         and stages[0]["log_sha256"] == sha256(data).hexdigest(), "term log")
    need(selected and len(set(selected)) == len(selected) and set(selected) <= report["modules"].keys(),
         "missing or repeated module")
    command = stages[0]["command"]
    need([Path(a).name for a in command[:4]] == ["lean", "-j1", "--run", "Terms.lean"], "terms command")
    table = {}
    for line, supplied in zip(data.splitlines(), command[4:], strict=True):
        obj = json.loads(line)
        file = Path(obj["path"])
        name = file.stem
        need(name in report["modules"] and name not in table and re.fullmatch("[A-Za-z0-9_]+", name),
             "module identity")
        info = report["modules"][name]
        need(str(file) == supplied and (path.name == "report.json" or file.parent == folder)
             and file.name == name + ".olean" and file.is_absolute() and file.resolve() == file
             and file.is_file(), "object path")
        raw = file.read_bytes()
        need(info == dict(constants=len(obj["declarations"]), imports=obj["imports"],
                          bytes=len(raw), sha256=sha256(raw).hexdigest()), "changed module")
        table[name] = obj["declarations"]
    need(table.keys() == report["modules"].keys(), "payload inventory")
    need(len({Path(p).parent for p in command[4:]}) == 1, "mixed object paths")
    return dict(case=report.get("case") or report["receipt"]["case"], acceptance=False,
                modules={m: dict(bytes=report["modules"][m]["bytes"], **measure(table[m])) for m in selected})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("report", type=Path)
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    print(json.dumps(read(args.report, args.modules), sort_keys=True, allow_nan=False))
