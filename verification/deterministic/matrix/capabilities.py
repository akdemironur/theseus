"""Join the unchanged public matrix, development commands and reviewed source locations."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "development"))
import phases
from predecessor import canonical, key, read, require, same

GROUPS = {"0": (0,), "1-4": range(1, 5), "5-8": range(5, 9),
          "9-11": range(9, 12), "12-13": (12, 13)}
SCOPE = ("checked-slice", "partial", "reserved")
FIELDS = set("id guide use result anchors limits status".split())
PIN = "cc8c9695c478b82b58fe3428b4d0e594202c14acf4b7f78674503bfc1e7e4cd6"


def public_file(path):
    require(type(path) is str and path and Path(path).as_posix() == path and
            path.split("/")[0] in {"Theseus", "tests", "verification", "scripts", "docs", "fuzz"} and
            ".." not in Path(path).parts, "invalid repository path")
    file = canonical(ROOT / path)
    require(file.is_file(), "missing " + path)
    return file.read_bytes()


def routes():
    jobs = {}
    for n in range(14):
        desc = phases.description(n)
        for name, job in desc["jobs"].items():
            for row in job["rows"]:
                jobs.setdefault(row, []).append(dict(phase=n, job=name))
        for row, references in desc["related"].items():
            for item in references:
                require(item["job"] in phases.description(item["phase"])["jobs"], "missing related job")
                jobs.setdefault(row, []).append(item)
    return jobs


def locate(files, anchor):
    require(type(anchor) is list and len(anchor) == 2, "invalid source anchor")
    path, snippet = anchor
    require(type(snippet) is str and len(snippet.strip()) >= 5 and "\n" not in snippet,
            "empty or multiline source anchor")
    data = files(path)
    word = snippet.encode()
    require(data.count(word) == 1, f"missing or ambiguous {path} {snippet!r}")
    start = data.index(word)
    return dict(file=path, text=snippet, line=1 + data.count(b"\n", 0, start),
                byteStart=start, byteEnd=start + len(word))


def join(groups, get=public_file):
    plan = phases.matrix.load()
    slots = phases.matrix.expand(plan)["slots"]
    counts = Counter(s["row"] for s in slots)
    jobs = routes()
    saved = {}

    def files(name):
        if name not in saved:
            saved[name] = get(name)
        return saved[name]

    same(list(groups), list(GROUPS), "phase partition")
    items = []
    for group, numbers in GROUPS.items():
        rows = [row for row in plan["rows"] if row["phase"] in numbers]
        entries = groups[group]
        require(type(entries) is list and len(entries) == len(rows), f"missing rows in {group}")
        for row, item in zip(rows, entries, strict=True):
            label = row["id"]
            require(type(item) is dict and item.keys() == FIELDS and item["id"] == label,
                    "wrong capability for " + label)
            require(item["status"] in SCOPE, "invalid status for " + label)
            for field in ["use", "result", "limits"]:
                value = item[field]
                require(type(value) is str and value.strip() and "\n" not in value, "empty " + field)
            guide = item["guide"]
            require(type(guide) is str and guide.endswith(".md") and files(guide).strip(), "missing guide")
            anchors = item["anchors"]
            require(type(anchors) is list and len(anchors) >= 2 and
                    len({key(a) for a in anchors}) == len(anchors), "missing or duplicated anchors for " + label)
            located = [locate(files, a) for a in anchors]
            examples = [dict(id=k, **plan["cases"][k]) for k in row["applications"]]
            items.append(dict(phase=row["phase"], id=label, status=item["status"], guide=guide,
                              use=item["use"], result=item["result"], limits=item["limits"],
                              anchors=located, jobs=jobs.get(label, []), specification=row,
                              applications=examples, plannedSlots=counts[label]))
    same([item["id"] for item in items], [row["id"] for row in plan["rows"]], "matrix coverage")
    require(counts.keys() == {i["id"] for i in items} and set(jobs) <= counts.keys(), "unknown row")
    return dict(schema="theseus.development-capabilities/1", credit=False, matrix=phases.matrix.PIN,
                totals=dict(rows=len(items), plannedSlots=len(slots), files=len(saved),
                            anchors=sum(len(i["anchors"]) for i in items),
                            routedRows=sum(bool(i["jobs"]) for i in items),
                            status=dict(Counter(i["status"] for i in items))),
                files={p: sha256(data).hexdigest() for p, data in saved.items()}, rows=items)


def load():
    groups = {group: read(HERE / ("capabilities-" + group + ".json")) for group in GROUPS}
    data = join(groups)
    require(key(data) == PIN, "review source or capability drift")
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    select = cli.add_mutually_exclusive_group()
    select.add_argument("--row")
    select.add_argument("--phase", type=int, choices=range(14))
    select.add_argument("--all", action="store_true")
    args = cli.parse_args()
    data = load()
    if args.all:
        output = data
    else:
        keep = [r for r in data["rows"] if (args.phase is None or r["phase"] == args.phase)
                and (args.row is None or r["id"] == args.row)]
        require(keep, "unknown capability")
        fields = ["phase", "id", "status", "guide", "plannedSlots"]
        if args.row is None and args.phase is None:
            keep = [{name: row[name] for name in fields} for row in keep]
        used = {r["guide"] for r in keep} | {a["file"] for r in keep for a in r.get("anchors", [])}
        output = dict(data, rows=keep, files={k: data["files"][k] for k in used})
    print(json.dumps(dict(output, catalog=PIN), sort_keys=True, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError) as error:
        sys.exit(f"capability check failed: {error}")
