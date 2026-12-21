#!/usr/bin/env python3
"""Read only the public, reviewed inventory. No subprocesses or artifact discovery."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DATA = HERE / "applications.json"
REVIEW = "8823c08c1849661f0e7f57235b8c602f200e41eda751b13fe548e6b7f4b0f2e7"
PLAN = "verification/deterministic/matrix/plan.json"
INVOKE = "tests/framework/invoke/"
IDS = "award erase reverse queue growth unique tree failed-body search fifo combined".split()
ROLES = set("operation client link outcome witness audit diagnostic".split())
PROSE = set("category selection model ownership invariant lemmas derived manual result "
            "negative runtime costScope gap".split())


def require(ok, why):
    if not ok:
        raise ValueError(why)


def parse(raw):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "duplicate key")
        return dict(pairs)
    return json.loads(raw, object_pairs_hook=unique)


def wire(book):
    return (json.dumps(book, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source(rel):
    require(isinstance(rel, str) and rel.startswith(("Theseus/", "examples/",
            "tests/framework/", "verification/deterministic/", "docs/")) and
            re.fullmatch(r"[\w./-]+\.(lean|cpp|hpp|py|md|json)", rel) and
            not {"", ".", ".."}.intersection(rel.split("/")), "unsafe path")
    f = ROOT / rel
    require(f.resolve() == f and f.is_file() and f.stat().st_size <= 4 * 1024**2,
            f"missing, oversized or indirect {rel}")
    return f.read_bytes()


def declarations(data):
    """Narrow index of literal public declarations in these pinned files only."""
    names = {}
    scope = []
    for line, s in enumerate(data.splitlines(), 1):
        if m := re.fullmatch(r"namespace ([\w.]+)", s):
            scope.append(m[1])
        elif s.startswith("end ") and scope and scope[-1] == s[4:]:
            scope.pop()
        elif m := re.match(r"^(?:theorem|lemma|def|abbrev|structure) ([\w.']+)", s):
            name = ".".join([*scope, m[1]])
            require(name not in names, f"ambiguous declaration {name}")
            names[name] = line
    return names


def index(book):
    refs = set(book["shared"])
    for row in book["rows"]:
        refs.update([row["source"], row["guide"], *row["clients"],
                     *row["headers"], *row["support"]])
        for items in row["evidence"].values():
            refs.update(item.split("#")[0] for item in items)
    require(set(book["pins"]) == refs, "source inventory")
    texts = {}
    for path in sorted(refs):
        data = source(path)
        require(sha(data) == book["pins"][path], f"source drift {path}")
        texts[path] = data.decode()
    return texts


def check_job(row, texts, expected, worker):
    job = row["job"]
    if not expected:
        require(job is None and row["assistance"] == "interactive" and
                ("lake env leanchecker -v" in row["invocation"] or
                 row["invocation"].endswith("--case " + ("views" if row["id"] == "reverse"
                                                         else row["id"]))), "wrong manual route")
        return {}
    key, command = row["id"], job["command"]
    require(expected["class"] == row["assistance"] and expected["source"] in row["clients"]
            and expected.get("header", expected["source"]) in [row["source"], *row["headers"]],
            "expected profile")
    require(command == f'lake env lean -j1 --run {INVOKE}One.lean {key} "$out/{key}"'
            and command in texts[row["guide"]], "wrong invocation")
    unit, label = worker["proof"][0], job["name"]
    require(label == ("CombinedAB" if key == "combined" else unit), "command namespace")
    src = INVOKE + unit + ".lean"
    audit = INVOKE + worker["audit"] + ".lean"
    root = "Check.verify env " + chr(96) + "InvokeCases." + label
    require(audit + "#@audit" in row["evidence"]["audit"] and
            f"#cpp_result {label} (" in texts[audit] and
            f"#cpp_expect {label}.caller :" in texts[audit] and
            root in texts[audit], "audit binding")
    for stem in worker["support"] + worker["proof"][1:]:
        require(INVOKE + stem + ".lean" in row["support"], "worker support")
    matches = list(re.finditer(rf"^cpp_invoke {label} ", texts[src], re.M))
    require(len(matches) == 1 and "namespace InvokeCases\n" in texts[src] and
            f"=> {expected['answer']}" in texts[src], "command site")
    line = texts[src][:matches[0].start()].count("\n")+1
    suffixes = ["caller", "linked", "verified", "safe", "outcome", "witness"]
    if key != "combined":
        require(f"#cpp_expect {label}.body :" in texts[audit], "body expectation")
        suffixes.append("body")
    return {f"{src}#InvokeCases.{label}.{name}": line for name in suffixes}


def linked_roles(key, roles):
    """Keep the new links distinct from launch results and abstract examples."""
    if key == "search":
        base = "tests/framework/algorithms/SeekClient"
        ns = ".lean#Theseus.Tests.SeekSchema.Client."
        for name in ("Pointer", "Cursor", "Guarded"):
            require(base + "Link" + ns + "verified" + name in roles["link"] and
                    base + "Link" + ns + "safe" + name in roles["outcome"] and
                    base + "Audit" + ns + "exact" + name in roles["outcome"],
                    f"missing schema link {name}")
        require(base + "Compare.lean#@audit" in roles["audit"], "missing endpoint comparison")
    if key == "fifo":
        base = "tests/framework/protocol/ProtocolEqual"
        ns = ".lean#ProtocolCheck.Equal."
        require(base + ns + "keys" in roles["link"] and
                base + "Link" + ns + "twoPushes" in roles["witness"] and
                base + "Link" + ns + "reusedKey" in roles["diagnostic"] and
                base + "Audit.lean#@audit" in roles["audit"], "missing linked equal responses")


def check(book):
    require(book["schema"] == "theseus.public-applications/1" and
            book["scope"] == "public-development-source-only" and
            book["acceptance"] is book["transfer"] is False and
            book["costTotals"] is None, "unsupported credit")
    require([r["id"] for r in book["rows"]] == IDS, "task order")
    texts = index(book)
    plan = parse(texts[PLAN])
    rows = {item["id"]: item for item in plan["rows"]}
    require(IDS == rows["public"]["applications"] == rows["diagnostic-test"]["applications"],
            "public panel")
    expected = {c["name"]: c for c in parse(texts[INVOKE+"expected.json"])["cases"]}
    jobs = {j["id"]: j for j in parse(texts[INVOKE+"jobs.json"])}
    require(list(jobs) == list(expected) == rows["invoke"]["applications"], "invocation panel")
    locations = {}
    for r in book["rows"]:
        key = r["id"]
        case = plan["cases"][key]
        who = r["source"]
        require(r["selection"] == case["selection"] and who == case.get("source", who)
                and texts[who].count(r["site"]) == 1, f"wrong selection {key}")
        require(r["fullChargedCost"] is None and r["blindedPair"] is None, "unobserved result")
        require(all(isinstance(r[k], str) and r[k].strip() for k in PROSE), "incomplete review")
        require(r["clients"] and all("int main(" in texts[f] for f in r["clients"]), "missing main")
        headers = {Path(h).name for h in r["headers"]}
        for f in [*r["clients"], *r["headers"]]:
            includes = re.findall(r'^\s*#include\s+"([^"]+)"', texts[f], re.M)
            require(set(includes) <= headers, f"unmapped quoted include {f}")
        generated = check_job(r, texts, expected.get(key), jobs.get(key))
        roles = r["evidence"]
        require(set(roles) == ROLES | ({"launch"} if "preserve" in case else set()), "role inventory")
        require([a.split("#")[1] for a in roles.get("launch", [])] == case.get("preserve", []),
                f"launch anchors {key}")
        linked_roles(key, roles)
        sites = {}
        for role, items in roles.items():
            require(items and len(items) == len(set(items)), f"missing or duplicate {role}")
            for ref in items:
                path, name = ref.split("#")
                require(path.endswith(".lean"), "expected Lean")
                data = texts[path]
                if ref in generated:
                    line = generated[ref]
                elif name == "@audit":
                    match = re.search(r"^run_cmd .*", data, re.M)
                    require(role == "audit" and match and
                            re.search(r"\bcheck(?:Pass|Modules|Parts)\b", data), f"missing audit {ref}")
                    line = data[:match.start()].count("\n")+1
                else:
                    line = declarations(data).get(name)
                    require(line and role != "audit", f"missing declaration {ref}")
                sites[ref] = line
        require(set(generated) <= sites.keys(), "missing generated reference")
        locations[key] = sites
    # Text review and role assignment are human judgments. A changed map needs a new review.
    require(sha(wire(book)) == REVIEW, "review changed")
    return locations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=IDS)
    args = parser.parse_args()
    data = DATA.read_bytes()
    book = parse(data)
    require(wire(book) == data, "noncanonical inventory")
    sites = check(book)
    if args.case:
        report = {"row": book["rows"][IDS.index(args.case)], "sourceLines": sites[args.case]}
    else:
        report = {"scope": book["scope"], "sourcePins": len(book["pins"]), "review": REVIEW,
                  "taskAnchors": {k: len(v) for k, v in sites.items()},
                  "proofsRun": 0, "costedTasks": 0, "blindedPairs": 0}
    print(json.dumps({"acceptance": False, "transfer": False, **report}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
