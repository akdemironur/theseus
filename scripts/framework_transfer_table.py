"""Summarize the checked transfer archive, preserving individual trials and original credit."""
from collections import Counter
from statistics import median

from framework_accept_history import check, read, same

# Each trial identifies the physical proof ledger in that stage. Current
# checks of previous plans are replays, even if the prior plan was assisted.
TRIALS = (
    ("v1-transfer", "first", 1, "original", "first"),
    ("v2-recheck", "recheck", 1, "original", "recheck"),
    ("v2-assisted", "assisted", 1, "assisted", "assisted"),
    ("v3-round1-recheck", "recheck", 1, "original", "recheck"),
    ("v3-round1-assisted", "recheck", 1, "assisted", "recheck"),
    ("v2-transfer", "first", 2, "original", "first"),
    ("v3-round2-recheck", "recheck", 2, "original", "recheck"),
    ("v3-round2-assisted", "assisted", 2, "assisted", "assisted"),
    ("v3-transfer", "first", 3, "original", "first"),
)
ROLES = ("contract", "body", "helper", "client", "link", "safety", "witness", "control")


def totals(records):
    def count(items):
        return dict(files=len(items), lines=sum(r["lines"] for r in items),
                    tokens=sum(r["tokens"] for r in items))
    return dict(expanded=count(records), distinct=count({r["sha256"]: r for r in records}.values()))


def describe(path, version, plan, mode):
    s = read(path / "summary.json")
    a = read(path / "inputs.json")["attempt"]
    same([s["round"], s["mode"], s["planned"]], [f"v{version}-initial", mode, 39], "transfer plan")
    records = s["records"]
    same(len(records), s["groups"], "transfer groups")
    same(dict(Counter(r["status"] for r in records)), s["outcomes"], "transfer outcomes")
    same(sum(r["wall_s"] for r in records), s["wall_s"], "transfer timing")
    pairs = {(r["case"], r["module"]) for r in records}
    check(len(pairs) == s["groups"] and
          pairs == {(cid, mod) for cid, group in a["groups"].items() for mod in group},
          "changed transfer denominator")
    callers = [r for r in records if r["role"] == "client"]
    check(len(callers) == len({r["case"] for r in callers}) == len(a["groups"]) == 39,
          "missing independent caller")
    same(s["complete"], sum(r["complete_case"] for r in callers), "complete cases")
    same(s["automatic_clients"], s["complete"] if mode == "first" else 0, "automatic transfer credit")
    same(s["automatic_bodies"], 0, "automatic provider credit")
    elapsed = []
    bills = {role: [] for role in ROLES}
    for cid, group in a["groups"].items():
        rows = [r for r in records if r["case"] == cid]
        elapsed.append((sum(r["wall_s"] for r in rows), cid))
        eligible = all(r["status"] == ("matched control" if r["role"] == "control" else "pass") for r in rows)
        for r in rows:
            entry = group[r["module"]]
            role = entry["role"]
            same(r["role"], role, "transfer role")
            check(r["complete_case"] is eligible and
                  r["automatic"] is (eligible and mode == "first" and role == "client"),
                  f"wrong transfer credit for {cid}")
            if role not in ("program", "header"):
                origin, source = entry["input"].split("/", 1)
                bills[role].append(a[origin][source])
    worst, slow = max(elapsed)
    return dict(version=version, plan=plan, mode=mode, groups=len(records), seconds=s["wall_s"],
                open=sum(r["status"] == "pass" for r in callers),
                automatic=s["automatic_clients"], complete=s["complete"],
                controls=s["outcomes"].get("matched control", 0), blocked=s["outcomes"].get("blocked", 0),
                median=median(t for t, _ in elapsed), maximum=worst, slow=slow,
                peak_kib=max(r["peak_kib"] or 0 for r in records),
                billing={role: totals(rows) for role, rows in bills.items()})


def render(done):
    data = {stage: describe(done[stage] / folder, version, plan, mode)
            for stage, folder, version, plan, mode in TRIALS}
    lines = ["# Transfer measurements", "",
             "Each row retains all 39 cases. An open caller can pass before its provider.",
             "Only fully checked first attempts earn automatic client credit. No body earns automatic credit.", "",
             "| Stage | Selection | Plan | Mode | Groups | Blocked | Controls matched | Open | Complete | Automatic |",
             "|---|---:|---|---|---:|---:|---:|---:|---:|---:|"]
    for stage, r in data.items():
        lines.append(f"| {stage} | {r['version']} | {r['plan']} | {r['mode']} | {r['groups']} | "
                     f"{r['blocked']} | {r['controls']} | {r['open']} | {r['complete']} | {r['automatic']} |")
    lines += ["", "## Proof-stage time and peak memory", "",
              "Sum measured group seconds per case, including commands that failed.",
              "Blocked groups add no time. Trials with different completed work are not paired speed tests.",
              "Native observations are measured separately.", "",
              "| Stage | Total s | Median s | Max s | Slowest case | Peak KiB |",
              "|---|---:|---:|---:|---|---:|"]
    for stage, r in data.items():
        lines.append(f"| {stage} | {r['seconds']:.2f} | {r['median']:.2f} | {r['maximum']:.2f} | "
                     f"{r['slow']} | {r['peak_kib']} |")
    lines += ["", "## Lean input tokens", "",
              "Each cell gives expanded / byte-distinct tokens within the role, including blocked files.",
              "Model files, interactive proofs and generated modules use the same lexical counter.",
              "The separate trial ledgers charge the emitters. Totals here exclude translated C++.", "",
              "| Stage | " + " | ".join(ROLES) + " |", "|---|" + "---:|" * len(ROLES)]
    for stage, r in data.items():
        cells = [f"{b['expanded']['tokens']} / {b['distinct']['tokens']}" for b in r["billing"].values()]
        lines.append("| " + stage + " | " + " | ".join(cells) + " |")
    return data, "\n".join(lines) + "\n"
