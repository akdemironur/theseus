"""Join three Lean audit streams to the pinned public list model and native calls."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = "tests/framework/finite/client.cpp"
AUDITS = ROOT / "tests/framework/finite-rows"
MODULES = {"client": "ClientRows", "provider": "ProviderRows", "linked": "LinkedRows"}
CHECKS = [*MODULES.values(), "LiveCalls", "LiveInstall"]
LINK = [
    "BitStack.linked checked the live caller, provider, projections, sequences and safety",
    "rejected two table proxies, a sequence proxy and a normal-result proxy",
]
CONTROLS = [
    "rejected row mismatch in push_zero, argument 1",
    "rejected row mismatch in push_one, argument 4",
    "rejected row mismatch in stack_pop, argument 5",
    "rejected expected FSFSWR, saw FSTBWR for stack_pop",
    "rejected expected Theseus.Framework.Finite.Direct.prove",
    "checked projection control",
    "rejected expected Theseus.Framework.Finite.Direct.prove",
    "checked dead body control",
]


def route(row):
    effect = row["effect"]
    if effect == "pop":
        return "FSFSWR" if row["reply"] else "FSTBWR"
    if effect == "size":
        return ("TBR", "FSTBR", "FSFSR")[row["reply"]]
    return {"create": "WR", "release": "WR", "push": "FSWR", "full": "TBR", "empty": "TBR"}[effect]


def expected(native, entry):
    reader = runpy.run_path(str(HERE / "open.py"))
    _, text, _ = reader["load"](native, entry)
    projected = reader["projection"](text)
    model = runpy.run_path(str(HERE / "stack.py"))
    _, rows = model["table"](text[reader["BASE"] + "OpenModel.lean"])
    if rows != model["review"](text)["rows"] or len(rows) != 36:
        raise ValueError("open model drift")
    providers, clients = [], []
    for r in rows:
        providers.append(f"{r['operation']} {r['before']} {r['after']} {r['reply']} {route(r)}")
    sites = [(i, m.start(2) + 1, m[1], m[2]) for i, line in enumerate(text[SOURCE].splitlines(), 1)
             if (m := re.fullmatch(r"    int (\w+) = (\w+)\(storage\);", line))]
    used = []
    for i, (call, (line, col, local, key)) in enumerate(zip(projected["calls"], sites, strict=True)):
        r = rows[call["row"]]
        if (call["local"], r["operation"], r["reply"]) != (local, key, call["reply"]):
            raise ValueError("call identity")
        field = r["effect"] if r["effect"] in ("create", "release") else "step"
        if r["effect"] == "full":
            clients.append("rejected successful full push and same-type table swap with dead reference")
        site = f"{SOURCE}:{line}:{col}"
        clients.append(f"{i} {site} Theseus.Framework.Finite.Table.{field} {key} "
                       f"{r['before']} -> {r['after']} returns {r['reply']}")
        used.append(dict(site=site, row=r["id"], route=route(r), reply=r["reply"]))
    clients.append("BitStack.caller checked 9 public calls through Resume.finish and Finish.ret")
    return {"provider": providers + CONTROLS, "client": clients,
            "linked": list(LINK), "replay": sorted("replaying " + m for m in CHECKS)}, {
                "calls": used, "answer": projected["answer"], "rows": len(rows),
                "entry": projected["sha256"], "scope": "public stack proof structure"}


def check(role, actual, expected_lines):
    # Acknowledgement order is immaterial. Preserve duplicate counts.
    if role == "replay":
        actual = b"".join(sorted(actual.splitlines(keepends=True)))
    if actual != ("\n".join(expected_lines) + "\n").encode():
        raise ValueError(f"{role} stream mismatch")


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("native", "entry", "provider", "client", "linked", "replay"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    streams, report = expected(args.native, args.entry)
    digests = {}
    for name, lines in streams.items():
        payload = getattr(args, name).read_bytes()
        check(name, payload, lines)
        digests[name] = sha256(payload).hexdigest()
    for module in CHECKS:
        file = module + ".lean"
        digests[file] = sha256((AUDITS / file).read_bytes()).hexdigest()
    print(json.dumps(dict(report, sha256=digests), sort_keys=True))


if __name__ == "__main__":
    main()
