#!/usr/bin/env python3
"""Read the public debit and ownership panel. Never load objects or execute proof code."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
SUITE = "tests/framework/specification"
ENGINE = ["Theseus.Framework.SpecCheck" + s for s in ("", "Mode", "Branch")]
UNIQUE = "Theseus/Library/Unique/ProgramA.lean"
CPP = "examples/library/unique_a.cpp"
HEADER = "examples/library/unique_int.hpp"
SOURCES = "c55a93e3fd73b7b90d69746649ccca418f7dfc25ee424aff1282b1a2185a5af2"
OBJECTS = "9add3da3acabfa00c2d940b7500ad8201f6498b0b7c5fb3c01e4673a23f19321"
NATIVE = {
    "debit": "c40aa287693b2a941b9936f8036ea749d20a8fa7b7e89677ee557564b234851d",
    "three": "d9d0e293fea19114a3480982ef5e4c4f08e5ea683c0cab0c91f7cf2571e29ebd",
    "equal": "7f9fd031cbd45ee3c715a41525a58826de39c2132b0be83542831fb0321f1a94",
}
# Ordered stdout producers and the required declarations of each independent payload.
ARMS = {
    "original": ("debit", "DebitSource DebitBody DebitQuestions DebitOne DebitGood DebitControls DebitAudit",
                 "fixed positive deadBranch tooWeak excludedFive contradiction"),
    "contract": ("debit", "DebitSource DebitOne DebitContractEdit", "changedPost badSpecification distinguished"),
    "body": ("three", "DebitSource DebitBodyEdit", "changedCode badImplementation violatesIntent"),
    "equivalent": ("equal", "DebitSource DebitEquivalent DebitOne DebitSurvival EquivalentAudit",
                   "sameObservations survived main"),
    "ownership": (None, "UniqueContract UniqueWitness UniqueAudit", "missesLeak released wrongInventory"),
}
STATUS = dict(inconsistent="inconsistencyProved", excluded="excludedInput",
              permission="permissionOnly", unreachable="unreachableWithSibling",
              witness="executionWitness", counterexample="contractCounterexample",
              survival="survivedInput", equivalent="equivalentObservations")
NOTICES = {"unknownEquivalence", "unsupported", "incompleteSearch", "timeout", "heuristicWarning"}


def require(ok, error):
    if not ok:
        raise ValueError(error)


def read(p):
    require(p.resolve() == p and p.is_file() and p.stat().st_size <= 4 << 20, f"unsafe or missing {p}")
    return p.read_bytes()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(files):
    return sha("".join(f"{sha(value)}  {name}\n" for name, value in sorted(files.items())).encode())


def sources():
    names = {f"{SUITE}/{m}.lean" for _, modules, _ in ARMS.values() for m in modules.split()}
    names.update(f"{SUITE}/{m}" for m in ("DebitContract.lean", "replay.sh", "check.sh", "status.expected",
                                        "debit.cpp", "three.cpp", "equal.cpp"))
    names.update(m.replace(".", "/") + ".lean" for m in ENGINE)
    names.update([UNIQUE, HEADER, CPP, "lean-toolchain", "tests/framework/KernelDeps.lean",
                  "tests/framework/AuditModules.lean", "tests/framework/AuditParts.lean"])
    src = {n: read(ROOT / n) for n in names}
    require(digest(src) == SOURCES, "unreviewed source, contract, role graph or audit")
    row, = (x for x in json.loads(read(ROOT / "verification/deterministic/matrix/plan.json"))["rows"]
            if x["id"] == "specification")
    require(row["phase"] == 11 and row["applications"] == ["debit", "unique"] and
            row["arms"] == ["original", "mutate-contract", "mutate-body", "equivalent"] and
            row["input"] == "specification-only", "matrix scope")
    return src


def inventory(folder, names):
    require(folder.is_dir() and folder.resolve() == folder, f"unsafe directory {folder}")
    expected = set(names) | {str(p) for n in names for p in Path(n).parents if p != Path(".")}
    actual = {str(p.relative_to(folder)) for p in folder.rglob("*")}
    require(actual == expected, f"inventory {folder.name} {sorted(actual ^ expected)}")
    return {name: read(folder / name) for name in names}


def queries(data, namespace, key, site):
    # Deliberately narrow grammar for the pinned panel. Reconstruct the canonical JSON,
    # so even duplicate fields, numeric booleans or unexpected diagnostics fail closed.
    for line in data.decode().splitlines():
        if not line.startswith("cpp_check_spec "):
            continue
        proof = re.fullmatch(r"cpp_check_spec (\w+) on source against (\w+) checks (.+) :=.*", line)
        if proof:
            name, contract, term = proof.groups()
            q = term.strip("()").removeprefix(".")
            status, theorem, query = STATUS[q.split()[0]], namespace + "." + name, "Test." + q
        else:
            notice = re.fullmatch(r"cpp_check_spec on source against (\w+) reports \.(\w+)", line)
            require(notice and notice[2] in NOTICES, f"unknown notice {line}")
            contract, status, theorem, query = notice[1], notice[2], None, "diagnostic"
        yield dict(checked=bool(proof), contract=contract, key=key, query=query, site=site,
                   source="source", status=status, theorem=theorem)


def audit(files, arm, modules, roots):
    names = modules.copy()
    if arm == "original":
        names.insert(1, names.pop(3))  # Replay lists DebitOne before the pure questions.
    if arm != "ownership":
        names = (ENGINE if arm == "original" else []) + ["DebitContract", "DebitProgram"] + names
    targets = [m for m in names if not m.endswith("Audit")]
    payload = "".join("import " + m + "\n" for m in ["tests.framework.AuditParts", *names])
    payload += ("open Lean Theseus.Tests\nset_option maxHeartbeats 10000000 in\n"
                "run_cmd Lean.Elab.Command.liftCoreM do\n  checkParts (← getEnv) ["
                + ",".join("`" + m for m in targets) + "] [] ["
                + ",".join("``" + r for r in roots) + "]\n")
    require(files["Payload.lean"] == payload.encode(), f"wrong role or root in {arm}")
    seen = ["replaying " + m + "\n" for m in names + ["Payload"]]
    require(files["expected"] == "".join(sorted(seen)).encode() and
            files["actual"] == "".join(reversed(seen)).encode(), f"replay acknowledgements {arm}")
    # DebitGood and DebitQuestions share 17 same-type equation proofs in this run.
    expected = "733396063a843a9aaad57d48651e2d82403ec4566e4e41eee07dce6544299e83" if arm == "original" else sha(b"")
    require(sha(files["coverage.log"]) == expected, f"coverage {arm}")
    return len(seen)


def check(root, inspection, archive=None):
    root, inspection = root.absolute(), inspection.absolute()
    require(inspection.parent == root and inspection.name.startswith("inspection."), "inspection belongs to another run")
    siblings = {p.name for p in root.glob("inspection.*") if p.is_dir() and not p.is_symlink()}
    require({p.name for p in root.iterdir()} == siblings | set(ARMS) | {"common", "status.jsonl"}, "arm inventory")
    src = sources()
    common = inventory(root / "common", ["DebitContract.olean", "tests/framework/KernelDeps.olean"])
    helpers = ["tests/framework/" + m + ".olean" for m in ("KernelDeps", "AuditModules", "AuditParts")]
    payloads = ["Payload.lean", "Payload.olean", "actual", "expected", "coverage.log"]
    audits = inventory(inspection, helpers + [f"{a}/{n}" for a in ARMS for n in payloads])
    require(common[helpers[0]] == audits[helpers[0]], "different audit helper")
    files = {"common/" + k: v for k, v in common.items()}
    records, acks = [], {}
    stdout = f"Specification evidence in {root}\n"
    for arm, (kind, sequence, required) in ARMS.items():
        modules = sequence.split()
        local = [m + s for m in modules for s in (".log", ".olean")]
        if kind:
            local.extend(["DebitProgram.lean", "DebitProgram.olean"])
        data = inventory(root / arm, local)
        files.update({arm + "/" + k: v for k, v in data.items()})
        if kind:
            cpp, namespace, key = f"{SUITE}/{kind}.cpp", "Debit", "_Z5debitRi"
            site, native = cpp + ":2:7", data["DebitProgram.lean"]
            require(sha(native) == NATIVE[kind] and f"-- Source SHA256 {sha(src[cpp])}".encode() in native,
                    f"translation {arm}")
            stdout += f"Checked {cpp} as Debit.program in {root}/{arm}/DebitProgram.lean\n" * 2
        else:
            namespace, key, site, native = "TransferCheck", "main", CPP + ":5:13", src[UNIQUE]
            for path in (CPP, HEADER):
                require(f"-- {path} SHA256 {sha(src[path])}".encode() in native, "ownership inputs")
            stdout += f"Checked {CPP} as Theseus.Library.Unique.programA in {UNIQUE}\n"
        require(f'atLoc := "{site}"'.encode() in native, f"unbound source site {arm}")
        roots = [namespace + "." + name for name in required.split()]
        for module in modules:
            rows = list(queries(src[f"{SUITE}/{module}.lean"], namespace, key, site))
            require(all(not r["checked"] or r["theorem"] in roots for r in rows), f"uncovered query {module}")
            text = "".join(json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n" for r in rows)
            require(data[module + ".log"] == text.encode(), f"typed trace {arm}/{module}")
            stdout += text
            records.extend(rows)
        acks[arm] = audit({n: audits[arm + "/" + n] for n in payloads}, arm, modules, roots)

    files["status.jsonl"] = read(root / "status.jsonl")
    require(files["status.jsonl"] == src[f"{SUITE}/status.expected"] ==
            b"".join(v for n, v in files.items() if n.endswith(".log")), "ordered status inventory")
    counts = Counter(r["status"] for r in records)
    require(set(counts) == set(STATUS.values()) | NOTICES and len(records) == 17 and
            len({r["theorem"] for r in records if r["checked"]}) == 12, "missing query")
    objects = {k: v for k, v in files.items() if k.endswith(".olean")}
    objects.update({"inspection/" + k: v for k, v in audits.items() if k.endswith(".olean")})
    require(digest(objects) == OBJECTS, "unreviewed role-specific object inventory")
    if archive:
        receipts(root, inspection, src, files, audits, stdout, *archive)
    return dict(schema="theseus.spec-audit/1", checked=12, syntheticNotices=5, statuses=counts,
                replay=acks, namedAxiomReports=0, sourceInventory=SOURCES, objectInventory=OBJECTS,
                commandReceipts=bool(archive), otherInspections=sorted(siblings - {inspection.name}))


def receipts(root, inspection, src, files, audits, stdout, command, pins, log, timing):
    """Optional outer logs from development. Never follow paths supplied by JSON."""
    run = root.parent
    require(command == run / "command.json", "wrong command directory")
    raw = read(command)
    cmd = json.loads(raw)
    require((json.dumps(cmd, indent=2) + "\n").encode() == raw and
            cmd["argv"] == ["bash", SUITE + "/replay.sh"] and cmd["cwd"] == str(ROOT) and
            cmd["TMPDIR"] == str(run) and type(cmd["status"]) is int and cmd["status"] == 0 and
            cmd["unchanged"] is True and type(cmd["duration_ns"]) is int and cmd["duration_ns"] > 0 and
            cmd["started"] < cmd["ended"], "unsuccessful or different replay command")
    lib = run.parent / "lib"
    tool = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    paths = [lib, *(ROOT / ".lake/packages" / p / ".lake/build/lib/lean"
                    for p in ("Qq", "batteries", "iris/Iris")),
             ROOT / ".lake/build/lib/lean", Path.home() / ".elan/toolchains" / tool / "lib/lean"]
    require(cmd["LEAN_PATH"] == ":".join(map(str, paths)) and
            [p.name for p in lib.iterdir()] == ["Theseus"] and
            (lib / "Theseus").resolve() == lib.parents[1] / "Theseus", "role visibility")
    inputs = {p: sha(v) for p, v in src.items() if p not in {"lean-toolchain", SUITE + "/check.sh",
              "tests/framework/AuditParts.lean", "tests/framework/AuditModules.lean"}}
    for name in ENGINE:
        obj = lib.parents[1] / (name.replace(".", "/") + ".olean")
        inputs[str(obj)] = sha(read(obj))
    cli = ".lake/build/bin/theseus"
    with (ROOT / cli).open("rb") as executable:
        inputs[cli] = hashlib.file_digest(executable, "sha256").hexdigest()
    require(cmd["inputs"] == inputs, "command inputs")
    out = {root.name + "/" + n: sha(v) for n, v in files.items()}
    for n, v in [("stdout", stdout.encode()), ("stderr", b"")]:
        require(read(run / n) == v, f"command {n}")
        out[n] = sha(v)
    require(cmd["outputs"] == out, "command output hashes")
    check = SUITE + "/check.sh"
    entries = [f"{sha(src[check])}  {check}"] + [f"{sha(v)}  {inspection}/{n}" for n, v in audits.items()]
    require(sorted(read(pins).decode().splitlines()) == sorted(entries), "inspection digest inventory")
    lines = read(timing).decode().splitlines()
    require(read(log) == f"{inspection}\n".encode() and
            lines[0] == f'\tCommand being timed: "lake env bash {check} {root}"' and
            [v for v in lines if "Exit status" in v] == ["\tExit status: 0"], "inspection command")


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("inspection", type=Path)
    parser.add_argument("--archive", type=lambda s: Path(s).absolute(), nargs=4,
                        metavar=("COMMAND", "PINS", "LOG", "TIME"))
    return parser.parse_args()


if __name__ == "__main__":
    try:
        print(json.dumps(check(**vars(arguments())), sort_keys=True))
    except (ValueError, OSError, KeyError, TypeError, IndexError) as error:
        raise SystemExit(f"invalid specification evidence: {error}")
