"""From the repo root, count source files, optionally two previews and imports."""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

meter = runpy.run_path("scripts/framework_measure.py")
plan = Path("tests/framework/plan")
new = plan / "returned"
groups = {
    "priorSupport": [plan / (n + ".lean") for n in ("JoinGate", "MixOwnerMethod", "MixOwnerCertificate")],
    "priorCaller": [plan / "MixOwnerAll.lean"],
    "priorControls": [plan / "MixOwnerControls.lean"],
    "engine": [Path("Theseus/Framework/DischargePlan.lean"), Path("Theseus/Framework/Automatic/Inside.lean")],
    "owner": [Path("Theseus/Applications/OwnerInside.lean"), new / "ReturnRead.lean"],
    "policy": [new / "GuardedPlan.lean"],
    "read": [new / "ReturnOpen.lean"], "literal": [new / "ReturnLiteral.lean"],
    "linkWitness": [new / "ReturnLink.lean", new / "ReturnWitness.lean"],
    "readChecks": [new / "ReturnControl.lean", new / "ReturnAudit.lean"],
    "literalChecks": [new / "LiteralAudit.lean"],
    "engineChecks": [new / "DischargeTests.lean", new / "DischargeBoundary.lean"],
    "auditHelper": [plan.parent / "KernelDeps.lean"],
    "literalSupport": [plan / (n + ".lean") for n in ("JoinOwner", "JoinOwnerLink", "JoinOwnerWitness")],
    "native": [new / "guarded_read.cpp", plan.parent / "guarded_move.cpp", Path("examples/library/unique_int.hpp")],
}


def need(test, name):
    if not test:
        raise ValueError(name)


def words(text, suffix=".lean"):
    return len(meter["WORD"].findall(meter["strip_comments"](text, suffix)))


def record(text, suffix=".lean"):
    return dict(lines=len(text.splitlines()), tokens=words(text, suffix), sha256=sha256(text.encode()).hexdigest())


def caller(src, theorem, answer):
    lines = src.read_text().splitlines()
    roles = {"attributes": [s for s in lines if s.startswith("attribute ")],
             "options": [s for s in lines if s.startswith("set_option ")],
             "audit": [s for s in lines if s.startswith("#print axioms ")]}
    begin = lines.index("theorem " + theorem + " {V : View} (owners : Spec program V) : Complete program " + answer + " := by")
    body = "\n".join(lines[begin+1:lines.index("#print axioms " + theorem)]).strip()
    need(len(roles["attributes"]) == 2 and len(roles["audit"]) == 1, src)
    part = {k: words("\n".join(v)) for k, v in roles.items()}
    part.update(statement=words(lines[begin]), command=words(body))
    if theorem == "combined":
        raw, n = re.subn(r'owner_cost "(?:sharing|recipe|entry|search|split)" =>', "", body)
        need(n == 7, "timing wrappers")
        part["timing"] = part["command"] - words(raw)
        part["command"] = words(raw)
    else:
        need(body == "cpp_observe_move against (Complete program " + answer + ")", src)
    part["setup"] = words("\n".join(line for line in lines[:begin] + [lines[-1]]
                                    if not line.startswith(("attribute ", "set_option "))))
    need(sum(part.values()) == files[str(src)]["tokens"], "caller coverage " + str(src))
    return part


def outputs(log, program, cpp, theorem, answer, n):
    # Count the printed reconstruction itself, excluding the trailing axiom report.
    lines = log.read_text().splitlines()
    steps = [s for s in lines if s.startswith("| [")]
    need(lines[0] == "cpp_reconstruct against (Complete program " + answer + ")" and
         lines.pop() == f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" and
         len(steps) == n+2 and steps[1].startswith(f'| [0] {n} "body" =>') and
         all(f'| [0, {j}] 0 "' in steps[2+j] for j in range(n)), log)
    text = program.read_bytes().decode()
    for p, name in [(cpp, "case.cpp"), (groups["native"][2], "examples/library/unique_int.hpp")]:
        need("-- " + name + " SHA256 " + files[str(p)]["sha256"] in text.splitlines(), program)
    need("def Campaign.program : Theseus.Program :=" in text.splitlines(), program)
    return dict(preview=record("\n".join(lines) + "\n"), translation=record(text), leaves=n)


files = {str(p): record(p.read_bytes().decode(), p.suffix) for paths in groups.values() for p in paths}
need(len(files) == sum(map(len, groups.values())), "overlap")
need({p for p in new.iterdir() if p.suffix in (".lean", ".cpp")} ==
     {Path(p) for p in files if Path(p).parent == new}, "review new sources")
costs = {k: sum(files[str(p)]["tokens"] for p in paths) for k, paths in groups.items()}
old = costs["priorSupport"] + costs["priorCaller"]
shared = sum(costs[k] for k in ("priorSupport", "engine", "owner", "policy"))
answer = dict(files=files, tokens=costs, oldOpen=old, newReadOpen=shared+costs["read"],
              newLiteralOpen=shared+costs["literal"], bothNewOpen=shared+costs["literal"]+costs["read"],
              allNamedLean=sum(costs.values())-costs["native"],
              caller={k: caller(groups[k][0], thm, v) for k, thm, v in (
                  ("priorCaller", "combined", "27"), ("read", "caller", "42"), ("literal", "literal", "27"))})
if len(sys.argv) != 1:
    if len(sys.argv) != 5:
        raise SystemExit("expected read.stdout literal.stdout read/Program.lean literal/Program.lean")
    a, b, x, y = map(Path, sys.argv[1:])
    answer["generated"] = dict(read=outputs(a, x, groups["native"][0], "Campaign.caller", "42", 4),
                               literal=outputs(b, y, groups["native"][1], "Campaign.literal", "27", 3))
print(json.dumps(answer, indent=2, sort_keys=True))
