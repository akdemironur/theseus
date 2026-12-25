"""Generate the public stress-branches catalog without running a prover."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SIZES = [1, 2, 4, 8, 16]
ARMS = ["eager", "lazy"]
AXIS = "branches"
PLAN = "verification/deterministic/matrix/plan.json"
PINS = {
    PLAN: "3be08a162ac4c81660537a387d71e974cb8b8189be70f120243e752a769a293d",
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "Theseus/ProofAudit.lean": "8e43005b672eeae5b64a73c7e51f9946881f3acc81d76ca75aac4c0bd442ef34",
    "Theseus/ClientAudit.lean": "5c985a0b2f23868d6af90c5fb61658a7045274014ee1ae941120a5fddc027fbf",
    "tests/LogicDependencies.lean": "8c6ddd49a8e189529a30bf8f01952677a95a944f85b40470f4b64a6723bea6f9",
    "scripts/framework_stress.py": "bc9f0f0734d1fb2e2322ee4c93f143106bb9a77f2373be8de96c9eca7102fe7f",
    "scripts/framework_measure.py": "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    "scripts/axiom_report.py": "12b8eb78c916c9471cf743413a817c129509c5d8658054cefaee35c3a047856a",
}
EXPECTED = ["provider", "caller", "header", "linked", "safe", "witness", "exactResult", "wrong"]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def setup():
    require(not os.environ.get("THESEUS_PROJECT"), "use this checkout")
    for name, pin in PINS.items():
        require(digest(ROOT / name) == pin, "changed input " + name)
    sys.path.insert(0, str(ROOT / "scripts"))
    import framework_stress as gen
    require(gen.ROOT == ROOT and gen.M.HEARTBEATS == 25_000_000 and gen.M.SECONDS == 240, "limits")
    row, = [r for r in json.loads((ROOT / PLAN).read_bytes())["rows"] if r["id"] == "stress-branches"]
    require(row["phase"] == 6 and row["applications"] == [AXIS] and row["arms"] == ARMS
            and row["sizes"] == SIZES and row["passes"] == ["fresh", "repeat"]
            and row["controls"] == ["proof:wrong-result", "audit:missing-expected-root"], "assignment")
    return gen


def propose(header):
    """Untrusted, deliberately limited to the reference fixture grammar."""
    lines = header.splitlines()
    require(lines[:2] == ["#pragma once", "inline int adjust(int& x) {"] and
            lines[-3:] == ["  ++x;", "  return x;", "}"], "unexpected header")
    guards = [re.fullmatch(r"  if \(x < ([1-9][0-9]*)\)", line) for line in lines[2:-3]]
    n = len(guards)
    require(n in SIZES and all(guards) and
            [g[1] for g in guards] == [str(i) for i in range(n, 0, -1)], "guard shape")
    nodes = []

    def emit(instruction, line, path):
        nodes.append(dict(instruction=instruction, line=line, path=path))

    # Depth first. Every false successor skips the scoped statement. Each
    # answer refers to the same return site under a distinct path condition.
    for depth, guard in enumerate(guards):
        path = "T" * depth
        if depth == 1:
            emit("resume", depth + 3, path)
        if depth > 0:
            emit("scope", depth + 3, path)
        emit(("nested " if depth else "outer ") + guard[1], depth + 3, path)
    if n > 1:
        emit("scope", n + 3, "T" * n)
    emit("increment" if n > 1 else "firstIncrement", n + 3, "T" * n)
    emit("answer", n + 4, "T" * n)
    for depth in reversed(range(n)):
        path = "T" * depth + "F"
        emit("skipNested" if depth else "skipOuter", depth + 3, path)
        emit("answer", n + 4, path)
    return nodes


def roots(names):
    require(names == EXPECTED, "missing, unexpected or reordered root")


def fixture(gen, n, arm):
    require(type(n) is int and n in SIZES and arm in ARMS, "unassigned case")
    src, counts, answer = gen.reference("depth", n)
    require(answer == 1 and counts["depth"] == n and counts["updates"] == counts["live_inputs"] == 1,
            "unexpected source counts")
    src.update(gen.evidence("depth", n, answer, True))
    src["Wrong.lean"] = src["Caller.lean"].replace("· = 1", "· = 2")
    require(src["Wrong.lean"] != src["Caller.lean"], "missing negative")
    proof = src["Proof.lean"]
    statement = "theorem " + proof.split("theorem ")[1].split(":= by")[0]
    nodes = []
    if arm == "lazy":
        nodes = propose(src["adjust.hpp"])
        steps = ", ".join(node["instruction"] for node in nodes)
        proof = "import BranchPlan\n" + proof.replace("cpp_verify using link", f"branch_plan link [{steps}]")
        require("branch_plan link" in proof, "missing replay")
        # Full stale plan, truncated plan, invalid constructor, and a valid
        # instruction for the wrong source shape. No fallback to cpp_verify.
        stale = steps.replace(f"outer {n}", f"outer {n+1}", 1)
        require(stale != steps, "stale mutation")
        src["Audit.lean"] += f"""
namespace Stress
example {{p : Program}} (link : Header.Linked library p) (x : Int) (fit : Fits x) :
    cpp_ref p "adjust" [x ↦ if x < 1 then x + 1 else x] returns (if x < 1 then x + 1 else x) := by
  fail_if_success branch_plan link [{stale}]
  fail_if_success branch_plan link [outer {n}]
  fail_if_success branch_plan link [unknownRule]
  fail_if_success branch_plan link [answer]
  exact provider link x fit
end Stress
"""
    src["Proof.lean"] = proof
    src["Audit.lean"] += """
run_cmd Lean.Elab.Command.liftCoreM do
  audit "Both paths and the return" [~~Stress.provider] []
    [~~Source.Test.lt,~~Source.Body.branch,~~Source.Updates.skip,
     ~~Source.Body.ret,~~Source.Reads.param,~~Source.Reads.lit]
  audit "Adequacy" [~~Stress.safe] [~~Stress.witness] [~~Stress.linked,~~adequacy]
  audit "Exact result" [~~Stress.exactResult] [] [~~Stress.linked,~~Stress.witness]
  audit "Wrong result" [~~Stress.wrong] [~~Stress.linked] [~~Stress.witness]
""".replace("~~", chr(96) * 2)
    roots(re.findall(r"^#print axioms (\S+)", src["Audit.lean"], re.M))
    measured = {k: gen.size(k, text) for k, text in src.items()}
    tokens = lambda text: len(gen.M.WORD.findall(text))
    body = proof.split(":= by")[1].split("end Stress")[0]
    counts.update(specification_tokens=tokens(statement), invocation_tokens=tokens(":= by" + body),
                  source_tokens=measured["adjust.hpp"]["tokens"], planned_statements=len(nodes))
    return dict(case=f"stress-branches-{n:02}", arm=arm, answer=answer, target="body", counts=counts,
                inputs=measured, nodes=nodes, roots=EXPECTED, statement=statement), src


def catalog(gen):
    entries = []
    for n in SIZES:
        pair = [fixture(gen, n, arm)[0] for arm in ARMS]
        for name in ("adjust.hpp", "case.cpp", "Caller.lean", "Link.lean", "Witness.lean", "Wrong.lean"):
            require(pair[0]["inputs"][name] == pair[1]["inputs"][name], "crossed inputs")
        require(pair[0]["statement"] == pair[1]["statement"], "crossed judgments")
        entries.extend(pair)
    paths = [HERE / name for name in ("fixtures.py", "BranchPlan.lean", "sample.py", "test.py")]
    paths += [ROOT / p for p in PINS if p.endswith((".py", ".lean"))]
    paths += [ROOT / ("Theseus/" + name + ".lean") for name in (
        "Framework/Reference", "Framework/BranchFrame", "Framework/Client", "Logic/RefBody",
        "Logic/Scalar", "Logic/SourceMode", "Logic/Normal", "Library/Execution")]
    code = {str(p.relative_to(ROOT)): gen.size(p.name, p.read_text()) for p in paths}
    return dict(schema="branches-stress-development/1", pins=PINS, code=code, entries=entries,
                fresh=False, repeat=False, acceptance=False, timings=False)


if __name__ == "__main__":
    sys.stdout.buffer.write(encode(catalog(setup())))
