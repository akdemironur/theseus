"""Two Queue axes from the public source generator. No subprocesses on import."""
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
AXES = ["calls", "live"]
PLAN = "verification/deterministic/matrix/plan.json"
QUEUE = "examples/library/queue.hpp"
PINS = {
    PLAN: "3be08a162ac4c81660537a387d71e974cb8b8189be70f120243e752a769a293d",
    QUEUE: "537eaab8599a1e089347ed2a05e762b8a7931bd6d4a2fb8ebdf47a58dfc140d3",
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "Theseus/ProofAudit.lean": "8e43005b672eeae5b64a73c7e51f9946881f3acc81d76ca75aac4c0bd442ef34",
    "Theseus/ClientAudit.lean": "5c985a0b2f23868d6af90c5fb61658a7045274014ee1ae941120a5fddc027fbf",
    "tests/LogicDependencies.lean": "8c6ddd49a8e189529a30bf8f01952677a95a944f85b40470f4b64a6723bea6f9",
    "scripts/framework_stress.py": "bc9f0f0734d1fb2e2322ee4c93f143106bb9a77f2373be8de96c9eca7102fe7f",
    "scripts/framework_measure.py": "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    "scripts/axiom_report.py": "12b8eb78c916c9471cf743413a817c129509c5d8658054cefaee35c3a047856a",
}
EXPECTED = ["caller", "header", "linked", "safe", "witness", "exactResult", "wrong"]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def setup():
    require(not os.environ.get("THESEUS_PROJECT"), "use this checkout")
    for path, pin in PINS.items():
        require(digest(ROOT / path) == pin, "changed public input " + path)
    sys.path.insert(0, str(ROOT / "scripts"))
    import framework_stress as gen
    require(gen.ROOT == ROOT and gen.M.HEARTBEATS == 25_000_000 and gen.M.SECONDS == 240, "limits")
    rows = json.loads((ROOT / PLAN).read_bytes())["rows"]
    for axis in AXES:
        row, = [r for r in rows if r["id"] == "stress-" + axis]
        require(row["phase"] == 6 and row["applications"] == ["queue"] and row["arms"] == ARMS
                and row["sizes"] == SIZES and row["passes"] == ["fresh", "repeat"]
                and row["controls"] == ["proof:wrong-result", "audit:missing-expected-root"],
                "changed assignment " + axis)
    return gen


def propose(case):
    """Untrusted statement plan. Only literal public Queue fixtures are eligible."""
    fixed = {'int data[16] = {};': 'buffer', 'IntQueue q(data, 16);': 'construct',
             'if (!q.try_push(7)) return 1;': 'push', 'if (q.try_pop(keep0)) return 1;': 'pop',
             'return 23;': 'answer', 'return keep0;': 'read'}
    nodes = []
    lines = case.splitlines()
    require(lines[:2] == [f'#include "{QUEUE}"', 'int main() {'] and lines[-1] == "}", "translation unit")
    for line, stmt in enumerate(lines[2:-1], 3):
        word = stmt.strip()
        rule = fixed.get(word)
        if re.fullmatch(r"int keep\d+ = \d+;", word):
            rule = "localInt"
        require(rule is not None, f"unsupported statement on line {line}")
        nodes.append(dict(line=line, instruction=rule))
    return nodes


def expected_nodes(axis, n):
    return ["buffer", "construct"] + (["push"] * n + ["answer"] if axis == "calls"
                                      else ["localInt"] * n + ["pop", "read"])


def roots(names):
    require(names == EXPECTED, "missing, unexpected or reordered audit root")


def fixture(gen, axis, n, arm):
    require(axis in AXES and type(n) is int and n in SIZES and arm in ARMS, "unassigned case")
    src, counts, answer = gen.borrowed(axis, n)
    require(answer == 23 and src[QUEUE].encode() == (ROOT / QUEUE).read_bytes(), "header or answer")
    src.update(gen.evidence(axis, n, answer, False))
    proof = src["Proof.lean"]
    nodes = []
    if arm == "lazy":
        nodes = propose(src["case.cpp"])
        steps = [node["instruction"] for node in nodes]
        require(steps == expected_nodes(axis, n), "unexpected source shape")
        proof = "import QueuePlan\n" + proof.replace("cpp_client", "queue_plan spec [" + ", ".join(steps) + "]")
    src["Proof.lean"] = proof
    src["Wrong.lean"] = proof.replace("· = 23", "· = 24")
    require(src["Wrong.lean"] != proof, "missing negative")
    # Extend the generator's public method, caller, link and witness audit.
    src["Audit.lean"] += """
run_cmd Lean.Elab.Command.liftCoreM do
  audit "Closed operations" [``Stress.linked] []
    [``Applications.Bounded.certified,``Applications.Bounded.construct,
     ``Applications.Bounded.destroy,``Applications.Bounded.push,``Applications.Bounded.pop]
  audit "Adequacy" [``Stress.safe] [``Stress.witness] [``Stress.linked,``adequacy]
  audit "Exact outcome" [``Stress.exactResult] [] [``Stress.linked,``Stress.witness]
  audit "Wrong answer" [``Stress.wrong] [``Stress.linked] [``Stress.witness]
"""
    if arm == "lazy":
        src["Audit.lean"] += """
namespace Stress
open Theseus.Library.Queue
example {V : View} (spec : Spec program V) :
    VerifiedMain program (· = 23) (fun _ => False) := by
  fail_if_success queue_plan spec [buffer]
  fail_if_success queue_plan spec [construct]
  fail_if_success queue_plan spec [unknownRule]
  exact caller spec
end Stress
"""
    roots(re.findall(r"^#print axioms (\S+)", src["Audit.lean"], re.M))
    measured = {k: gen.size(k, text) for k, text in src.items()}
    stmt, body = proof.split("theorem ")[1].split(":= by")
    tokens = lambda t: len(gen.M.WORD.findall(t))
    counts.update(specification_tokens=tokens("theorem " + stmt),
                  invocation_tokens=tokens(":= by" + body.split("end Stress")[0]),
                  source_tokens=measured["case.cpp"]["tokens"], planned_statements=len(nodes))
    return dict(case=f"stress-{axis}-{n:02}", arm=arm, answer=answer, counts=counts,
                inputs=measured, nodes=nodes, roots=EXPECTED, statement="theorem " + stmt), src


def catalog(gen):
    entries = []
    for axis in AXES:
        for n in SIZES:
            pair = [fixture(gen, axis, n, arm)[0] for arm in ARMS]
            for k in (QUEUE, "case.cpp", "Link.lean", "Witness.lean"):
                require(pair[0]["inputs"][k] == pair[1]["inputs"][k], "crossed inputs")
            require(pair[0]["statement"] == pair[1]["statement"], "crossed judgments")
            entries.extend(pair)
    paths = [HERE / n for n in ("fixtures.py", "QueuePlan.lean", "sample.py", "test.py")]
    paths += [ROOT / p for p in PINS if p.endswith((".py", ".lean"))]
    paths += [ROOT / ("Theseus/" + m + ".lean") for m in (
        "Applications/QueuePublic", "Applications/QueueAPI", "Framework/BorrowedMode",
        "Framework/BorrowedState", "Framework/BorrowedEffects", "Framework/BorrowedSweep")]
    code = {str(p.relative_to(ROOT)): gen.size(p.name, p.read_text()) for p in paths}
    return dict(schema="queue-stress-development/1", pins=PINS, code=code, entries=entries,
                fresh=False, repeat=False, acceptance=False, timings=False)


if __name__ == "__main__":
    sys.stdout.buffer.write(encode(catalog(setup())))
