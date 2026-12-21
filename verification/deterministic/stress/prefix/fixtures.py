"""Deterministic completed-prefix fixtures. Importing this file runs no commands."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SEED = "examples/library/body_failure.cpp"
PLAN = "verification/deterministic/matrix/plan.json"
SIZES = [1, 2, 4, 8, 16]
ARMS = ["eager", "lazy"]
FUEL = 8000  # Existing framework_stress.py witness budget, independent of prefix length.
PINS = {
    PLAN: "3be08a162ac4c81660537a387d71e974cb8b8189be70f120243e752a769a293d",
    SEED: "fa5154f445981f0ea86e85156220f24566b4f0173f6fea3f4ee7b1348139d998",
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "scripts/framework_stress.py": "58bf50fd6886c4f6249d1c5de433c49d6bcb9b14b79d9b8e7ab501d83138b21d",
    "scripts/framework_measure.py": "bd23a96e6f9edc01d475bd0f4054caa592b6ce1c34468ee0c02e83283c4f2c33",
    "scripts/axiom_report.py": "12b8eb78c916c9471cf743413a817c129509c5d8658054cefaee35c3a047856a",
    "tests/framework/KernelDeps.lean": "2126b4370cf28df9d644611e99b190fb9250b6c81287a93a24c0bc2894d912f5",
    "tests/framework/lifetime/CompositionMode.lean": "5fb599e58765f0485daf60a3efe96db1af92ca976aa9147f731438f65732c2c9",
    "Theseus/Framework/LifetimeComposition.lean": "b90355c3b899433c1145a537c06efcbf732d34ddc4a5206211f1144b45baafa5",
}
EXPECTED = ["caller", "header", "linked", "safe", "unique", "witness", "exactTrace",
            "reachable", "exactResult", "wrong", "wrongOrder"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def setup():
    require(not os.environ.get("THESEUS_PROJECT"), "use this checkout")
    for path, pin in PINS.items():
        require(digest(ROOT / path) == pin, "changed input " + path)
    row, = [r for r in json.loads((ROOT / PLAN).read_bytes())["rows"] if r["id"] == "stress-prefix"]
    require(row["phase"] == 6 and row["applications"] == ["failed-body"] and row["arms"] == ARMS
            and row["sizes"] == SIZES and row["passes"] == ["fresh", "repeat"]
            and row["controls"] == ["proof:wrong-result", "audit:missing-expected-root"],
            "changed prefix assignment")
    sys.path.insert(0, str(ROOT / "scripts"))
    import framework_stress as gen
    require(gen.ROOT == ROOT and gen.M.HEARTBEATS == 25_000_000 and gen.M.SECONDS == 240, "limits")
    return gen


def labels(n):
    return (["Outer", "Inner"] + [f"Child{i}" for i in range(2, n)])[:n]


def cpp(n):
    original = (ROOT / SEED).read_text()
    template, _, tail = original.partition("struct Inner")
    _, _, main = tail.partition("int main()")
    header = "#pragma once\n"
    fields = []
    args = []
    for i, name in enumerate(labels(n)):
        # Each fresh child has a distinct destructor and writes a different value.
        child = template.replace("Outer", name).replace("31", str(31 if i == 0 else 7 + i))
        header += child.replace("value) :", "value) noexcept :").replace("() {", "() noexcept {")
        field = "low" if i == 0 else f"high{i}"
        fields.append(f"    {name} {field};\n")
        args.append(f"{field}(value)")
    header += "struct NestedPair {\n" + "".join(fields)
    header += "    explicit NestedPair(int& value) : " + ", ".join(args) + " { throw 7; }\n"
    header += "    ~NestedPair() noexcept(false) { low.cell = 0; }\n};\n"
    return header, '#include "prefix.hpp"\n\nint main()' + main


def dtor(name):
    return f"_ZN{len(name)}{name}D1Ev"


def propose(header):
    """Read the declared fields. Kernel replay checks addresses, generation, ABI keys and order."""
    first, parent = header.split("struct NestedPair {\n")
    types = re.findall(r"^struct (\w+) \{", first, re.M)
    fields = re.findall(r"^    (\w+) (\w+);$", parent, re.M)
    require([name for name, field in fields] == types and len(types) in SIZES, "field order")
    calls = ", ".join(f"{field}(value)" for name, field in fields)
    require(f"NestedPair(int& value) : {calls} {{ throw 7; }}" in parent, "initializer order")
    adopt = [dict(op="adopt", name=name) for name in types]
    retire = [dict(op="retire", block=i + 3, generation=0, dtor=dtor(types[i]))
              for i in reversed(range(len(types)))]
    return adopt + retire


def invocation(nodes):
    args = [[x["name"] for x in nodes if x["op"] == "adopt"]]
    args += [[x[key] for x in nodes if x["op"] == "retire"] for key in ("block", "dtor")]
    return "prefix_plan " + " ".join(map(json.dumps, args))


def witness(n):
    # This specification uses only the chosen size, independently of the planner.
    tickets = [f'⟨⟨{3+i},0⟩,0,"{dtor(name)}"⟩' for i, name in enumerate(labels(n))]
    adopt = [".adopted " + t for t in tickets]
    retire = [".entered " + t for t in reversed(tickets)]
    bad = retire[1:] + retire[:1] if n > 1 else []
    return f'''import Program
import Theseus.RunTrace

namespace Stress
open Theseus RollbackTrace

def events : List Event := [{",".join(adopt + retire)}]
def reordered : List Event := [{",".join(adopt + bad)}]

private def answer : Option (List Event × Outcome) → Option (List Event × Int)
  | some (w,.normal n) => some (w,n)
  | _ => none

private theorem observe {{p : Program}} {{w : List Event}} {{n : Int}}
    (done : answer (record p {FUEL} (initial p)) = some (w,n)) :
    Walk p .all (initial p) w (.final (.normal n)) := by
  apply record_sound (fuel := {FUEL})
  generalize record p {FUEL} (initial p) = run at *
  match run with
  | some (ev,.normal x) =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
    rfl
  | none | some (_, .fault _) | some (_, .terminated _) => contradiction

set_option maxRecDepth 65536 in
theorem witness : Walk program .all (initial program) events (.final (.normal 24)) :=
  observe (by decide +kernel)

end Stress
'''


def roots(names):
    require(names == EXPECTED, "missing, unexpected or reordered audit root")


def fixture(gen, axis, n, arm):
    require(axis == "prefix" and type(n) is int and n in SIZES and arm in ARMS, "unassigned case")
    header, main = cpp(n)
    nodes = propose(header) if arm == "lazy" else []
    tactic = invocation(nodes) if nodes else "compose_recovery"
    imports = "import PrefixPlan" if nodes else "import CompositionMode"
    specification = f'def expected : Failure.Expect := ⟨{json.dumps(labels(n)[::-1])},["NestedPair"],31,24⟩'
    statement = "theorem caller : Certified program expected 7 []"
    proof = f'''import Program
{imports}

namespace Stress
open Theseus Framework Framework.LifetimeComposition
open scoped CoreLife.Validator

{specification}

{statement} := by
  {tactic}

end Stress
'''
    audit = (HERE / "Audit.lean").read_text()
    if nodes:
        audit += '''
namespace Stress
open Theseus Framework.LifetimeComposition
open scoped CoreLife.Validator

example : Certified program expected 7 [] := by
  fail_if_success prefix_plan [] [] []
  fail_if_success prefix_plan ["Unknown"] [3] ["_ZN5OuterD1Ev"]
  fail_if_success prefix_plan ["Outer"] [3] []
  exact caller
end Stress
'''
    wrong = """import Link
namespace Stress
open Theseus Logic
theorem bad : VerifiedMain program (· = 25) (fun _ => False) := linked.1
end Stress
"""
    src = {"prefix.hpp": header, "case.cpp": main, "Proof.lean": proof,
           "Link.lean": (HERE / "Link.lean").read_text(), "Witness.lean": witness(n),
           "Audit.lean": audit, "Wrong.lean": wrong}
    roots(re.findall(r"^#print axioms (\S+)", audit, re.M))
    measured = {k: gen.size(k, text) for k, text in src.items()}
    counts = dict(completed=n, failed_parents=1, caller_cells=1, throws=1, handlers=1,
                  events=2*n, planned_statements=len(nodes), witness_fuel=FUEL,
                  specification_tokens=len(gen.M.WORD.findall(specification + "\n" + statement)),
                  invocation_tokens=len(gen.M.WORD.findall(":= by\n  " + tactic)),
                  source_tokens=sum(measured[k]["tokens"] for k in ("case.cpp", "prefix.hpp")))
    return dict(case=f"stress-prefix-{n:02}", arm=arm, answer=24, counts=counts, nodes=nodes,
                inputs=measured, statement=specification + "\n" + statement, roots=EXPECTED), src


def catalog(gen):
    entries = []
    for n in SIZES:
        pair = [fixture(gen, "prefix", n, arm)[0] for arm in ARMS]
        for name in ("case.cpp", "prefix.hpp", "Link.lean", "Witness.lean", "Wrong.lean"):
            require(pair[0]["inputs"][name] == pair[1]["inputs"][name], "different source or goal")
        require(pair[0]["statement"] == pair[1]["statement"], "different judgment")
        entries.extend(pair)
    paths = [HERE / name for name in ("PrefixPlan.lean", "Link.lean", "Audit.lean", "fixtures.py",
                                      "test.py", "sample.py")]
    paths += [ROOT / name for name in PINS if name.endswith((".py", ".lean"))]
    paths += [ROOT / f"Theseus/Framework/{name}.lean" for name in (
        "BoundaryMode", "FailedMode", "FailedDispose", "FailedMembers", "FailedScope", "FailedCtor")]
    code = {str(path.relative_to(ROOT)): gen.size(path.name, path.read_text()) for path in paths}
    return dict(schema="prefix-stress-development/1", pins=PINS, code=code, entries=entries,
                fresh=False, repeat=False, acceptance=False, timings=False)


if __name__ == "__main__":
    sys.stdout.buffer.write(encode(catalog(setup())))
