"""Render reviewable proof terms. Reject malformed data from the discovery process."""
import json


HEADER = """import Rules
import Theseus.Interface.Catalog

namespace App
open Theseus Theseus.Interface

set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def query (x : Input) : Test := ⟨start x, expected x⟩

theorem populated : inputs.isEmpty = false := by decide +kernel

theorem bridge (p : Program) : App.Claim p ↔ Interface.Claim p (inputs.map query) := by
  simp only [App.Claim, Interface.Claim, Test.Holds, List.forall_mem_map, query]
"""


def integer(n, natural=True):
    if type(n) is not int or natural and n < 0:
        raise ValueError("invalid integer")
    return str(n)


def numbers(xs, natural=True):
    return "[" + ", ".join(integer(i, natural) for i in xs) + "]"


def outcome(pair):
    tag, value = pair
    if tag == "normal":
        return f"(.normal ({integer(int(value), False)}))"
    string = json.dumps(value, ensure_ascii=False)
    if tag == "terminated":
        return f"(.terminated {string})"
    if tag not in {"ub", "assertion"}:
        raise ValueError("not a counterexample")
    return f"(.fault (.{tag} {string}))"


def policy(data, name):
    entries = []
    for (site, obs), flag in data["table"]:
        if type(flag) is not bool:
            raise ValueError("non-Boolean policy")
        entries.append(f"(({integer(site)}, {numbers(obs, False)}), {str(flag).lower()})")
    body = ",\n    ".join(entries)
    return f"""
def {name} : Mask := {numbers(data['mask'])}
def {name}Table : Condition.Table :=
  [{body}]

theorem {name}Cost : catalog.cost {name} = {integer(data['price'])} := by decide +kernel

theorem {name}Strategy : ∀ x ∈ inputs,
    Plan.Derive program (query x) (Condition.read {name}Table) (catalog.library {name} x) :=
  replay machine {name}Table (by decide +kernel)

theorem {name}Proof : Derivable program inputs query (catalog.library {name}) :=
  ⟨_, {name}Strategy⟩
"""


def proof(report):
    status = report["status"]
    if status == "unknown":
        return None, []
    arity = integer(report["arity"])
    code = HEADER
    names = ["populated", "bridge"]
    if status == "incorrect":
        idx, out = integer(report["index"]), outcome(report["actual"])
        code += f"""
def path : List Nat := {numbers(report['path'])}

theorem violation :
    (∃ q, (inputs.map query)[{idx}]? = some q ∧
      Reaches program .all q.start (.final {out}) ∧ wrong q.expected {out} = true)
    ∧ ¬ Interface.Claim program (inputs.map query) :=
  counterexample (arity := {arity}) (path := path) (by decide +kernel)

theorem incorrect : ¬ App.Claim program := fun h => violation.2 ((bridge program).mp h)
"""
        names += ["violation", "incorrect"]
    else:
        depth = integer(max(row["depth"] for row in report["rows"]))
        code += f"""
theorem machine : Interface.Claim program (inputs.map query) :=
  verified (arity := {arity}) (fuel := {depth}) (by decide +kernel)

theorem result : App.Claim program := (bridge program).mpr machine
"""
        names += ["machine", "result"]
        if status == "verified":
            code += policy(report, "current")
            names += ["currentCost", "currentStrategy", "currentProof"]
        elif status == "insufficient_abstraction":
            code += f"""
def current : Mask := {numbers(report['mask'])}
def blocked : List Nat := {numbers(report['conflict'])}

theorem currentCost : catalog.cost current = {integer(report['price'])} := by decide +kernel

theorem missing : ¬ Derivable program inputs query (catalog.library current) :=
  conflict blocked (by decide +kernel)
"""
            names += ["currentCost", "missing"]
        else:
            raise ValueError("invalid status")
        code += """
theorem available : current ∈ catalog.masks := by decide +kernel
"""
        names += ["available"]
        if report["minimum"] is None:
            code += """
theorem exhausted : ∀ m ∈ catalog.masks, ¬ Derivable program inputs query (catalog.library m) :=
  Catalog.impossible (by decide +kernel)
"""
            names += ["exhausted"]
        else:
            code += policy(report["minimum"], "winner")
            code += """
theorem optimal : catalog.Minimum program inputs query winner :=
  Catalog.minimum (by decide +kernel) winnerProof (by decide +kernel)
"""
            names += ["winnerCost", "winnerStrategy", "winnerProof", "optimal"]
    return code + "\nend App\n", names
