"""Two-list clients with an early return and node-identity oracle."""
from dataclasses import dataclass
from itertools import combinations

HEADER = "examples/library/int_list.hpp"


@dataclass(frozen=True)
class IntList:
    shape: int
    initial: int
    delta: int

    def __post_init__(self):
        if not (0 <= self.shape < 4 and 0 <= self.initial <= 230 and 0 <= self.delta <= 8):
            raise ValueError(self)

    @property
    def reuse(self):
        return bool(self.shape & 1)

    @property
    def twice(self):
        return bool(self.shape & 2)

    @property
    def values(self):
        return [self.initial + i*self.delta for i in range(4)]

    def spec(self):
        old, x, y, z = self.values
        events, allocated = [], []
        left, right = [], []

        def push(chain, value):
            key = len(allocated)
            allocated.append(value)
            events.append(["acquire", key])
            chain.insert(0, key)

        def pop(chain):
            key = chain.pop(0)
            events.append(["release", key])
            return allocated[key]

        def clear(chain):
            while chain:
                pop(chain)

        assert not left
        push(left, x)
        push(right, y)
        if self.reuse:
            clear(left)
            clear(left)
            push(left, x)
        push(left, z)
        left.reverse()
        if self.twice:
            left.reverse()
        result = pop(left)
        assert [allocated[i] for i in right] == [y]
        clear(right)
        clear(left)
        return dict(domain="disjoint lists, distinct output, successful node allocations",
                    inputs=self.values, empty_output=old, inventory=events, allowed=[result])

    def source(self):
        old, x, y, z = self.values
        extra = f"  a.clear();\n  a.clear();\n  a.push_front({x});\n" if self.reuse else ""
        second = "  a.reverse();\n" if self.twice else ""
        return f"""#include "{HEADER}"

int main() {{
  IntList a;
  IntList b;
  int out = {old};
  if (a.try_pop_front(out)) return 1;
  a.push_front({x});
  b.push_front({y});
{extra}  a.push_front({z});
  a.reverse();
{second}  if (a.try_pop_front(out)) return out;
  return 2;
}}
"""

    def open_client(self, program):
        values = ",".join(map(str, self.values))
        answer, = self.spec()["allowed"]
        return f"""import Theseus.Library.IntList.Client
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.IntList

def file := Caller.source "case.cpp"
def input : Caller.Input := ⟨{values},{str(self.reuse).lower()},{str(self.twice).lower()}⟩
theorem admissible : file.Distinct ∧ input.Fits := by decide
theorem inhabited : ∃ f : Caller.File, ∃ u : Caller.Input, f.Distinct ∧ u.Fits :=
  ⟨file, input, admissible⟩

set_option maxRecDepth 4096 in
theorem entry : Caller.Entry program file input := rfl

theorem caller {{V : View}} (spec : Spec program V) :
    VerifiedMain program (· = {answer}) (fun _ => False) :=
  Client.verify entry admissible.1 admissible.2 spec

end Campaign
"""

    def word(self):
        events = self.spec()["inventory"]
        names = [f"b{i}" for op, i in events if op == "acquire"]
        distinct = [f"{a} ≠ {b}" for a, b in combinations(names, 2)]
        return events, names, distinct

    def projection(self):
        events, names, distinct = self.word()
        trace = [f".{action} ⟨b{i},false,1⟩" for action, i in events]
        return (f"∃ {' '.join(names)}, {' ∧ '.join(distinct)} ∧\n"
                f"    AllocationTrace.Projection program .all (initial program)\n"
                f"      [{','.join(trace)},.boundary []] (.final (.normal {self.spec()['allowed'][0]}))")

    def inventory_proof(self):
        events, names, distinct = self.word()
        pattern, variables, matches = [], [], []
        for action, i in events:
            if action == "acquire":
                pattern.append(f".acquire ⟨b{i},false,1⟩")
                variables.append(f"b{i}")
            else:
                pattern.append(f".release r{i}")
                variables.append(f"r{i}")
                matches.append(f"r{i} = ⟨b{i},false,1⟩")
        facts = [f"h{i}" for i in range(len(distinct))]
        return f"""private def ordered : List Event → Bool
  | [{','.join(pattern)},.boundary []] => decide ({' ∧ '.join(distinct + matches)})
  | _ => false

theorem disposal : {self.projection()} := by
  have sound := record_sound (mode := .all) fixed
  have tested : ordered (record program 2000 (initial program)) = true := by decide +kernel
  unfold ordered at tested
  split at tested
  · rename_i {' '.join(variables)} eq
    obtain ⟨{','.join(facts + ['rfl']*len(matches))}⟩ := of_decide_eq_true tested
    rw [eq] at sound
    exact ⟨{','.join(names + facts)},sound⟩
  · contradiction"""

    def proof(self):
        answer, = self.spec()["allowed"]
        return f"""
open Theseus.Library.IntList Theseus.AllocationTrace

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program concrete :=
  Theseus.Library.IntList.implementation header

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller e.2)

theorem safe : NormalResult program {answer} := verified.normal

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem fixed : run program 2000 (initial program) = some (.normal {answer}) :=
  normal_eq (by decide +kernel)

theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed

{self.inventory_proof()}

#print axioms caller
#print axioms implementation
#print axioms verified
#print axioms disposal
"""

    def controls(self):
        answer, = self.spec()["allowed"]
        other = self.values[2]
        wrong = other if other != answer else answer + 1
        return {"wrong_result": f"""
theorem reject_wrong_result :
    ¬ VerifiedMain program (· = {wrong}) (fun _ => False) := by
  intro bad
  have h := Outcome.normal.inj (bad.only witness)
  omega
""", "aliased_output": """
theorem reject_alias (s : Library.IntList.Site) (n : Library.IntList.Node)
    (xs : List Library.IntList.Node) (g : Nat) (old : Int) :
    ¬ (Library.IntList.Action.pop n.data g old).valid s (n :: xs) :=
  fun outside => outside (.inr ⟨n,.head _,by simp [Library.IntList.Node.owns,Library.IntList.Node.data]⟩)
"""}
