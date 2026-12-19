"""Generated MiniVector proofs and allocation schedules for controlled failures."""
from dataclasses import dataclass
import json
import re

HEADER = "examples/library/mini_vector.hpp"


def schedule(request, copies, placeholders, capacity):
    """Use acquisition order for identity, including partial temporary vectors."""
    events = []
    acquired = []

    def build(extent, n):
        first = len(acquired)
        for kind, count in [("array", extent)] + [("single", 1)] * n:
            events.append(("acquire", len(acquired), kind, count))
            acquired.append((kind, count))
        return range(first, len(acquired))

    def destroy(group):
        for i in reversed(group):
            events.append(("release", i, *acquired[i]))

    first = build(1, 1)
    pair = build(2, 2)
    destroy(first)
    destroy(build(request, copies))
    destroy(build(request, placeholders))
    grown = build(4, 3)
    destroy(pair)
    moved = build(capacity, 3)
    destroy(grown)
    destroy(moved)
    return events


def observe(expected, trace):
    """Normalize only physical block names, then check the whole event sequence."""
    rows = trace.splitlines()
    if not rows or rows.pop() != "allocation boundary 0":
        raise ValueError("missing empty storage boundary")
    acquired, live, events = {}, set(), []
    for row in rows:
        match = re.fullmatch(r"allocation (acquire|release) ([1-9][0-9]*) (single|array) ([0-9]+)", row)
        if not match:
            raise ValueError(f"unexpected allocation event {row}")
        op, block, kind, size = match.groups()
        if op == "acquire":
            if block in acquired:
                raise ValueError(f"reused allocation {row}")
            acquired[block] = len(acquired)
            live.add(block)
        else:
            if block not in live:
                raise ValueError(f"unowned release {row}")
            live.remove(block)
        events.append((op, acquired[block], kind, int(size)))
    if live or events != expected:
        raise ValueError(f"allocation schedule {events}, expected {expected}, outstanding {live}")


def sample_proof(expected, trace):
    """Check the CLI sample in the Lean schedule model. No bounded-run premise."""
    actions = []
    for op, i, kind, size in expected:
        if op == "acquire":
            actions.append(f".acquire {json.dumps(kind == 'array')} {size}")
        else:
            actions.append(f".release {i}")
    events = []
    for line in trace.splitlines()[:-1]:
        _, op, block, kind, size = line.split()
        events.append(f".{op} ⟨{int(block)},{json.dumps(kind == 'array')},{int(size)}⟩")
    return f"""
private def expected : AllocationTrace.Schedule := [{','.join(actions)}]
private def observed : List AllocationTrace.Event := [{','.join(events)},.boundary []]
theorem allocation_sample : AllocationTrace.Matches [] [] expected observed :=
  AllocationTrace.conforms_iff.mp (by decide +kernel)
"""


@dataclass(frozen=True)
class Mini:
    shape: int
    x: int
    y: int

    def __post_init__(self):
        if not (0 <= self.shape <= 255 and 0 <= self.x <= 63 and 0 <= self.y <= 63):
            raise ValueError(self)

    def spec(self):
        which = self.shape % 2
        copies = self.shape >> 1 & 1
        placeholders = self.shape >> 2 & 1
        request = 3 + (self.shape >> 5 & 3)
        capacity = 5 + (self.shape >> 7) * 3
        extra = [capacity, 0, capacity-1][:(self.shape >> 3 & 3)]
        old = [self.x, self.y]
        final = old + [old[which]]
        return dict(domain="two live local sources, two caught failures, growing alias push",
                    inputs=old, copies=copies, placeholders=placeholders, index=which,
                    request=request, capacity=capacity, extra=extra,
                    catches=[[72, 1+copies], [71, 1+copies+placeholders]],
                    states=[[], [self.x], old, old, old, final, final] + [final]*len(extra),
                    schedule=schedule(request, copies, placeholders, capacity),
                    allowed=[sum(final) + final[1]])

    def source(self):
        s = self.spec()
        after_copy, after_move = (d for _, d in s["catches"])
        reserves = "".join(f"  v.reserve({n});\n" for n in s["extra"])
        return f"""#include "{HEADER}"
int main() {{
  GrowthPlan p;
  MiniVector v(p);
  Tracked first({self.x}, p);
  Tracked second({self.y}, p);
  v.push_back(first);
  v.push_back(second);

  const Tracked* keep = &v.at(0);
  p.copies = {s["copies"]};
  try {{
    v.reserve({s["request"]});
    return 1;
  }} catch (int code) {{
    if (code != 72 || p.destroyed != {after_copy} || v.size() != 2 || v.capacity() != 2 || &v.at(0) != keep)
      return 2;
  }}

  p.copies = -1;
  p.allocations = {s["placeholders"]+1};
  try {{
    v.reserve_move({s["request"]});
    return 3;
  }} catch (int code) {{
    if (code != 71 || p.destroyed != {after_move} || &v.at(0) != keep || v.at(0).value != {self.x})
      return 4;
  }}

  p.allocations = -1;
  v.push_back(v.at({s["index"]}));
  v.reserve_move({s["capacity"]});
{reserves}  return v.at(0).value + 2 * v.at(1).value + v.at(2).value;
}}
"""

    def open_client(self, program):
        s = self.spec()
        return f"""import Theseus.Library.Mini.Client
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Mini.Caller

def atPos (r c : Nat) := "case.cpp:" ++ toString r ++ ":" ++ toString c
def file : File :=
  ⟨"d35","d36","d37","d38","d39","d40","d41",atPos,
    atPos 5 {19+len(str(self.x))},atPos 6 {20+len(str(self.y))}⟩
def scenario : Input :=
  ⟨{self.x},{self.y},{json.dumps(bool(s['index']))},{s['copies']},{s['placeholders']},
    {s['request']},{s['capacity']},{json.dumps(s['extra'])}⟩

set_option maxRecDepth 8192 in
theorem entry : Entry program file scenario := by rfl

theorem admissible : Valid file scenario := by
  constructor
  · decide
  · unfold Fits; decide
  · decide
  · decide
  · decide
  · simp [scenario] <;> decide
  · decide

theorem inhabited : ∃ f a, Valid f a := ⟨_,_,admissible⟩

theorem counts : [scenario.afterCopy,scenario.afterMove] = {[d for _, d in s['catches']]} := rfl

theorem caller {{c : Views}} (spec : Spec program c) :
    VerifiedMain program (· = {s['allowed'][0]}) (fun _ => False) :=
  verify entry admissible spec

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        return f"""
open Theseus.Library.Mini
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Caller.Spec program views :=
  Theseus.Library.Mini.implementation header

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller e.2)

theorem safe : NormalResult program {answer} := verified.normal

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000
private theorem fixed : run program 10000 (initial program) = some (.normal {answer}) :=
  normal_eq (by decide +kernel)

theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed

#print axioms caller
#print axioms implementation
#print axioms verified
#print axioms counts
"""

    def controls(self):
        answer, = self.spec()["allowed"]
        return {"wrong_result": f"""
theorem reject_wrong_result :
    ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro bad
  have h := Outcome.normal.inj (bad.only witness)
  omega
""", "no_copy_failure": """
open Theseus.Library.Mini
theorem reject_no_copy_failure : ¬ Caller.Valid file {scenario with copies := 2} := by
  intro bad
  exact Nat.lt_irrefl 2 bad.prefixSize.1
""", "stale_borrow": """
theorem reject_stale {m out s q u cost x}
    (growth : Grow.Completed m out s q u cost)
    (old : q.Borrow scenario.index x) : ¬ u.Borrow scenario.index x :=
  growth.invalidates old scenario.index
"""}
