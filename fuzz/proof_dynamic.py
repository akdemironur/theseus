"""Independent reverse callers with dynamic array ownership and disposal."""
from dataclasses import dataclass

HEADER = "examples/library/reverse.hpp"


@dataclass(frozen=True)
class Dynamic:
    shape: int
    initial: int
    count: int

    def __post_init__(self):
        if not (0 <= self.shape < 12 and 0 <= self.initial <= 240 and 0 <= self.count <= 5):
            raise ValueError(self)

    @property
    def offset(self):
        return self.shape % 3

    @property
    def values(self):
        n = self.offset + self.count
        extent = n + int(self.shape < 6 or n == 0)
        return list(range(self.initial, self.initial + extent))

    @property
    def index(self):
        return [self.offset, self.offset + self.count, 0, len(self.values)-1][self.shape // 3]

    def spec(self):
        before = self.values
        after = before.copy()
        lo, hi = self.offset, self.offset + self.count
        after[lo:hi] = reversed(after[lo:hi])
        return dict(domain="successful new int[n], valid slice, in-range observation, delete[]",
                    inputs=before, offset=lo, count=self.count, post=after, index=self.index,
                    frame=[before[:lo], before[hi:]], allowed=[after[self.index]],
                    events=[["acquire", "array", len(before)], ["release", "array", len(before)],
                            ["boundary", 0]])

    def source(self):
        values = ", ".join(f"{x:<3}" for x in self.values)
        return f"""#include "{HEADER}"

int main() {{
  int* data = new int[{len(self.values)}]{{{values}}};
  reverse(data + {self.offset}, {self.count});
  int answer = data[{self.index}];
  delete[] data;
  return answer;
}}
"""

    def open_client(self, program):
        lo, hi = self.offset, self.offset + self.count
        xs = self.values
        answer, = self.spec()["allowed"]
        return f"""import Theseus.Library.Dynamic.Client
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library

def pos (row col : Nat) : String := s!"case.cpp:{{row}}:{{col}}"
def layout : Dynamic.Client.Layout :=
  ⟨"d4", "d5", pos, fun j => pos 4 (26 + 5*j)⟩

def Domain (xs : List Int) (lo n i : Nat) : Prop :=
  0 < xs.length ∧ xs.length ≤ 2147483647 ∧ lo + n ≤ xs.length ∧ i < xs.length ∧
  ∀ x ∈ xs, Fits x

theorem admissible : Domain {xs} {lo} {self.count} {self.index} := by
  simp [Domain, Fits]

theorem inhabited : ∃ xs lo n i, Domain xs lo n i := ⟨_, _, _, _, admissible⟩

set_option maxRecDepth 4096 in
theorem entry : Dynamic.Client.Entry program layout "_Z7reversePii" {xs} {lo} {self.count} {self.index} := rfl

theorem caller (spec : Reverse.Spec program "_Z7reversePii") :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  obtain ⟨_, bound, _, _, fits⟩ := admissible
  exact Dynamic.Client.verify (left := {xs[:lo]}) (xs := {xs[lo:hi]}) (right := {xs[hi:]})
    entry (by decide) fits bound rfl spec

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        n = len(self.values)
        return f"""
open Theseus.Library Theseus.AllocationTrace

theorem header : Header.Linked Dynamic.library program := by
  constructor <;> first | rfl | decide

theorem implementation : Reverse.Spec program "_Z7reversePii" :=
  Dynamic.reverse_spec header

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller e.2)

theorem safe (s : State) (path : Reaches program .all (initial program) s) :
    match s with
    | .live .. => ∃ t, Step program .all s t
    | .final (.normal z) => z = {answer}
    | .final (.terminated _) | .final (.fault _) => False := by
  cases s with
  | live => exact adequacy verified _ path
  | final o => cases o <;> exact adequacy verified _ path

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem fixed : run program 500 (initial program) = some (.normal {answer}) :=
  normal_eq (by decide +kernel)

theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed

theorem disposal : ∃ j, Projection program .all (initial program)
    [.acquire ⟨j,true,{n}⟩, .release ⟨j,true,{n}⟩, .boundary []] (.final (.normal {answer})) :=
  array_witness fixed (by decide +kernel)

#print axioms caller
#print axioms implementation
#print axioms verified
#print axioms disposal
"""

    def controls(self):
        answer, = self.spec()["allowed"]
        n = len(self.values)
        return {"wrong_result": f"""
theorem reject_wrong_result :
    ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro wrong
  have h := Outcome.normal.inj (wrong.only witness)
  omega
""", "wrong_extent": f"""
theorem reject_wrong_extent :
    AllocationTrace.oneArray {n+1} (AllocationTrace.record program 500 (initial program)) = false :=
  by decide +kernel
"""}
