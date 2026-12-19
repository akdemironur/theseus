"""Subrange clients with one or two calls to the checked reverse function."""
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Reverse:
    shape: int
    start: int
    count: int

    def __post_init__(self):
        if not (0 <= self.shape < 10 and 0 <= self.start <= 240 and 0 <= self.count <= 4):
            raise ValueError(self)

    @property
    def offset(self):
        return 1 if self.shape >= 8 else self.shape % 2

    @property
    def twice(self):
        return self.shape == 9 if self.shape >= 8 else bool(self.shape & 2)

    @property
    def values(self):
        extent = self.offset + self.count + int(self.shape < 8)
        return list(range(self.start, self.start + extent))

    @property
    def index(self):
        if self.shape >= 8:
            return self.count  # last element, prefix when count = 0
        if self.shape >= 4:
            return self.offset + self.count  # untouched suffix
        return self.offset  # first element or suffix when count = 0

    def spec(self):
        before = self.values
        after = before.copy()
        lo, hi = self.offset, self.offset + self.count
        calls = 1 + int(self.twice)
        for _ in range(calls):
            after[lo:hi] = reversed(after[lo:hi])
        return dict(domain="nonempty int array, in-range read and bounded subrange",
                    inputs=before, offset=lo, count=self.count, calls=calls, post=after,
                    frame=[before[:lo], before[hi:]], index=self.index, allowed=[after[self.index]])

    def source(self):
        path = Path(__file__).resolve().parents[1] / "examples/library/reverse.cpp"
        function, sep, _ = path.read_text().partition("int main()")
        if not sep:
            raise ValueError("reverse example missing main")
        # Fixed-width clauses give a stable position map, checked against the import.
        values = ", ".join(f"{x:<3}" for x in self.values)
        call = f"  reverse(a + {self.offset}, {self.count});\n"
        return (function + f"int main() {{\n  int a[{len(self.values)}] = {{{values}}};\n"
                + call * (1 + self.twice) + f"  return a[{self.index}];\n}}\n")

    def open_client(self, program):
        lo, hi = self.offset, self.offset + self.count
        xs = self.values
        answer, = self.spec()["allowed"]
        return f"""import Theseus.Library.Reverse.ClientGenerated
import Theseus.Library.Reverse.Syntax
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Reverse

def source : Theseus.Library.Reverse.Source :=
  ⟨"_Z7reversePii", "d0", "d1", "d2", "d3", fun line col => s!"case.cpp:{{line}}:{{col}}"⟩

def Domain (xs : List Int) (off n i : Nat) : Prop :=
  0 < xs.length ∧ xs.length ≤ 2147483647 ∧ off + n ≤ xs.length ∧ i < xs.length ∧
  2 + 2 * cost n ≤ 2^31 ∧ ∀ x ∈ xs, Fits x

theorem admissible : Domain {xs} {lo} {self.count} {self.index} := by
  simp [Domain, cost, Fits]

theorem inhabited : ∃ xs lo n i, Domain xs lo n i := ⟨_, _, _, _, admissible⟩

theorem caller (spec : Spec program source.fn) :
    VerifiedMain program (· = {answer}) (fun _ => False) := by
  obtain ⟨positive, fit, _, _, room, values⟩ := admissible
  exact Client.generated (id := "d4") (l := source.loc)
    (left := {xs[:lo]}) (xs := {xs[lo:hi]}) (right := {xs[hi:]})
    (twice := {str(self.twice).lower()}) (i := {self.index}) spec rfl positive fit room values rfl

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        return f"""
theorem implementation : Library.Reverse.Spec program source.fn :=
  Library.Reverse.implementation (s := source) rfl ⟨rfl, by decide, by decide, by decide⟩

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem witness : OutcomeOf program (.normal {answer}) :=
  initial_sound (fuel := 500) (normal_eq (by decide +kernel))
"""

    def controls(self):
        answer, = self.spec()["allowed"]
        return {"wrong_cell_result": f"""
theorem reject_wrong_cell_result :
    ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro wrong
  have h := Outcome.normal.inj (wrong.only witness)
  omega
""", "wrong_callee": """
theorem reject_wrong_callee :
    ¬ ({source with fn := "other"} : Theseus.Library.Reverse.Source).Matches program := by
  intro h
  cases h
"""}
