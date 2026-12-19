"""Linked literal histories for the pinned ring-span-lite specialization."""
from dataclasses import dataclass
from hashlib import sha256

INCLUDE = "third_party/ring-span-lite/include"
HEADER = INCLUDE + "/nonstd/ring_span.hpp"
SELECTION = "examples/library/ring_selection.cpp"


def pin(root):
    for name, digest in (
            (HEADER, "9cdd8ffbfdaf35efe0050f53667370bee49082dc445118a76198d492a68ac9a3"),
            ("third_party/ring-span-lite/LICENSE.txt",
             "c9bff75738922193e67fa726fa225535870d2aa1059f91452c411736284ad566")):
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected ring-span-lite v0.7.0 digest for {name}")


@dataclass(frozen=True)
class Ring:
    shape: int
    base: int
    overwrites: int

    def __post_init__(self):
        if not (0 <= self.shape <= 7 and 0 <= self.base <= 240 and 1 <= self.overwrites <= 4):
            raise ValueError(self)

    @property
    def capacity(self):
        return 1 + self.shape % 4

    @property
    def inputs(self):
        values = list(range(self.base, self.base+self.capacity+self.overwrites))
        return values[::-1] if self.shape >= 4 else values

    def spec(self):
        # This prediction uses Python lists, before import or execution.
        states, current = [], []
        for x in self.inputs:
            if len(current) == self.capacity:
                current.pop(0)
            current.append(x)
            states.append(current.copy())
        answer = current.pop(0)
        # The phase 1 FIFO would have kept the first push on every full push.
        if answer == self.inputs[0] or states[-1] != self.inputs[-self.capacity:]:
            raise ValueError(self)
        return dict(capacity=self.capacity, inputs=self.inputs, windows=states,
                    post=current, allowed=[answer], rejecting_fifo=self.inputs[0])

    def source(self):
        return '\n'.join([
            "#include <nonstd/ring_span.hpp>", "", "int main() {",
            f"  int data[{self.capacity}] = {{}};",
            f"  nonstd::ring_span<int> samples(data, data + {self.capacity});",
            *(f"  samples.push_back({x});" for x in self.inputs),
            "  return samples.pop_front();", "}", ""])

    def open_client(self, program):
        expected = self.spec()
        answer, = expected["allowed"]
        return f"""import Theseus.Library.Ring.History
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Ring Theseus.Library.Ring.Client

def valuesPushed : List Int := {self.inputs}
def capacityN : Nat := {self.capacity}
def retained : List Int := {expected["post"]}

theorem admissible : ∀ x ∈ valuesPushed, Fits x := by
  simp only [valuesPushed, List.mem_cons, List.not_mem_nil, or_false]
  intro x member
  unfold Fits
  omega

theorem inhabited : ∃ x, x ∈ valuesPushed := ⟨{self.inputs[0]},by decide⟩

set_option maxRecDepth 8192 in
theorem entry : Entry program "case.cpp" capacityN (history "case.cpp" valuesPushed) := rfl

theorem prefixes :
    valuesPushed.scanl (Model.window capacityN) [] = [] :: {expected["windows"]} := by decide

theorem prediction :
    valuesPushed.foldl (Model.window capacityN) [] = {answer} :: retained := by decide

theorem caller {{V : View}} {{A : Attachment}} (spec : Spec program V A) (alive : Recover V A) :
    VerifiedMain program (· = {answer}) (fun _ => False) :=
  verifyHistory spec alive entry (by decide) (by decide) admissible (by decide) prediction

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        return f"""
open Theseus.Library.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program concrete attached ∧ Recover concrete attached :=
  ⟨(api header).toSpec,recover⟩

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller e.2.1 e.2.2)

theorem safe : NormalResult program {answer} := verified.normal

theorem witness : OutcomeOf program (.normal {answer}) :=
  initial_sound (fuel := 5000) (normal_eq (by decide +kernel))

#print axioms prefixes
#print axioms caller
#print axioms implementation
#print axioms verified
"""

    def controls(self):
        expected = self.spec()
        return {"reject_on_full": f"""
theorem reject_phase_one_prediction :
    ¬ VerifiedMain program (· = {expected["rejecting_fifo"]}) (fun _ => False) := by
  intro wrong
  have h := Outcome.normal.inj (wrong.only witness)
  omega
""", "stale_element": f"""
theorem reject_stale_element :
    valuesPushed.foldl (Theseus.Library.Ring.Model.window capacityN) [] ≠
      {self.inputs[:self.capacity]} := by decide
"""}
