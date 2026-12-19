"""Move-only callers with independent payload and disposal predictions."""
from dataclasses import dataclass

HEADER = "examples/library/unique_int.hpp"


@dataclass(frozen=True)
class Unique:
    shape: int
    initial: int
    delta: int

    def __post_init__(self):
        if not (0 <= self.shape < 6 and 0 <= self.initial <= 240 and 0 <= self.delta <= 7):
            raise ValueError(self)

    @property
    def caught(self):
        return self.shape >= 4

    @property
    def values(self):
        x = self.initial
        y, z = x + self.delta, x + 2*self.delta
        if not self.caught:
            return [y]
        return [x, y, z] if self.shape == 4 else [z, y, x]

    def spec(self):
        # Distinguish acquisition identities even when all values are equal.
        actions = [["acquire", 0]]
        if self.caught:
            actions.extend([["acquire", 1], ["release", 0], ["acquire", 2],
                            ["release", 2], ["release", 1]])
        else:
            actions.append(["release", 0])
        return dict(domain="distinct owners, live transfer, successful int allocations",
                    inputs=self.values, caught=self.caught, inventory=actions,
                    allowed=[self.values[int(self.caught)]])

    def source(self):
        prefix = f'#include "{HEADER}"\n\nint main() {{\n'
        if not self.caught:
            checks = "  if (a.get() != nullptr) return 1;\n" * self.shape
            return prefix + f"""  UniqueInt a(new int({self.values[0]}));
  UniqueInt b(static_cast<UniqueInt&&>(a));
{checks}  return *b.get();
}}
"""
        x, y, z = self.values
        return prefix + f"""  try {{
    UniqueInt a;
    UniqueInt b(new int({x}));
    a = static_cast<UniqueInt&&>(b);
    if (b.get() != nullptr) return 1;
    b.reset(new int({y}));
    a = static_cast<UniqueInt&&>(b);
    a = static_cast<UniqueInt&&>(a);
    UniqueInt c(a.release());
    if (a.get() != nullptr) return 2;
    b.reset(new int({z}));
    b.reset(nullptr);
    throw *c.get();
  }} catch (int answer) {{
    return answer;
  }}
}}
"""

    def open_client(self, program):
        answer, = self.spec()["allowed"]
        if self.caught:
            x, y, z = self.values
            entry = f"Caller.EntryB program file {x} {y} {z}"
            apply = """Caller.second spec entry (by decide) (by decide) (by decide)
    admissible.1 admissible.2.1 admissible.2.2"""
        else:
            entry = f"Caller.EntryMoves program file {answer} {self.shape}"
            apply = "Caller.moves spec entry (by decide) admissible (by decide)"
        domain = " ∧ ".join(f"Fits {x}" for x in self.values)
        return f"""import Theseus.Library.Unique.Client
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Unique

def file := Caller.source "case.cpp"
theorem admissible : {domain} := by unfold Fits; decide
theorem inhabited : ∃ x, Fits x := ⟨{answer}, by unfold Fits; decide⟩

set_option maxRecDepth 4096 in
theorem entry : {entry} := rfl

theorem caller {{V : View}} (spec : Spec program V) :
    VerifiedMain program (· = {answer}) (fun _ => False) :=
  ({apply}).verified

end Campaign
"""

    def projection(self):
        if self.caught:
            names = "a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧"
        else:
            names = "a,"
        events = [f".{action} ⟨{'abc'[i]},false,1⟩" for action, i in self.spec()["inventory"]]
        return (f"∃ {names} AllocationTrace.Projection program .all (initial program)\n"
                f"    [{','.join(events)},.boundary []] (.final (.normal {self.spec()['allowed'][0]}))")

    def proof(self):
        answer, = self.spec()["allowed"]
        witness = "order_witness" if self.caught else "moved_witness"
        return f"""
open Theseus.Library.Unique

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program concrete :=
  Theseus.Library.Unique.implementation header

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller e.2)

theorem safe : NormalResult program {answer} := verified.normal

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
private theorem fixed : run program 1200 (initial program) = some (.normal {answer}) :=
  normal_eq (by decide +kernel)

theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed

theorem disposal : {self.projection()} :=
  Events.{witness} fixed (by decide +kernel)

#print axioms caller
#print axioms implementation
#print axioms verified
#print axioms disposal
"""

    def controls(self):
        answer, = self.spec()["allowed"]
        count = len(self.spec()["inventory"])
        return {"wrong_result": f"""
theorem reject_wrong_result :
    ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro wrong
  have h := Outcome.normal.inj (wrong.only witness)
  omega
""", "extra_release": f"""
set_option maxHeartbeats 5000000 in
theorem reject_extra_release :
    (AllocationTrace.record program 1200 (initial program)).length ≠ {count+2} := by
  decide +kernel
"""}
