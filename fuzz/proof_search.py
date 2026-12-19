"""A typed search client, with an independent first-match and operation oracle."""
from dataclasses import dataclass

HEADER = "examples/library/search.hpp"
SELECTION = "examples/library/search_selection.cpp"


@dataclass(frozen=True)
class Search:
    shape: int
    cells: int
    query: int

    def __post_init__(self):
        if not (0 <= self.shape < 8 and 0 <= self.cells <= 255 and 0 <= self.query < 125):
            raise ValueError(self)

    @property
    def unsigned(self):
        return bool(self.shape & 4)

    @property
    def capacity(self):
        return 4 if self.shape & 2 else 2

    @property
    def cursor(self):
        return bool(self.shape & 1)

    @property
    def selection(self):
        return ("uint" if self.unsigned else "int") + str(self.capacity)

    def spec(self):
        # Each two-bit digit is a cell. The query holds three base-five
        # digits, two ordered positions and a key which may be absent.
        n = self.capacity
        values = [(self.cells >> (2*i)) & 3 for i in range(n)]
        key, positions = divmod(self.query, 25)
        first, last = sorted(i % (n+1) for i in divmod(positions, 5))
        answer = next((j for j in range(first, last) if values[j] == key), last)
        events, current = [], first
        while True:
            events += [["ne", current, last], ["eq", current, last]]
            if current == last:
                break
            events.append(["read", current, values[current]])
            if values[current] == key:
                break
            events.append(["advance", current])
            current += 1
        if current != answer:
            raise ValueError("first-match and cursor oracles disagree")
        return dict(domain="0 <= first <= last <= capacity, live array, same owner",
                    inputs=values, first=first, last=last, key=key,
                    mode="object" if self.cursor else "raw", selection=self.selection,
                    frame=[values[:first], values[last:]], events_expected=events,
                    private_slots=4+len(events) if self.cursor else 2, allowed=[answer])

    def source(self):
        arg = self.spec()
        ty, suffix = ("unsigned", "u") if self.unsigned else ("int", "")
        method = "cursor_index" if self.cursor else "pointer_index"
        cells = ", ".join(str(x)+suffix for x in arg["inputs"])
        return f"""#include "{HEADER}"

int main() {{
    {ty} a[{self.capacity}]{{{cells}}};
    search::Range<{ty}> r{{{arg["first"]}u, {arg["last"]}u, {arg["key"]}{suffix}}};
    return int(search::{method}(a, r));
}}
"""

    def open_client(self, program):
        arg = self.spec()
        first, last, cells = arg["first"], arg["last"], arg["inputs"]
        left, mid, right = cells[:first], cells[first:last], cells[last:]
        brace, step, fields = (18, 4, 30) if self.unsigned else (13, 3, 25)
        actual = 37 if self.cursor else 38
        return f"""import Theseus.Library.Search.Client
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Search

def file : Caller.File :=
  let atPos := fun row col : Nat => "case.cpp:" ++ toString row ++ ":" ++ toString col
  ⟨"d40","d41",atPos 4 {brace},fun i => atPos 4 ({brace+1}+{step}*i),
    ⟨atPos 5 {fields},fun u => atPos 5 (match u with
      | .first => {fields+1} | .last => {fields+5} | .key => {fields+9})⟩,
    atPos 6 12,atPos 6 16,atPos 6 {actual},atPos 6 {actual+3}⟩
def input : Caller.Input :=
  ⟨.{self.selection},.{arg['mode']},{left},{mid},{right},{arg['key']}⟩

theorem admissible : Caller.Conditions file input := by
  refine ⟨by decide,rfl,?_⟩
  intro z hz
  simp [input,Caller.Input.full] at hz
  simp [input,Caller.Input.d,Selection.template,Scalar.fits]
  omega

theorem inhabited : ∃ f a, Caller.Conditions f a := ⟨file,input,admissible⟩
theorem cost : input.mode.slots input.key input.xs = {arg["private_slots"]} := rfl

set_option maxRecDepth 8192 in
theorem entry : Caller.Entry file input program := by constructor <;> rfl

theorem caller (spec : Spec program input.d) :
    VerifiedMain program (· = {arg['allowed'][0]}) (fun _ => False) :=
  Caller.verify entry admissible spec

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        return f"""
open Theseus.Library.Search
theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program input.d :=
  Theseus.Library.Search.implementation header .{self.selection}

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller e.2)

theorem safe : NormalResult program {answer} := verified.normal

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
private theorem fixed : run program 2000 (initial program) = some (.normal {answer}) :=
  normal_eq (by decide +kernel)
theorem witness : OutcomeOf program (.normal {answer}) := initial_sound fixed

#print axioms caller
#print axioms implementation
#print axioms verified
#print axioms cost
"""

    def controls(self):
        arg = self.spec()
        other = Search(self.shape ^ 2, self.cells, self.query).selection
        return {"wrong_result": f"""
theorem reject_wrong_result :
    ¬ VerifiedMain program (· = {arg['allowed'][0]+1}) (fun _ => False) := by
  intro bad
  have h := Outcome.normal.inj (bad.only witness)
  omega
""", "wrong_capacity": f"""
open Theseus.Library.Search
theorem reject_wrong_capacity :
    input.d.fn input.mode ≠ Selection.{other}.template.fn input.mode :=
  Selection.distinct input.c .{other} input.mode input.mode (.inl (by decide))
""", "foreign_end": """
theorem reject_foreign_end (m : Memory) (i j : Iter.Position) (ne : i.owner ≠ j.owner) :
    ¬ Iter.Span m i j := fun h => ne h.same
"""}
