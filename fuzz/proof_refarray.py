"""Generated clients sharing the RefArray proof across all four selections."""
from dataclasses import dataclass
import json

INCLUDE = "examples/library"
HEADER = INCLUDE + "/ref_array_instances.hpp"
NESTED = (INCLUDE + "/ref_array.hpp", INCLUDE + "/mini_vector.hpp")


@dataclass(frozen=True)
class RefArray:
    shape: int
    x: int
    y: int

    def __post_init__(self):
        if not (0 <= self.shape <= 255 and 0 <= self.x <= 240 and 0 <= self.y <= 240):
            raise ValueError(self)

    @property
    def tracked(self):
        return bool(self.shape & 2)

    @property
    def capacity(self):
        return 4 if self.shape & 1 else 2

    @property
    def selection(self):
        return ("tracked" if self.tracked else "int") + str(self.capacity)

    def spec(self):
        # Track identity separately from value, even when x == y.
        mid = [bool(self.shape & (64 << j)) for j in range(self.capacity-2)]
        index = (self.shape >> 4) % self.capacity
        calls = (self.shape >> 2) % 4
        slots = [False, *mid, True]
        states = [slots.copy()]
        for _ in range(calls):
            slots[0], slots[-1] = slots[-1], slots[0]
            states.append(slots.copy())
        answer = self.y if slots[index] else self.x
        return dict(domain="two live objects, repeated references allowed",
                    inputs=[self.x, self.y], selection=self.selection, calls=calls,
                    index=index, middle=mid, states=states, choice=slots[index],
                    private_slots=9*calls+2, allowed=[answer])

    def source(self):
        s = self.spec()
        ty = "Tracked" if self.tracked else "int"
        locals_ = (["    GrowthPlan plan;", f"    Tracked x({self.x}, plan);",
                    f"    Tracked y({self.y}, plan);"] if self.tracked
                   else [f"    int x = {self.x};", f"    int y = {self.y};"])
        items = ", ".join("&y" if y else "&x" for y in s["states"][0])
        read = ".value" if self.tracked else ""
        return "\n".join([
            f'#include "{HEADER}"', "", "int main() {", *locals_,
            f"    {ty}* items[{self.capacity}]{{{items}}};",
            f"    borrowed::RefArray<{ty}, {self.capacity}> a{{items}};",
            *(["    borrowed::exchange_ends(a);"] * s["calls"]),
            f"    return a.at({s['index']}){read};", "}", ""])

    def open_client(self, program):
        s = self.spec()
        mid, choice = json.dumps(s["middle"]), json.dumps(s["choice"])
        if self.tracked:
            module, element, typ = "ObjectLifetime", "(objectsOf (Objects.resource locs))", "Theseus.Library.Mini.Item"
            ids, start, lit, bracket, init = 60, 5, 15, 22, 37
            extra = f"""
def locs : Objects.Locations :=
  ⟨"d59",atPos 4 16,atPos 5 13,atPos 6 13,atPos 5 {17+len(str(self.x))},atPos 6 {17+len(str(self.y))}⟩
theorem side : Objects.Conditions file locs {self.x} {self.y} := by
  constructor <;> first | decide | unfold Fits; decide
"""
            pre = "Objects.pre file locs"
            premise = " (objs : Header.Linked Theseus.Library.Mini.library program)"
            apply = "Objects.verify entry admissible objs side"
        else:
            module, element, typ = "NumberLifetime", "integers", "Number"
            ids, start, lit, bracket, init = 59, 4, 13, 18, 33
            extra, pre, premise = "", "Numbers.pre file", ""
            apply = "Numbers.verify entry admissible (by unfold Fits; decide) (by unfold Fits; decide) (by decide)"
        bindings = ",".join(f'"d{i}"' for i in range(ids, ids+4))
        slots, begin = start+2, start+4
        end = begin+s["calls"]
        calls = ",".join(f"⟨atPos {j} 5,atPos {j} 29⟩" for j in range(begin, end))
        return f"""import Theseus.Library.RefArray.{module}
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.RefArray Theseus.Library.RefArray.Caller

def atPos (r c : Nat) := "case.cpp:" ++ toString r ++ ":" ++ toString c
def file : File :=
  ⟨{bindings},atPos {start} {lit},atPos {start+1} {lit},atPos {slots} {bracket},
    fun i => atPos {slots} ({bracket+1}+4*i),fun i => atPos {slots} ({bracket+2}+4*i),
    atPos {slots+1} {init},atPos {slots+1} {init+1},
    ⟨[{calls}],atPos {end} 12,atPos {end} 17,{s['index']}⟩⟩
def selectedCase := Selection.{self.selection}
def interior : List Bool := {mid}
theorem admissible : Request selectedCase.template file interior {choice} := by
  constructor <;> decide
theorem inhabited : ∃ d f m c, Request d f m c := ⟨_,_,_,_,admissible⟩
theorem cost : file.tail.cost = {s['private_slots']} := rfl
def states := (List.range (file.tail.calls.length+1)).map fun n =>
  Caller.swapped (file.tail.calls.take n) false interior true
theorem prefixes : states = {json.dumps(s['states'])} := rfl
{extra}
set_option maxRecDepth 8192 in
theorem entry : Caller.Entry program selectedCase.template file {element} interior
    ({pre} {self.x} {self.y}) := by rfl

theorem caller {{V : View {typ}}}{premise}
    (spec : Spec program selectedCase.template V {element})
    (setup : Setup program selectedCase.template V {element}) :
    VerifiedMain program (· = {s['allowed'][0]}) (fun _ => False) :=
  {apply} spec setup

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        small = json.dumps(self.capacity == 2)
        if self.tracked:
            element = "(objectsOf (Caller.Objects.resource locs))"
            external = """
theorem elements : Header.Linked Theseus.Library.Mini.library program := by
  constructor <;> first | rfl | decide
"""
            arg, body = " elements", f"objects_spec header {small} _"
        else:
            element, external, arg, body = "integers", "", "", f"numbers_spec header {small}"
        return f"""
open Theseus.Library.RefArray
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide
{external}
theorem implementation : Spec program selectedCase.template concrete {element} ∧
    Setup program selectedCase.template concrete {element} :=
  ⟨{body},setup_link header selectedCase⟩

theorem verified : VerifiedMain program (· = {answer}) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun e => caller{arg} e.2.1 e.2.2)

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
#print axioms prefixes
"""

    def controls(self):
        other = RefArray(self.shape ^ 1, self.x, self.y)
        foreign = RefArray(self.shape ^ 2, self.x, self.y)
        answer, = self.spec()["allowed"]
        return {"wrong_result": f"""
theorem reject_wrong_result :
    ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro bad
  have h := Outcome.normal.inj (bad.only witness)
  omega
""", "wrong_capacity": f"""
open Theseus.Library.RefArray
theorem reject_wrong_capacity (c : Bool) :
    ¬ Caller.Request Selection.{other.selection}.template file interior c := by
  intro bad
  exact (by decide : {self.capacity} ≠ {other.capacity}) bad.length
""", "foreign_dictionary": f"""
theorem reject_foreign_dictionary :
    ¬ Matches program selectedCase.template Selection.{foreign.selection}.symbols := by
  intro bad
  have eq := (linked header selectedCase).exchange.symm.trans bad.exchange
  have param := congrArg (fun f => f.params.map Param.id) (Option.some.inj eq)
  exact (by decide : [selectedCase.symbols.arg] ≠ [Selection.{foreign.selection}.symbols.arg]) param
"""}
