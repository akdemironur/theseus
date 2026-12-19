"""Generate caught MiniVector method histories and predict all table transitions."""
from dataclasses import dataclass
import json

from proof_mini import HEADER

LIMIT = 1048576


def simulate(ops):
    """Track the actual table and all owned elements by acquisition index."""
    schedule = []
    allocations = []

    def acquire(kind, extent):
        i = len(allocations)
        allocations.append((kind, extent))
        schedule.append(("acquire", i, kind, extent))
        return i

    def release(i):
        schedule.append(("release", i, *allocations[i]))

    def replace(capacity, count, previous):
        group = [acquire("array", capacity)]
        group.extend(acquire("single", 1) for _ in range(count))
        for i in reversed(previous):
            release(i)
        return group

    group = replace(1, 1, [])
    group = replace(2, 2, group)
    capacities = [2]
    sizes = [2]
    caught = []
    for i, (name, n) in enumerate(ops):
        cap, size = capacities[-1], sizes[-1]
        if name == "clear":
            while len(group) > 1:
                release(group.pop())
            size = 0
        elif name in ("reserve", "reserve_move"):
            if n > LIMIT:
                caught.append((i, 73))
            elif n > cap:
                group = replace(n, size, group)
                cap = n
        elif name not in ("size", "capacity"):
            raise ValueError(name)
        capacities.append(cap)
        sizes.append(size)
    for i in reversed(group):
        release(i)
    return dict(ops=ops, capacities=capacities, sizes=sizes, catches=caught,
                schedule=schedule, allowed=[capacities[-1]])


@dataclass(frozen=True)
class History:
    shape: int
    x: int
    y: int

    def __post_init__(self):
        if not (0 <= self.shape <= 255 and 0 <= self.x <= 63 and 0 <= self.y <= 63):
            raise ValueError(self)

    def operations(self):
        choices = ("reserve", "reserve_move")
        left = choices[self.shape & 1]
        right = choices[1 - (self.shape & 1)]
        rejected = (choices[(self.shape >> 1) & 1], LIMIT + 1)
        ops = [(left, 3 + self.x % 8)]
        ops.insert((self.shape >> 2) & 1, rejected)
        ops.extend([("size", None), ("capacity", None), (left, self.x % 3)][:self.shape >> 3 & 3])
        clear = self.shape >> 5 & 3
        if clear & 1:
            ops.append(("clear", None))
        ops.append((right, 12 + self.y % 12))
        if clear & 2:
            ops.append(("clear", None))
        if self.shape & 128:
            ops.append((left, 24 + self.x % 8))
        return ops

    def spec(self):
        return dict(domain="two live sources, unrestricted plan, independent catches",
                    inputs=[self.x, self.y], **simulate(self.operations()))

    def source(self):
        calls = "".join(
            f"  try {{ v.{name}({'' if n is None else n}); }} catch (int code) {{}}\n"
            for name, n in self.operations())
        return f"""#include "{HEADER}"
int main() {{
  GrowthPlan p;
  MiniVector v(p);
  Tracked first({self.x}, p);
  Tracked second({self.y}, p);
  v.push_back(first);
  v.push_back(second);

  const Tracked* keep = &v.at(0);
{calls}  return v.capacity();
}}
"""

    def open_client(self, program):
        ops = self.operations()
        entries = []
        for i, (name, n) in enumerate(ops):
            if n is None:
                action = f".{name}"
            else:
                move = name == "reserve_move"
                action = f".reserve {json.dumps(move)} {n} (atPos {11+i} {24 if move else 19})"
            entries.append(f'⟨"d{40+i}",atPos {11+i} 9,{action}⟩')
        patterns = " | ".join("rfl" for _ in entries)
        return f"""import Theseus.Library.Mini.HistoryClient
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Mini

def atPos (r c : Nat) := "case.cpp:" ++ toString r ++ ":" ++ toString c
def file : Caller.File :=
  ⟨"d35","d36","d37","d38","d39","d40","d41",atPos,
    atPos 5 {19+len(str(self.x))},atPos 6 {20+len(str(self.y))}⟩
def scenario : Caller.Input := ⟨{self.x},{self.y},false,0,0,3,5,[]⟩
def lines : List History.Line := [{','.join(entries)}]
def last := atPos {11+len(ops)} 10

set_option maxRecDepth 8192 in
theorem entry : History.Entry program file scenario lines last := by rfl

theorem admissible : Caller.Valid file scenario := by
  constructor
  · decide
  · unfold Fits; decide
  · decide
  · decide
  · decide
  · intro n h; cases h
  · decide

theorem valid : ∀ l ∈ lines, l.valid := by
  intro l mem
  simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with {patterns} <;> simp only [History.Line.valid,Fits] <;> decide

theorem inhabited : ∃ ls : List History.Line, ls ≠ [] ∧ ∀ l ∈ ls, l.valid :=
  ⟨lines,List.cons_ne_nil _ _,valid⟩

theorem prefixes : lines.scanl History.update 2 = {self.spec()['capacities']} := rfl

theorem caller {{c : Caller.Views}} {{borrow : Append.SourceView}}
    (spec : Caller.Spec program c ∧ History.Spec program c.v c.pv borrow) :
    VerifiedMain program (· = {self.spec()['allowed'][0]}) (fun _ => False) :=
  History.verify entry admissible valid (by decide) spec.1 spec.2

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

theorem implementation : Caller.Spec program views ∧
    History.Spec program views.v views.pv Tracked.Members :=
  ⟨Theseus.Library.Mini.implementation header,History.implementation header⟩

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
#print axioms prefixes
"""

    def controls(self):
        return {"wrong_result": """
theorem reject_zero : ¬ VerifiedMain program (· = 0) (fun _ => False) := by
  intro wrong
  have := Outcome.normal.inj (wrong.only witness)
  omega
""", "uncaught_limit": """
theorem reject_limit : ¬ VerifiedMain program (· = 1048577) (fun _ => False) := by
  intro wrong
  have := Outcome.normal.inj (wrong.only witness)
  omega
""", "edited_handler": """
open Theseus.Library.Mini
private def edited := lines.modify 0 (fun l => { l with id := "changed" })
theorem reject_handler : ¬History.Entry program file scenario edited last := by
  intro changed
  have equal := entry.symm.trans changed
  let handler : Theseus.State → Option String := fun st => match st with
    | .live (.exec (.block body) :: _) _ _ =>
      match (body[7]? : Option Stmt) with
      | some (Stmt.attempt _ ((some param,_)::_)) => some param.id
      | _ => none
    | _ => none
  have impossible : some "d40" = some "changed" := congrArg handler equal
  contradiction
"""}
