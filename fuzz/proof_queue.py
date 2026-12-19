"""Generated independent clients of the imported queue.hpp contracts."""
from dataclasses import dataclass


HEADER = "examples/library/queue.hpp"


@dataclass(frozen=True)
class Queue:
    shape: int
    initial: int
    length: int

    def __post_init__(self):
        if not (0 <= self.shape < 192 and 0 <= self.initial <= 240 and 1 <= self.length <= 4):
            raise ValueError(self)

    @property
    def capacity(self):
        return 1 + self.shape // 64

    @property
    def first(self):
        return bool(self.shape & 1)

    @property
    def observe_size(self):
        return bool(self.shape & 2)

    def spec(self):
        cells, operations, out = [], [], self.initial
        for i in range(self.length):
            push = bool((self.shape >> (2+i)) & 1)
            if push:
                value = self.initial + i + 1
                ok = len(cells) < self.capacity
                if ok:
                    cells.append(value)
            else:
                value = None
                ok = bool(cells)
                if ok:
                    out = cells.pop(0)
            operations.append(dict(push=value, accepted=ok, out=out, post=cells.copy()))
        result = len(cells) if self.observe_size else out
        return dict(domain="capacity 1 to 3, distinct array and output cell",
                    capacity=self.capacity, inputs=[self.initial], out_first=self.first,
                    operations=operations, observe_size=self.observe_size, allowed=[result])

    def checks(self):
        for i, op in enumerate(self.spec()["operations"], 1):
            accepted, value = op["accepted"], op["push"]
            if value is None:
                expr = f"q.try_pop(out) || out != {op['out']}"
                action = f".pop (some {op['out']})"
            else:
                expr = f"q.try_push({value})"
                action = f".push {value}"
            guard = f"  if ({'!' if accepted else ''}{expr}) return "
            lean = f"⟨{action}, {str(accepted).lower()}, {6+i}, {len(guard)+1}, {i}⟩"
            yield guard + f"{i};", lean

    def source(self):
        output = f"  int out = {self.initial};"
        queue = f"  IntQueue q(data, {self.capacity});"
        declarations = [output, queue] if self.first else [queue, output]
        result = "q.size()" if self.observe_size else "out"
        return '\n'.join([
            f'#include "{HEADER}"', '', 'int main() {',
            f'  int data[{self.capacity}] = {{}};', *declarations,
            *(cpp for cpp, _ in self.checks()), f"  return {result};", "}", ""])

    def open_client(self, program):
        answer, = self.spec()["allowed"]
        checks = ",\n   ".join(lean for _, lean in self.checks())
        result = f".{'size' if self.observe_size else 'out'} {7+self.length}"
        return f"""import Theseus.Library.Queue.ClientStart
{program}
namespace Campaign
open Theseus Theseus.Logic Theseus.Library.Queue Theseus.Library.Queue.Client

def source := file "case.cpp" {str(self.first).lower()}
def tests : List Test :=
  [{checks}]

def result : Return := {result}

theorem admissible : valid {self.capacity} result {answer} tests [] {self.initial} = true :=
  by decide

theorem inhabited : ∃ n answer, valid n result answer tests [] {self.initial} = true :=
  ⟨_, _, admissible⟩

theorem entry : Entry program source {self.capacity} {self.initial} tests result := rfl

theorem caller {{V : View}} (spec : Spec program V) :
    VerifiedMain program (· = {answer}) (fun _ => False) :=
  verify spec entry ⟨by decide,by decide,by decide⟩ (by decide) (by decide)
    (by unfold Fits; decide) (by decide) admissible

end Campaign
"""

    def proof(self):
        answer, = self.spec()["allowed"]
        return f"""
open Theseus.Library.Queue

theorem header : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem implementation : Spec program concrete :=
  Theseus.Library.Queue.implementation header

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
  initial_sound (fuel := 1000) (normal_eq (by decide +kernel))

#print axioms caller
#print axioms implementation
#print axioms verified
"""

    def controls(self):
        answer, = self.spec()["allowed"]
        return {"wrong_fifo_result": f"""
theorem reject_wrong_fifo_result :
    ¬ VerifiedMain program (· = {answer+1}) (fun _ => False) := by
  intro wrong
  have h := Outcome.normal.inj (wrong.only witness)
  omega
""", "changed_receiver": f"""
theorem reject_changed_receiver :
    ¬ Theseus.Library.Queue.Client.Entry program {{source with queue := "other"}}
      {self.capacity} {self.initial} tests result := by
  intro h
  have eq := entry
  unfold Theseus.Library.Queue.Client.Entry at eq h
  rw [eq] at h
  simp [Theseus.Library.Queue.Client.Layout.declarations,
    Theseus.Library.Queue.Client.Layout.construct, source, Theseus.Library.Queue.Client.file] at h
"""}
