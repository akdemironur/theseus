"""Vary both compiled worker scripts and the capacity of their shared FIFO."""
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
import shutil


HEADER = "examples/library/queue.hpp"
RUNTIME = "examples/library/parallel_runtime.cpp"
SYMBOLS = ("_Z10lock_mutexv", "_Z12unlock_mutexv",
           "_Z11start_firstR8IntQueueRi", "_Z12start_secondR8IntQueueRi",
           "_Z10join_firstv", "_Z11join_secondv")
EXTERNAL = tuple(x for symbol in SYMBOLS for x in ("--external", symbol))


def script(index):
    if not 0 <= index < 84:
        raise ValueError(index)
    length, base = (1, 0) if index < 4 else (2, 4) if index < 20 else (3, 20)
    return [((index - base) // 4**i) % 4 for i in range(length)]


def orders(left, right):
    for slots in combinations(range(left + right), left):
        yield [int(i not in slots) for i in range(left + right)]


def run(scripts, capacity, order):
    # Leave both workers waiting. The order picks a critical section and
    # its reply together. Each later invocation occurs at its own turn.
    q, pc, out = [], [0, 0], [123, 123]
    events, picks, visible = [], [0, 1], []
    ops = [s.copy() for s in scripts]
    states = []

    def call(t):
        arg = ops[t][0]
        events.append(("call", t, pc[t], arg, out[t]))
        visible.append(f"c{t}")

    call(0)
    call(1)
    for t in order:
        if pc[t]:
            call(t)
        picks.extend([t] * (4 if pc[t] else 3))
        arg = ops[t].pop(0)
        if arg:
            success = len(q) < capacity
            if success:
                q.append(arg)
        else:
            success = bool(q)
            if success:
                out[t] = q.pop(0)
        states.append(q.copy())
        for kind in ("commit", "ret"):
            events.append((kind, t, pc[t], arg, out[t], success))
        visible.append(f"r{t}:{int(success)}:{out[t]}")
        pc[t] += 1
    if any(ops) or len(picks) != 4 * len(order):
        raise ValueError("incomplete serialization")
    return dict(order=order, states=states, events=events, picks=picks, size=len(q),
                visible=" ".join(visible + [f"s:{len(q)}"]))


def tiny(scripts, capacity):
    # Each legal two-operation serialization allows exactly the visible
    # endpoint orders respecting its return-before-call constraints.
    for order in ([0, 1], [1, 0]):
        sample = run(scripts, capacity, order)
        replies = {int(r[1]): r for r in sample["visible"].split() if r.startswith("r")}
        for left in combinations(range(4), 2):
            events = ["c1", replies[1]]
            events.insert(left[0], "c0")
            events.insert(left[1], replies[0])
            if events.index(replies[order[1]]) > events.index(f"c{order[0]}"):
                yield " ".join(events + [f"s:{sample['size']}"])


def diversity(samples):
    if {c.capacity for c in samples} != {1, 2, 3}:
        raise ValueError("missing capacity")
    for t in (0, 1):
        words = [c.scripts[t] for c in samples]
        if {len(s) for s in words} != {1, 2, 3} or {x for s in words for x in s} != set(range(4)):
            raise ValueError(f"missing worker length or operation {t}")
    if not any(len(c.spec()["allowed"]) > 1 for c in samples):
        raise ValueError("missing competing order witnesses")


@dataclass(frozen=True)
class Fifo:
    left: int
    right: int
    capacity: int

    @property
    def scripts(self):
        return [script(self.left), script(self.right)]

    def spec(self):
        if not 1 <= self.capacity <= 3:
            raise ValueError(self)
        scripts = self.scripts
        first = {}
        for order in orders(*map(len, scripts)):
            sample = run(scripts, self.capacity, order)
            first.setdefault(sample["size"], sample)
        return dict(capacity=self.capacity, inputs=scripts, allowed=sorted(first),
                    schedules=[first[z] for z in sorted(first)])

    def source(self):
        template = Path(__file__).resolve().parents[1] / "examples/library/parallel.cpp"
        lines = template.read_text().splitlines()

        def calls(s):
            return [f"  put(q, {x});" if x else "  take(q, out);" for x in s]

        lines[26:28] = calls(self.scripts[1])
        lines[21:23] = calls(self.scripts[0])
        lines[0] = f'#include "{HEADER}"'
        text = "\n".join([*lines, ""])
        return text.replace("data[1]", f"data[{self.capacity}]").replace(
            "q(data, 1)", f"q(data, {self.capacity})")

    def execute(self, folder, root, binary, checked, record):
        # Native observations use the actual imported file plus the six
        # reviewed implementations of the external synchronization calls.
        runtime = folder / RUNTIME
        shutil.copy2(root / RUNTIME, runtime)
        record["runtime_sha256"] = sha256(runtime.read_bytes()).hexdigest()
        native = list(map(int, checked(binary, "native", "case.cpp", "-pthread", RUNTIME,
                                       cwd=folder).splitlines()))
        record["native"] = native
        if len(native) != 4 or not set(native) <= set(record["spec"]["allowed"]):
            raise ValueError(f"native exit mismatch {native}")
        runner = os.environ.get("THESEUS_FIFO", root / "fuzz/fifo-runner")
        args = [str(self.capacity), *("".join(map(str, s)) for s in self.scripts)]
        record["fixed"] = []
        for schedule in record["spec"]["schedules"]:
            line = checked(runner, *args, "".join(map(str, schedule["picks"])))
            record["fixed"].append(line)
            if line != schedule["visible"] + "\n":
                raise ValueError(f"scheduled history mismatch {line!r} vs {schedule}")
        if all(len(s) == 1 for s in self.scripts):
            lines = checked(runner, *args, "all").splitlines()
            record["exhaustive"] = lines
            if lines[:1] != ["complete"] or sorted(lines[1:]) != sorted(set(tiny(self.scripts, self.capacity))):
                raise ValueError(f"small history set mismatch {lines}")

    def open_client(self, program):
        def commands(s):
            return "[" + ", ".join(f".push {x}" if x else ".pop" for x in s) + "]"

        return f"""import Theseus.Library.Concurrent.FifoEntry
import Theseus.Library.Concurrent.FifoClient
{program}
namespace Campaign
open Theseus Theseus.Library Theseus.Library.Concurrent

def ops (t : Bool) : List FIFO.Op :=
  if t then {commands(self.scripts[1])} else {commands(self.scripts[0])}

def cfg := FIFO.config "case.cpp" {self.capacity} ops

theorem entry : FIFO.Entry program cfg ops := by
  constructor
  · rfl
  · rfl
  · constructor <;> rfl
  · intro pop; cases pop <;> rfl
  · intro t; cases t <;> rfl
  · intro t; cases t <;> rfl
  · intro t; cases t <;> rfl
  · decide
  · decide
  · rfl
  · rfl

theorem admissible : ∀ t op, op ∈ ops t → FIFO.valid op := by
  intro t
  cases t <;> simp [ops,FIFO.valid,Logic.Fits]

theorem inhabited : ∀ t, (ops t).length > 0 := by intro t; cases t <;> decide

theorem room : cfg.cost + 2 * remaining (FIFO.source cfg ops).workers + 1 ≤ 2^31 := by decide

theorem caller {{V : Queue.View}} (spec : Queue.CertifiedSpec program V) :
    Verified program (FIFO.source cfg ops) (FIFO.model cfg.n) (FIFO.resources cfg V)
      (FIFO.Result cfg.n) :=
  FIFO.verify entry (FIFO.config_valid (by decide) (by decide)) admissible room spec

end Campaign
"""

    @staticmethod
    def log(sample):
        steps = []
        for action, tid, seq, arg, out, *success in sample["events"]:
            head = f".{action} {str(bool(tid)).lower()} {seq}"
            if action == "call":
                head += f" {out}"
                payload = f".push {arg}" if arg else ".pop"
            else:
                ok = str(success[0]).lower()
                payload = f".pushed {ok}" if arg else f".popped {ok} {out}"
            steps.append(f"{head} ({payload})")
        return "[" + ", ".join(steps) + "]"

    def proof(self):
        witnesses = []
        for i, sample in enumerate(self.spec()["schedules"]):
            picks = "[" + ",".join(str(bool(t)).lower() for t in sample["picks"]) + "]"
            name = "witness" + (str(i + 1) if i else "")
            witnesses.append(f"""
theorem {name} : Actual {self.log(sample)} {sample["size"]} :=
  reaches (picks := {picks}) (by decide +kernel)
""")
        return """import FifoOpen
import Theseus.Library.Concurrent.Adequacy
import Theseus.Library.Concurrent.FifoCleanup
import Theseus.Library.Concurrent.FifoExtract
import Theseus.Library.Concurrent.ScheduleWorkers
import Theseus.Library.Queue.Implementation

namespace Campaign
open Theseus Theseus.Library Theseus.Library.Concurrent

theorem header : Header.Linked Queue.library program := by
  constructor <;> first | rfl | decide

theorem implementation : Queue.CertifiedSpec program Queue.concrete :=
  Queue.certified header

theorem verified :
    Verified program (FIFO.source cfg ops) (FIFO.model cfg.n) (FIFO.resources cfg Queue.concrete)
      (FIFO.Result cfg.n) := caller implementation

theorem safe {b} (path : Path program (FIFO.source cfg ops) (.boot (initial program)) b) :
    Safe program (FIFO.source cfg ops) (FIFO.model cfg.n) (FIFO.Result cfg.n) b ∧
      ¬Race.DataRace b.events :=
  verified.adequacy path

theorem linearized {b}
    (path : Path program (FIFO.source cfg ops) (.boot (initial program)) b) :
    FIFO.Refines cfg.n b.log :=
  FIFO.refinement verified path

theorem finished {h es u}
    (path : Path program (FIFO.source cfg ops) (.boot (initial program)) (.finish h es u)) :
    (∀ t, FIFO.extract program t = some (h.filterMap (FIFO.callFor t))) ∧
    (∀ t, h.filterMap (FIFO.callFor t) = ops t) ∧
    ∀ i op, History.Event.call i op ∈ FIFO.project h →
      ∃ a, History.Event.ret i a ∈ FIFO.project h :=
  ⟨entry.afterJoins verified path,FIFO.completed verified path⟩

theorem cleaned {h es o}
    (path : Path program (FIFO.source cfg ops) (.boot (initial program))
      (.finish h es (.final o))) :
    ∃ m z, Setup.Clean m ∧ FIFO.Result cfg.n h z ∧ o = .normal z ∧
      Path program (FIFO.source cfg ops) (.boot (initial program))
        (.finish h es (.live Setup.last [.num z] m)) ∧
      Reaches program .all (.live Setup.last [.num z] m) (.final o) :=
  FIFO.teardown implementation verified path

theorem observed {h es z}
    (path : Path program (FIFO.source cfg ops) (.boot (initial program))
      (.finish h es (.final (.normal z)))) :
    ∃ xs l d q, z = xs.length ∧ History.Legal cfg.n [] l xs ∧
      History.Explains (FIFO.project h) l ∧ History.Conserved cfg.n l xs d q :=
  (verified.outcome path).explained

def checked : Scheduler.Check FIFO.Op FIFO.Answer
  | .push _, old, .pushed _, z => old == z
  | .pop, _, .popped _ x, z => x == z
  | _, _, _, _ => false

deriving instance DecidableEq for Event

def fixed (picks : List Bool) : Option (Scheduler.Result program (FIFO.source cfg ops)) := do
  let [r] ← Scheduler.run program (FIFO.source cfg ops) .fixed checked 1024 (picks.map some) | none
  return r

def sample (picks : List Bool) := (fixed picks).map fun r => (r.log,r.exit)

def Actual (expected : Log FIFO.Op FIFO.Answer) (z : Int) :=
  ∃ es, Path program (FIFO.source cfg ops) (.boot (initial program))
    (.finish expected es (.final (.normal z)))

theorem reaches {picks : List Bool} {expected : Log FIFO.Op FIFO.Answer} {z : Int}
    (eq : sample picks = some (expected,z)) : Actual expected z := by
  unfold Actual
  rw [entry.main]
  obtain ⟨r,_,result⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj result
  exact ⟨r.events,r.path⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
""" + "".join(witnesses) + """
#print axioms caller
#print axioms implementation
#print axioms verified
#print axioms safe
#print axioms linearized
#print axioms finished
#print axioms cleaned
#print axioms observed
#print axioms witness
end Campaign
"""

    def audit(self, controls):
        text = """
namespace Campaign
open Theseus.Library Theseus.Library.Concurrent
#check admissible
#check inhabited
#check linearized
#check finished
#check cleaned
#check observed
"""
        text += f"example : cfg.n = {self.capacity} := rfl\n"
        for tid, script in zip(("false", "true"), self.scripts):
            commands = ", ".join(f".push {x}" if x else ".pop" for x in script)
            text += f"example : ops {tid} = [{commands}] := rfl\n"
        for i, sample in enumerate(self.spec()["schedules"]):
            name = "witness" + (str(i + 1) if i else "")
            text += f'example : Actual {self.log(sample)} {sample["size"]} := {name}\n'
            text += f'#print axioms {name}\n'
        text += "".join(controls.values())
        text += "\nend Campaign\n"
        return text

    def controls(self):
        first = self.spec()["schedules"][0]["size"]
        return {"wrong_size": f"""
theorem wrong_size : ¬ (∀ h es z, Path program (FIFO.source cfg ops) (.boot (initial program))
    (.finish h es (.final (.normal z))) → z ≠ {first}) := by
  intro wrong
  obtain ⟨es,path⟩ := witness
  exact wrong _ _ _ path rfl

#print axioms wrong_size
""", "aliased_output": """
theorem aliased_output :
    ¬ FIFO.Entry program {cfg with other := "d19"} ops := by
  intro bad
  have eq := Option.some.inj (bad.declaration.symm.trans entry.declaration)
  have bound := congrArg (fun f => match f.body with
    | .block ss => ss[3]?
    | _ => none) eq
  simp [FIFO.mainFn,FIFO.source,Setup.Config.decls,Logic.Indexed.Automatic.Site.localInt,
    cfg,FIFO.config] at bound

#print axioms aliased_output
"""}
