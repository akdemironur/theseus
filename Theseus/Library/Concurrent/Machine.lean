import Theseus.Semantics
import Theseus.Library.Concurrent.Race

/-! Operational semantics for two finite, straight-line workers sharing
one scoped mutex. Only the owner may run ordinary memory instructions.
A competing worker may enter its wrapper and wait or return a saved
result at any instruction boundary. Main can also start or join a worker.
An empty instruction continuation marks a scheduler boundary. -/
namespace Theseus.Library.Concurrent

inductive Round where
  | init | left | both | right | done
  deriving DecidableEq, Repr

def Round.stage : Round → Bool → Race.Stage
  | .init, _ => .pending
  | .left, false => .active
  | .left, true => .pending
  | .both, _ => .active
  | .right, true => .active
  | .right, false => .joined
  | .done, _ => .joined

inductive Round.Start : Round → Bool → Round → Prop
  | left : Start .init false .left
  | right : Start .left true .both

inductive Round.Join : Round → Bool → Round → Prop
  | left : Join .both false .right
  | right : Join .right true .done

/-- A wrapper holds its arguments until acquisition and its result until
return. The next operation cannot start in either of these states. -/
inductive PC (O A : Type) where
  | idle
  | wait (op : O)
  | reply (answer : A)

structure Worker (O A : Type) where
  todo : List O
  seq : Nat
  last : Int
  pc : PC O A

inductive Event (O A : Type) where
  | call (tid : Bool) (seq : Nat) (old : Int) (op : O)
  | commit (tid : Bool) (seq : Nat) (answer : A)
  | ret (tid : Bool) (seq : Nat) (answer : A)

abbrev Workers (O A : Type) := Bool → Worker O A
abbrev Log (O A : Type) := List (Event O A)

/-- The entry code and the observation of a concrete result are supplied
by the checked wrapper syntax. There is no abstract state in this machine. -/
structure Interface (O A : Type) where
  enter : Bool → O → Memory → State
  observe : Bool → O → Value → Memory → Option (A × Int)

structure Source (O A : Type) extends Interface O A where
  pre : List Stmt
  sync : List Stmt
  post : List Stmt
  scripts : Bool → List O
  initialOut : Bool → Int

structure Pool (O A : Type) where
  round : Round
  workers : Workers O A
  owner : Option Bool
  current : State
  log : Log O A
  events : List Race.Event

variable {O A : Type}

def Worker.invoke (w : Worker O A) (op : O) : Worker O A :=
  {w with todo := w.todo.tail, pc := .wait op}

def Worker.save (w : Worker O A) (a : A) (x : Int) : Worker O A :=
  {w with last := x, pc := .reply a}

def Worker.resume (w : Worker O A) : Worker O A :=
  {w with seq := w.seq+1, pc := .idle}

def Worker.complete (w : Worker O A) := w.pc = .idle ∧ w.todo = []

def update (ws : Workers O A) (t : Bool) (w : Worker O A) : Workers O A :=
  fun u => if u = t then w else ws u

@[simp] theorem update_self {t : Bool} (ws : Workers O A) (w : Worker O A) :
    update ws t w t = w := by simp [update]

@[simp] theorem update_other {t : Bool} (ws : Workers O A) (w : Worker O A) {u : Bool} (ne : u ≠ t) :
    update ws t w u = ws u := by simp [update,ne]

def Source.workers (c : Source O A) : Workers O A :=
  fun t => ⟨c.scripts t,0,c.initialOut t,.idle⟩

namespace Pool

def control (s : Pool O A) : Race.Control := ⟨s.round.stage,s.owner⟩

def initial (c : Source O A) (m : Memory) : Pool O A :=
  ⟨.init,c.workers,none,.live [] [] m,[],[.before]⟩

def start (s : Pool O A) (t : Bool) (r : Round) : Pool O A :=
  {s with round := r, events := s.events ++ [.start t]}

def call (s : Pool O A) (t : Bool) (op : O) : Pool O A :=
  let w := s.workers t
  {s with
    workers := update s.workers t (w.invoke op),
    log := s.log ++ [.call t w.seq w.last op]}

def acquire (s : Pool O A) (t : Bool) (b : State) : Pool O A :=
  {s with owner := some t, current := b, events := s.events ++ [.lock t]}

def access (s : Pool O A) (t : Bool) (b : State) : Pool O A :=
  {s with current := b, events := s.events ++ [.access t]}

def release (s : Pool O A) (t : Bool) (m : Memory) (a : A) (x : Int) : Pool O A :=
  let w := s.workers t
  {s with
    workers := update s.workers t (w.save a x), owner := none, current := .live [] [] m,
    log := s.log ++ [.commit t w.seq a], events := s.events ++ [.unlock t]}

def ret (s : Pool O A) (t : Bool) (a : A) : Pool O A :=
  let w := s.workers t
  {s with
    workers := update s.workers t w.resume, log := s.log ++ [.ret t w.seq a]}

def join (s : Pool O A) (t : Bool) (r : Round) : Pool O A :=
  {s with round := r, events := s.events ++ [.join t]}

def blocked (s : Pool O A) (t : Bool) : Prop :=
  s.round.stage t = .active ∧ (∃ op, (s.workers t).pc = .wait op) ∧ s.owner = some (!t)

end Pool

inductive Tick (p : Program) (c : Interface O A) (s : Pool O A) : Pool O A → Prop
  | start {t r} : s.round.Start t r → Tick p c s (s.start t r)
  | call {t op os} : s.round.stage t = .active → (s.workers t).pc = .idle →
      (s.workers t).todo = op :: os → Tick p c s (s.call t op)
  | lock {t op m} : s.round.stage t = .active → (s.workers t).pc = .wait op →
      s.owner = none → s.current = .live [] [] m → Tick p c s (s.acquire t (c.enter t op m))
  | instruction {t i k vs m b} : s.owner = some t → s.current = .live (i :: k) vs m →
      Step p .all s.current b → Tick p c s (s.access t b)
  | unlock {t op v m a x} : s.owner = some t → (s.workers t).pc = .wait op →
      s.current = .live [] [v] m → c.observe t op v m = some (a,x) →
      Tick p c s (s.release t m a x)
  | ret {t a} : s.round.stage t = .active → (s.workers t).pc = .reply a →
      Tick p c s (s.ret t a)
  | join {t r} : s.round.Join t r → (s.workers t).complete → s.owner ≠ some t →
      Tick p c s (s.join t r)

/-- Main's scope surrounds the pool. The caller's suspended continuation
is stored by the control state, outside the active instruction stack. -/
inductive Machine (O A : Type) where
  | boot (entry : State)
  | setup (current : State)
  | running (s : Pool O A)
  | finish (h : Log O A) (events : List Race.Event) (current : State)

namespace Source
variable (c : Source O A)

def code (ss : List Stmt) := ss.map Instr.exec ++ [.leave,.endCall "main" .int]
def main := State.live [.exec (.block (c.pre ++ c.sync ++ c.post)),.endCall "main" .int] [] {}
def setup := State.live (c.pre.map Instr.exec) [] ({} : Memory).enter
def finish (m : Memory) := State.live (code c.post) [] m

end Source

inductive Advance (p : Program) (c : Source O A) : Machine O A → Machine O A → Prop
  | boot : Step p .all c.main
      (.live (Source.code (c.pre ++ c.sync ++ c.post)) [] ({} : Memory).enter) →
      Advance p c (.boot c.main) (.setup c.setup)
  | prepare {i k vs m b} : Step p .all (.live (i :: k) vs m) b →
      Advance p c (.setup (.live (i :: k) vs m)) (.setup b)
  | ready {m} : Advance p c (.setup (.live [] [] m)) (.running (.initial c m))
  | running {s s'} : Tick p c.toInterface s s' → Advance p c (.running s) (.running s')
  | joined {s m} : s.round = .done → s.owner = none → s.current = .live [] [] m →
      Advance p c (.running s) (.finish s.log (s.events ++ [.after]) (c.finish m))
  | finish {h es u b} : Step p .all u b → Advance p c (.finish h es u) (.finish h es b)

inductive Path (p : Program) (c : Source O A) : Machine O A → Machine O A → Prop
  | refl : Path p c s s
  | snoc : Path p c a b → Advance p c b d → Path p c a d

end Theseus.Library.Concurrent
