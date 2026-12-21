import Theseus.Framework.ProtocolSafety

/-! A counterexample to dropping the main thread's frame at release.
    Both directions use the same initial script, method, observation,
    target pool and exact debit. The scheduler reaches the cut by starting
    both workers, letting one call and locking through to its first commit. -/
noncomputable section
namespace ProtocolCheck.Frame
open Theseus Framework Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {rate : O → Nat} {Q : Log O A → Int → Prop}

/-- Project an instruction segment to one path ending at its live
    boundary. The segment itself continues to cover all choices. -/
theorem follow {s : State} {vs : Stack} {m : Memory} (P : State → Prop)
    (step : ∀ i k args u b, P (.live (i :: k) args u) →
      Step p .all (.live (i :: k) args u) b → P b)
    (path : To p s (.live [] vs m)) (start : P s) : P (.live [] vs m) := by
  unfold To at path
  generalize w : ([] : Word) = events at path
  generalize e : State.live [] vs m = finish at path ⊢
  induction path with
  | refl => exact start
  | @next k args u _ goal _ _ tail ih =>
    cases k with
    | nil =>
      obtain ⟨_,last⟩ := List.append_eq_nil_iff.mp w.symm
      subst goal
      exact (finish_excluded (last ▸ tail _ .finish)).elim
    | cons i k =>
      obtain ⟨b,move⟩ := live_progress p (i :: k) args u
      have last := (List.append_eq_nil_iff.mp w.symm).2
      exact ih b move (step i k args u b start move) last.symm e

structure First (c : Library.Concurrent.Source O A) (d : Model O A X) (rate : O → Nat) where
  t : Bool
  op : O
  tail : List O
  head : c.scripts t = op :: tail
  answer : A
  saved : Int
  next : X
  slots : Nat
  effect : d.apply t op (c.workers t).last d.start = ((answer,saved),next)
  price : rate op = slots

namespace First
variable (f : First c d rate)

def waiting := update c.workers f.t ((c.workers f.t).invoke f.op)
def replied := update f.waiting f.t ((f.waiting f.t).save f.answer f.saved)
def call : Log O A := [.call f.t 0 (c.initialOut f.t) f.op]
def history := f.call ++ [.commit f.t (f.waiting f.t).seq f.answer]

theorem pc : (f.waiting f.t).pc = .wait f.op := by rw [waiting,update_self]; rfl

theorem peer : (f.waiting (!f.t)).last = (c.workers (!f.t)).last := by
  rw [waiting,update_other _ _ (by cases f.t <;> decide)]

theorem running (entry : initial p = c.main) {m out : Memory} {v : Value}
    (setup : To p c.setup (.live [] [] m))
    (run : To p (c.enter f.t f.op m) (.live [] [v] out))
    (read : c.observe f.t f.op v out = some (f.answer,f.saved)) :
    ∃ s, Path p c (.boot (initial p)) (.running s) ∧ s.current = .live [] [] out ∧
      s.owner = none ∧ s.workers = f.replied ∧ s.log = f.history := by
  let base := Machine.boot (O := O) (A := A) (initial p)
  have boot : Path p c base (.setup c.setup) := by
    unfold base
    rw [entry]
    exact Path.refl.snoc (.boot .block)
  have built := follow (fun a => Path p c base (.setup a))
    (fun _ _ _ _ _ prev h => prev.snoc (.prepare h)) setup boot
  let start := (((Pool.initial c m).start false .left).start true .both)
  have ready : Path p c base (.running start) :=
    ((built.snoc .ready).snoc (.running (.start .left))).snoc (.running (.start .right))
  have call : Path p c base (.running (start.call f.t f.op)) :=
    ready.snoc (.running (.call (os := f.tail) rfl rfl f.head))
  let Held := fun u => ∃ s, Path p c base (.running s) ∧ s.current = u ∧
    s.owner = some f.t ∧ s.workers = f.waiting ∧ s.log = f.call
  have lock : Held (c.enter f.t f.op m) :=
    ⟨_,call.snoc (.running (.lock (op := f.op) rfl f.pc rfl rfl)),rfl,rfl,rfl,rfl⟩
  have keep : ∀ i k args u b, Held (.live (i :: k) args u) →
      Step p .all (.live (i :: k) args u) b → Held b := by
    rintro i k args u b ⟨s,path,cur,owner,workers,log⟩ move
    exact ⟨_,path.snoc (.running (.instruction owner cur (cur.symm ▸ move))),rfl,owner,workers,log⟩
  obtain ⟨s,path,cur,owner,workers,log⟩ := follow Held keep run lock
  have wait : (s.workers f.t).pc = .wait f.op := workers.symm ▸ f.pc
  exact ⟨_,path.snoc (.running (.unlock owner wait cur read)),rfl,rfl,
    by simp only [Pool.release,workers,replied],by simp only [Pool.release,log,workers,history]⟩

/-- The authorization being challenged may inspect the actual
    post-operation state, its observation and its reachable history. -/
structure Receipt (f : First c d rate) (p : Program) (m : Memory) (v : Value) (out : Memory) : Prop where
  setup : To p c.setup (.live [] [] m)
  method : To p (c.enter f.t f.op m) (.live [] [v] out)
  observed : c.observe f.t f.op v out = some (f.answer,f.saved)
  size : out.blocks.size = m.blocks.size + f.slots
  room : d.room (remaining f.replied) out
  ledger : Protocol.Ledger c d f.replied f.history f.next
  paid : Protocol.bill c d rate f.history = f.slots
  reached : ∃ s, Path p c (.boot (initial p)) (.running s) ∧ s.current = .live [] [] out ∧
    s.owner = none ∧ s.workers = f.replied ∧ s.log = f.history

def held (r : Resources X) (γ : GName) (out : Memory) :=
  iprop(heap γ out ∗ r.shared γ f.next out ∗ r.localOwn γ f.t f.saved ∗
    r.localOwn γ (!f.t) (c.workers (!f.t)).last)

def Rebuild (p : Program) (r : Resources X) (kept : GName → Assertion) : Prop :=
  ∀ γ m v out, f.Receipt p m v out →
    iprop(f.held r γ out ∗ kept γ ⊢ |==> r.both γ f.next f.replied out)

theorem prepare (plan : Protocol.Plan p c d r Q rate) (γ : GName) :
    world γ {} ⊢ |==> ∃ m v out, ⌜f.Receipt p m v out⌝ ∗ f.held r γ out ∗ r.frame γ := by
  have start : Trace c d f.waiting f.call d.start := Trace.empty.call
    (t := f.t) (op := f.op) (os := f.tail) rfl f.head
  have commit := f.effect
  have effect : d.apply f.t f.op (f.waiting f.t).last d.start = ((f.answer,f.saved),f.next) := by
    rw [waiting,update_self]
    exact commit
  have past := Protocol.issue (start.commit f.pc effect)
  have paid : Protocol.bill c d rate f.history = f.slots := by
    rw [history,Protocol.bill_commit start f.pc]
    change 0 + rate f.op = _
    rw [Nat.zero_add,f.price]
  have eligible := plan.verified.eligible f.t f.op (f.head ▸ List.mem_cons_self)
  iintro W
  imod plan.verified.init γ $$ W with ⟨%m,%pre,H⟩
  have room := pre.2
  have same : remaining f.waiting = remaining c.workers :=
    remaining_call (ws := c.workers) (t := f.t) (op := f.op) (os := f.tail) rfl f.head
  rw [← same,remaining_wait f.pc f.answer f.saved] at room
  have run := plan.exact γ m d.start f.t f.op (c.workers f.t).last eligible room.enter
  rw [commit] at run
  ihave ⟨W,S,L,U,F⟩ := Resources.split f.t $$ H
  imod run $$ [$W $S $L] with ⟨%v,%out,%facts,W,S,L⟩
  imodintro
  iexists m,v,out
  unfold held
  iframe
  ipureintro
  obtain ⟨method,read,cost⟩ := facts
  exact ⟨pre.1,method,read,cost.trans (congrArg (m.blocks.size + ·) f.price),
    room.charge (by rw [cost]; exact Nat.add_le_add_left (plan.reserve _ eligible) _),
    past,paid,f.running plan.verified.entry pre.1 method read⟩

theorem rebuild : f.Rebuild p r r.frame := by
  intro γ m v out _
  unfold held replied
  rw [← f.peer]
  iintro ⟨⟨W,S,L,U⟩,F⟩
  imodintro
  iapply Resources.combine (ws := f.waiting) (t := f.t) (a := f.answer) (z := f.saved)
    $$ [$W $S $L $U $F]

theorem complete (plan : Protocol.Plan p c d r Q rate) (γ : GName) (F : Assertion) :
    world γ {} ∗ F ⊢ |==> ∃ m v out,
      ⌜f.Receipt p m v out⌝ ∗ r.both γ f.next f.replied out ∗ F := by
  iintro ⟨W,F⟩
  imod f.prepare plan γ $$ W with ⟨%m,%v,%out,%stamp,H⟩
  imod f.rebuild (r := r) γ m v out stamp $$ H with R
  imodintro
  iexists m,v,out
  iframe R F
  ipureintro
  exact stamp

/-- Even a basic update cannot manufacture the missing ticket. Hold that
    ticket outside the proposed update and extract a second one from the
    proposed result, contradicting separation in an allocated world. -/
theorem reject (plan : Protocol.Plan p c d r Q rate) {kept lost : GName → Assertion}
    (split : ∀ γ, iprop(r.frame γ ⊢ kept γ ∗ lost γ))
    (exclusive : ∀ γ, iprop(r.frame γ ∗ lost γ ⊢ False)) :
    ¬ f.Rebuild p r kept := by
  intro rebuild
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜False⌝) from ?_).trans bupd_elim
  imod Logic.allocate {} with ⟨%γ,W⟩
  imod f.prepare plan γ $$ W with ⟨%m,%v,%out,%stamp,H,R⟩
  ihave ⟨B,L⟩ := split γ $$ R
  imod rebuild γ m v out stamp $$ [$H $B] with full
  ihave ⟨-,-,-,-,F⟩ := Resources.split f.t $$ full
  imodintro
  ihave %bad := exclusive γ $$ [$F $L]
  contradiction

end First
end ProtocolCheck.Frame
