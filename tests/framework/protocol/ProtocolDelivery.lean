import ProtocolFrame

/-! Construct a machine path with a specified public history. Start both
    workers and defer joins. At each event boundary the mutex is free.
    A commit expands into a lock, the actual method and its unlock. -/
noncomputable section
namespace ProtocolCheck
open Theseus Framework Library.Concurrent Logic Logic.Indexed Iris Iris.BI
open Theseus.Framework.Protocol
local bi (IProp CppGF)

section
variable {p : Program} {s u v : State} {o : Outcome} {es : List Race.Event}

/-- Every live instruction has a successor. Choose one at each step of a
    finite all-choice segment, retaining the original endpoint. -/
theorem choosePath {w : Logic.Word} (cut : Logic.Segment p s v w) :
    Reaches p .all s v := by
  induction cut with
  | refl => exact .refl
  | @next k vs m _ _ _ _ _ ih =>
    obtain ⟨t,step⟩ := live_progress p k vs m
    exact .cons step (ih t step)

/-- Any execution prefix leaves a proof of the remaining silent segment.
    The terminal state has no outgoing transitions. -/
theorem residual (cut : To p s (.final o)) (run : Reaches p .all s u) :
    To p u (.final o) := by
  induction run with
  | refl => exact cut
  | cons step _ ih =>
    apply ih
    unfold To at cut
    generalize w : ([] : Word) = obs at cut
    cases cut with
    | refl => cases step
    | next _ more =>
      have empty := (List.append_eq_nil_iff.mp w.symm).2
      rw [empty] at more
      exact more _ step
end

namespace Delivery

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {rate : O → Nat} {Q : Log O A → Int → Prop}
    {s u : Boundary O A X} {h : Log O A} {root : Machine O A} {m : Memory}
    {base : Nat} {es : List Race.Event} {γ : GName}

def pool (s : Boundary O A X) (m : Memory) (es : List Race.Event) : Pool O A :=
  ⟨.both,s.workers,none,.live [] [] m,s.log,es⟩

structure Cut (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (rate : O → Nat) (root : Machine O A) (base : Nat) (s : Boundary O A X) (m : Memory) : Prop where
  path : ∃ es, Path p c root (.running (pool s m es))
  room : d.room (remaining s.workers) m
  paid : m.blocks.size = base + bill c d rate s.log

theorem launch (entry : initial p = c.main) (setup : To p c.setup (.live [] [] m))
    (room : d.room (remaining c.workers) m) :
    Cut p c d rate (.boot (initial p)) m.blocks.size (start c d) m := by
  let boot := Machine.boot (O := O) (A := A) (initial p)
  have step : Path p c boot (.setup c.setup) := by
    unfold boot
    rw [entry]
    exact Path.refl.snoc (.boot .block)
  have ready := Frame.follow (fun b => Path p c boot (.setup b))
    (fun _ _ _ _ _ prev h => prev.snoc (.prepare h)) setup step
  exact ⟨⟨[.before,.start false,.start true],
    ((ready.snoc .ready).snoc (.running (.start .left))).snoc (.running (.start .right))⟩,room,rfl⟩

theorem join (path : Path p c root (.running (pool s m es)))
    (done : ∀ t, (s.workers t).complete) :
    Path p c root (.finish s.log (es ++ [.join false] ++ [.join true] ++ [.after]) (c.finish m)) := by
  have first := path.snoc (.running (.join .left (done false) (by simp [pool])))
  have last := first.snoc (.running (.join .right (done true) (by simp [Pool.join,pool])))
  exact last.snoc (.joined rfl rfl rfl)

variable {t : Bool} {op : O} {a : A} {z : Int} {y : X} {out : Memory} {v : Value}

theorem method (path : Path p c root (.running (pool s m es)))
    (pc : (s.workers t).pc = .wait op)
    (run : To p (c.enter t op m) (.live [] [v] out))
    (read : c.observe t op v out = some (a,z)) :
    ∃ events, Path p c root (.running
      ⟨.both,update s.workers t ((s.workers t).save a z),none,.live [] [] out,
        s.log ++ [.commit t (s.workers t).seq a],events⟩) := by
  let Held := fun b => ∃ events, Path p c root (.running ⟨.both,s.workers,some t,b,s.log,events⟩)
  have lock : Held (c.enter t op m) :=
    ⟨es ++ [.lock t],path.snoc (.running (.lock (op:=op) rfl pc rfl rfl))⟩
  have keep : ∀ i k args u b, Held (.live (i :: k) args u) →
      Step p .all (.live (i :: k) args u) b → Held b := by
    rintro i k args u b ⟨events,past⟩ step
    exact ⟨events ++ [.access t],past.snoc (.running (.instruction rfl rfl step))⟩
  obtain ⟨events,endPath⟩ := Frame.follow Held keep run lock
  exact ⟨events ++ [.unlock t],endPath.snoc (.running (.unlock rfl pc rfl read))⟩

theorem localOwn {ws : Workers O A} {w : Worker O A} {x : X}
    (same : w.last = (ws t).last) :
    r.both γ x ws m ⊢ r.both γ x (update ws t w) m := by
  have stable (b : Bool) : (update ws t w b).last = (ws b).last := by
    by_cases eq : b = t
    · subst b; rw [update_self,same]
    · rw [update_other _ _ eq]
  unfold Resources.both
  rw [stable,stable]

def own (r : Resources X) (γ : GName) (s : Boundary O A X) (m : Memory) :=
  r.both γ s.current s.workers m

theorem event {e : Event O A}
    (plan : Plan p c d r Q rate) (tr : Trace c d s.workers s.log s.current)
    (cut : Cut p c d rate root base s m) (allow : Allows d s e) :
    own r γ s m ⊢ |==> ∃ out, ⌜Cut p c d rate root base (advance d s e) out⌝ ∗
      own r γ (advance d s e) out := by
  obtain ⟨⟨es,path⟩,room,paid⟩ := cut
  unfold own
  cases allow with
  | @call t op os pc head =>
    iintro H
    imodintro
    iexists m
    isplitr
    · ipureintro
      refine ⟨⟨es,path.snoc (.running (.call (os:=os) rfl pc head))⟩,?_,?_⟩
      · simp only [advance,remaining_call pc head]
        exact room
      · rw [advance,bill_cons tr]
        exact paid
    simp only [advance]
    iapply localOwn (t:=t) (w:=(s.workers t).invoke op) rfl $$ H
  | @ret t a pc =>
    iintro H
    imodintro
    iexists m
    isplitr
    · ipureintro
      refine ⟨⟨es,path.snoc (.running (.ret rfl pc))⟩,?_,?_⟩
      · simp only [advance,remaining_ret pc]
        exact room
      · rw [advance,bill_cons tr]
        exact paid
    simp only [advance]
    iapply localOwn (t:=t) (w:=(s.workers t).resume) rfl $$ H
  | @commit t op a z y pc effect =>
    have valid := (tr.legal plan.verified.eligible t).2 op pc
    rw [remaining_wait pc a z] at room
    have run := plan.exact γ m s.current t op (s.workers t).last valid room.enter
    rw [effect] at run
    iintro H
    ihave ⟨W,S,L,U,F⟩ := Resources.split t $$ H
    imod run $$ [$W $S $L] with ⟨%v,%out,%facts,W,S,L⟩
    imodintro
    iexists out
    simp only [advance,pc,effect]
    isplitr
    · ipureintro
      obtain ⟨executed,read,cost⟩ := facts
      exact ⟨method path pc executed read,
        room.charge (by rw [cost]; exact Nat.add_le_add_left (plan.reserve _ valid) _),
        by rw [cost,paid,bill_commit tr pc,Nat.add_assoc]⟩
    iapply Resources.combine (ws := s.workers) (t := t) (a := a) (z := z) $$ [$W $S $L $U $F]

/-- A suffix starts with the given physical state, event list and ghost
    resources. In particular its initial memory is not chosen anew. -/
theorem extendCut (plan : Plan p c d r Q rate) (tr : Trace c d s.workers s.log s.current)
    (cut : Cut p c d rate root base s m) (ext : Extension d s h u) :
    own r γ s m ⊢ |==> ∃ out, ⌜Cut p c d rate root base u out⌝ ∗ own r γ u out := by
  induction ext with
  | empty =>
    iintro H
    imodintro
    iexists m
    iframe
    ipureintro
    exact cut
  | snoc pre step ih =>
    iintro H
    imod ih $$ H with ⟨%mid,%reached,R⟩
    iapply event plan (pre.sound tr) reached step $$ R

/-- The starting cut can have outstanding calls, saved replies, or both.
    Its exact usage and concrete memory carry into the suffix. -/
theorem resume (plan : Plan p c d r Q rate) (tr : Trace c d s.workers s.log s.current)
    (room : d.room (remaining s.workers) m)
    (paid : m.blocks.size = base + bill c d rate s.log) (ext : Extension d s h u) :
    own r γ s m ⊢ |==> ∃ out,
      ⌜Cut p c d rate (.running (pool s m es)) base u out⌝ ∗ own r γ u out :=
  extendCut plan tr ⟨⟨es,.refl⟩,room,paid⟩ ext

theorem connect {a b e : Machine O A} (first : Path p c a b) (second : Path p c b e) :
    Path p c a e := by
  induction second with
  | refl => exact first
  | snoc _ last ih => exact ih.snoc last

def Journey (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (rate : O → Nat) (s : Boundary O A X) :=
  ∃ m out es, To p c.setup (.live [] [] m) ∧
    Path p c (.boot (initial p)) (.running (pool (start c d) m es)) ∧
    Cut p c d rate (.running (pool (start c d) m es)) m.blocks.size s out

def Reached (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (rate : O → Nat) (s : Boundary O A X) :=
  ∃ m out, To p c.setup (.live [] [] m) ∧ Cut p c d rate (.boot (initial p)) m.blocks.size s out

theorem realize (plan : Plan p c d r Q rate) (ext : Extension d (start c d) h s) :
    Journey p c d rate s := by
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜Journey p c d rate s⌝) from ?_).trans bupd_elim
  imod Logic.allocate {} with ⟨%name,H⟩
  imod plan.verified.init name $$ H with ⟨%inMem,%ok,R⟩
  have ready := launch (rate:=rate) plan.verified.entry ok.1 ok.2
  obtain ⟨events,path⟩ := ready.path
  have run := resume (γ:=name) (es:=events) plan .empty ready.room ready.paid ext
  simp only [own,start] at run
  imod run $$ R with ⟨%out,%facts,-⟩
  imodintro
  ipureintro
  exact ⟨inMem,out,events,ok.1,path,facts⟩

theorem trace (plan : Plan p c d r Q rate) {ws : Workers O A} {x : X}
    (tr : Trace c d ws h x) : Reached p c d rate (replay c d h) := by
  obtain ⟨entry,out,_,setup,path,⟨⟨events,next⟩,room,paid⟩⟩ := realize plan (agree tr).run
  exact ⟨entry,out,setup,⟨⟨events,connect path next⟩,room,paid⟩⟩

theorem finish_iff (plan : Plan p c d r Q rate) :
    Complete c d h ↔ ∃ events mem,
      Path p c (.boot (initial p)) (.finish h events (c.finish mem)) := by
  constructor
  · rintro ⟨ws,x,tr,done⟩
    obtain ⟨init,out,setup,⟨⟨events,path⟩,_,_⟩⟩ := trace plan tr
    have joined := join path (by rw [(agree tr).workers]; exact done)
    rw [(agree tr).log] at joined
    exact ⟨_,out,joined⟩
  · rintro ⟨_,_,path⟩
    exact (plan.all path).1.1

#print axioms resume
#print axioms trace
#print axioms finish_iff

end Delivery
end ProtocolCheck
