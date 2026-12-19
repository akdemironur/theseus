import Theseus.Framework.Select
import Theseus.Logic.Action
import Theseus.Logic.GuardLocal

/-! Open cleanup rules for the machine's ordered lists of destructor calls.
A successful discharge resumes the pending exit. A destructor escaping by
exception needs a different proof. Every member, receiver, and scope exit
is checked against the current memory, with its actual observation word. -/
namespace Theseus.Framework
open Logic RollbackTrace

/-- The destructor completes for any suspended continuation and value stack.
The event list accounts for explicit entry and any nested observations. -/
def Dispose (p : Program) (name : String) (obj : Value) (m out : Memory) (w : Word) : Prop :=
  ∀ k vs, Segment p (.live (.destroy name obj :: k) vs m) (.live k vs out) w

/-- The stack is captured on entry to cleanup. Do not rescan the original
scope after a destructor has changed the heap. -/
inductive Drain (p : Program) : List (String × Value) → Memory → Memory → Word → Prop where
  | nil : Drain p [] m m []
  | cons : Dispose p d obj m mid u → Drain p xs mid out w →
      Drain p ((d,obj) :: xs) m out (u ++ w)

/-- An arbitrary number of consecutive lexical scopes. Each layer reads
actions from the memory left by the previous one, immediately before exit. -/
inductive Scopes (p : Program) : Nat → Memory → Memory → Word → Prop where
  | nil : Scopes p 0 m m []
  | push : m.actions = xs → Drain p xs m mid u → Scopes p n mid.leave out w →
      Scopes p (n+1) m out (u ++ w)

/-- Normal statement sequences, including an empty user-written destructor. -/
inductive ExecList (p : Program) : List Stmt → Memory → Memory → Prop where
  | nil : ExecList p [] m m
  | cons : Exec p s m mid → ExecList p ss mid out → ExecList p (s::ss) m out

variable {p : Program} {m mid out : Memory} {xs : List (String × Value)}
  {obj : Value} {d : String} {u w : Word} {k rest : Code} {vs : Stack}
  {e : Exit} {ex : ExceptionObject} {a : Addr}

theorem ExecList.run {ss : List Stmt} (h : ExecList p ss m out) :
    To p (.live (ss.map Instr.exec ++ k) vs m) (.live k vs out) := by
  induction h with
  | nil => exact .refl
  | cons head _ ih => exact (head _ _).trans ih

theorem ExecList.braced {ss : List Stmt} (h : ExecList p ss m.enter mid)
    (empty : mid.actions = []) :
    Exec p (.seq [.block ss]) m mid.leave := by
  intro k vs
  refine To.step rfl rfl (To.step rfl rfl ?_)
  exact h.run.trans (To.leave empty)

theorem Drain.run (h : Drain p xs m out w) :
    Segment p (.live (xs.map (fun (d,v) => Instr.destroy d v) ++ k) vs m)
      (.live k vs out) w := by
  induction h with
  | nil => exact .refl
  | cons head _ ih => exact (head _ _).trans ih

/-- An observed first transition cannot disappear from a completed word.
Instantiate the polymorphic destructor at an empty suspended continuation. -/
theorem Drain.first (h : Drain p ((d,obj)::xs) m out w) :
    ∃ tail, w = observe (.live [.destroy d obj] [] m) (autoDestroy p d obj [] [] m) ++ tail := by
  have step : Step p .all (.live [.destroy d obj] [] m) (autoDestroy p d obj [] [] m) :=
    CoreLife.mem_outgoing.mp (.head _)
  cases h with
  | cons head rest =>
    have path := head [] []
    cases path with
    | next obs _ => rw [← obs _ step, List.append_assoc]; exact ⟨_,rfl⟩

theorem Drain.leave (h : Drain p xs m out w) (order : m.actions = xs) :
    Segment p (.live (.leave :: k) vs m) (.live k vs out.leave) w := by
  subst xs
  refine (Segment.one (p := p) (t := .live (cleanupCode m ++ k) vs m) rfl
    (show _ = [] from rfl)).trans ?_
  rw [cleanupCode, List.append_assoc]
  simpa using (h.run (k := .expire :: k) (vs := vs)).trans
    (Segment.one (t := .live k vs out.leave) rfl (show _ = [] from rfl))

/-- Use the real unwind scan. It can skip unevaluated expressions,
but cannot skip an intervening handler, barrier or prior exception. -/
theorem Drain.propagate (h : Drain p xs m out w) (order : m.actions = xs)
    (next : nextUnwind ex k = .cleanup [.leave] rest) :
    Segment p (.live (.propagate ex :: k) vs m) (.live (.propagate ex :: rest) vs out.leave) w := by
  refine (Segment.one ?_ (show _ = [] from rfl)).trans (h.leave order)
  change [(dispatch p (.propagate ex) k vs m).2] = _
  simp [dispatch,next]

theorem Drain.jump {j : Jump} (h : Drain p xs m out w) (order : m.actions = xs)
    (next : unwind j k = .leave :: rest) :
    Segment p (.live (.jump j :: k) vs m) (.live rest vs out.leave) w := by
  refine (Segment.one ?_ (show _ = [] from rfl)).trans (h.leave order)
  change [State.live (unwind j k) vs m] = _
  rw [next]

theorem Drain.scope (h : Drain p xs m out w) (order : m.actions = xs) :
    Segment p (resume (.leave :: k) vs e m) (resume k vs e out.leave) w := by
  cases e with
  | fall | value => exact h.leave order
  | ret => exact h.jump order rfl
  | raised => exact h.propagate order rfl

theorem Drain.members (h : Drain p xs m out w) (order : m.memberActions obj = xs) :
    Segment p (.live (.destroyMembers obj :: k) vs m)
      (.live k vs (out.finishDestruction obj)) w := by
  subst xs
  refine (Segment.one (p := p) (t := .live (memberCode obj m ++ k) vs m)
    rfl (show _ = [] from rfl)).trans ?_
  rw [memberCode, List.append_assoc]
  simpa using (h.run (k := .endObject obj :: k) (vs := vs)).trans
    (Segment.one (t := .live k vs (out.finishDestruction obj)) rfl (show _ = [] from rfl))

/-- A pending registration never calls the failed object's destructor.
Completed subobjects still execute their own actions. -/
theorem Drain.abort (h : Drain p xs m out w) (order : m.memberActions obj = xs) :
    Segment p (.live (.propagate ex :: .register d obj :: k) vs m)
      (.live (.propagate ex :: k) vs (out.finishDestruction obj)) w :=
  (Segment.one rfl (show _ = [] from rfl)).trans (h.members order)

theorem Dispose.implicit (valid : missingReplacement m (.loc a) = none)
    (beginLife : m.implicitDestruction (.loc a) = .ok mid)
    (h : Drain p xs mid out w) (order : mid.memberActions (.loc a) = xs) :
    Dispose p "" (.loc a) m (out.finishDestruction (.loc a)) w := by
  intro k vs
  refine (Segment.one ?_ (w := []) ?_).trans (h.members order)
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,valid,destroyObject,beginLife]
  · simp [observe]
    split <;> rfl

theorem Dispose.leaf (valid : missingReplacement m (.loc a) = none)
    (plain : m.implicitDestruction (.loc a) = .ok m)
    (leaf : m.memberActions (.loc a) = []) :
    Dispose p "" (.loc a) m (m.finishDestruction (.loc a)) [] :=
  Dispose.implicit valid plain .nil leaf

/-- Proposed receiver frame for the direct destructor case. Dispatch
must check the receiver, block, target signature and allocation. -/
def destroying (m : Memory) (a : Addr) (b : Block) : Memory :=
  let bs := m.blocks.setIfInBounds a.block (some {b with phase := .destroying})
  let slot : Block := {
    storage := .auto, size := 1, ty := b.ty.map Ty.ptr,
    fill := .uninit, cells := (∅ : Std.TreeMap Nat Value).insert 0 (.ptr a) }
  ⟨bs.push (some slot), { names := [("this", ⟨m.blocks.size,0⟩)], owned := [m.blocks.size] }
    :: m.scopes⟩

def barrier (nonThrowing : Bool) (k : Code) : Code :=
  if nonThrowing then .barrier :: k else k

private theorem skipBarrier {b : Bool} :
    To p (.live (barrier b k) vs m) (.live k vs m) := by
  cases b
  · exact .refl
  · exact Segment.one rfl rfl

/-- Check entry including both exception barriers. The body falls through
a void destructor. Its parameter scope is released before member cleanup. -/
theorem Dispose.explicit {before : Block} (f : Definition p)
    (present : m.blocks[a.block]? = some (some before)) (live : before.phase = .live)
    (named : f.key.isEmpty = false) (notMain : f.key != "main")
    (launch : ∀ k vs, autoDestroy p f.key (.loc a) k vs m =
      .live (.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
        (.drop :: .destroyMembers (.loc a) :: barrier f.fn.nonThrowing k)) vs (destroying m a before))
    (body : Exec p f.fn.body (destroying m a before) mid) (receiver : mid.actions = [])
    (h : Drain p xs mid.leave out w) (order : mid.leave.memberActions (.loc a) = xs) :
    Dispose p f.key (.loc a) m (out.finishDestruction (.loc a))
      (.entered ⟨a,before.generation,f.key⟩ :: w) := by
  intro k vs
  have still : (destroying m a before).blocks[a.block]? =
      some (some {before with phase := .destroying}) := by
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    simp [destroying, Array.getElem?_push,lt,Nat.ne_of_lt lt]
  refine (Segment.enterDestructor present live named (launch k vs) still rfl).trans (w := w) ?_
  refine (body _ _).trans ?_
  let r := barrier f.fn.nonThrowing (.drop :: .destroyMembers (.loc a) :: barrier f.fn.nonThrowing k)
  refine (Segment.one (t := .live (.leave :: r) (.unit :: vs) mid) ?_ (show _ = [] from rfl)).trans ?_
  · change [fallthrough f.key .void r vs mid] = _
    simp [fallthrough, bne_iff_ne.mp notMain]
    rfl
  refine (To.leave receiver).trans (skipBarrier.trans ?_)
  refine (Segment.one (t := .live (.destroyMembers (.loc a) :: barrier f.fn.nonThrowing k) vs mid.leave)
    rfl (show _ = [] from rfl)).trans ?_
  simpa using (h.members (k := barrier f.fn.nonThrowing k) (vs := vs) order).trans (skipBarrier (b := f.fn.nonThrowing))

theorem Drain.single (h : Drain p xs m out w) (order : m.actions = xs) :
    Scopes p 1 m out.leave w := by
  simpa using Scopes.push order h .nil

theorem Scopes.enter {n : Nat} (h : Scopes p n m out w) :
    Scopes p (n+1) m.enter out w :=
  .push (u := []) (mid := m.enter) rfl .nil h

theorem Scopes.run {n : Nat} (h : Scopes p n m out w) :
    Segment p (resume (List.replicate n .leave ++ k) vs e m) (resume k vs e out) w := by
  induction h with
  | nil => exact .refl
  | push order drain _ ih =>
    rw [List.replicate_succ, List.cons_append]
    exact (drain.scope order).trans ih

open Iris Iris.BI
local bi (IProp CppGF)

/-- Transfer the full exit including exact effects to Iris. All release
and ownership updates remain explicit obligations. -/
theorem Scopes.action {n : Nat} {γ : GName} {P Q : Assertion} (h : Scopes p n m out w)
    (resources : world γ m ∗ P ⊢ |==> (world γ out ∗ Q)) :
    Action γ p (resume (List.replicate n .leave ++ k) vs e m) m P k vs e out w Q :=
  Action.lift h.run resources

end Theseus.Framework
