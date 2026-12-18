import Theseus.LifetimeCommon

/-! Lifetime safety for arbitrary prefixes of the core transition relation.
A history describes the observations *already made*. During construction the
outstanding debts are exactly the reversed adoptions. When cleanup begins,
freeze that list, adding the root only at successful lexical registration.
Each subsequent entry moves its head from the pending to the seen list. -/

namespace Theseus.Lifetime
open RollbackTrace

/-- The complete history up to a cut in cleanup. The root is absent on
constructor failure. Reversing all adoptions at once puts the innermost
completed members first when their enclosing constructors failed. -/
structure CleanupOrder (members : Queue) (root : Option Debt) (seen waiting : Queue)
    (w : List Event) : Prop where
  transferred : ∀ x ∈ members, x.block.storage = .member
  lexical : ∀ x ∈ root.toList, x.block.storage = .auto
  valid : ∀ x ∈ seen ++ waiting, x.Valid
  distinct : (ids (seen ++ waiting)).Nodup
  order : seen ++ waiting = root.toList ++ members.reverse
  trace : w = (tickets members).map Event.adopted ++ (tickets seen).map Event.entered

inductive History : Bool → Queue → List Event → Prop where
  | building : (∀ x ∈ q, x.block.storage = .member) →
      History false q ((tickets q.reverse).map Event.adopted)
  | cleaning : CleanupOrder members root seen q w → History true q w

/-- The simulation certificate for the suffix and the independently recorded
prefix meet at the current queue. A terminal escape has no store. -/
inductive LifetimeInvariant (p : Program) (w : List Event) : State → Prop where
  | active : Safe p phase q s → History phase q w → LifetimeInvariant p w s
  | escaped : History true q w → LifetimeInvariant p w (.final abort)

variable {p : Program} {mode : Policy} {phase : Bool} {s t : State} {m : Memory}
  {k : Code} {vs : Stack} {q members seen : Queue} {root : Option Debt}
  {x : Debt} {w v : List Event} {o : Outcome}

/-- Membership in the waiting list recovers the actual prestate, including
the matching generation and destructor identifier for a member. -/
theorem Pending.eligible (h : Pending m q) (mem : x ∈ q) (kind : x.block.storage = .member) :
    x.ticket.Eligible m := by
  obtain ⟨nz, _, named, live, _, _, owner⟩ := h.valid x mem
  rcases owner with ⟨_, dtor, _⟩ | ⟨auto, _⟩
  · exact ⟨_, h.get x mem, kind, live, rfl, dtor, named, nz⟩
  · rw [kind] at auto
    contradiction

theorem CleanupOrder.next (h : CleanupOrder members root seen (x :: q) w) :
    CleanupOrder members root (seen ++ [x]) q (w ++ [.entered x.ticket]) := by
  refine ⟨h.transferred, h.lexical, ?_, ?_, ?_, ?_⟩
  · simpa using h.valid
  · simpa using h.distinct
  · simpa using h.order
  · simp [h.trace, tickets]

theorem CleanupOrder.entries (h : CleanupOrder members root seen q w) :
    (ids seen).Nodup ∧ tickets seen ++ tickets q =
      tickets root.toList ++ (tickets members).reverse := by
  constructor
  · exact (List.nodup_append.mp (by simpa [ids] using h.distinct :
      (ids seen ++ ids q).Nodup)).1
  · simpa [tickets] using congrArg tickets h.order

theorem Safe.pending (h : Safe p phase q (.live k vs m)) : Pending m q := by
  cases h with
  | silent guard _ _ _ _ =>
    obtain ⟨_, _, _, eq, pending, _⟩ := guard
    cases eq
    exact pending
  | _ => assumption

theorem Safe.heap (h : Safe p phase q (.live k vs m)) : Heap m := by
  cases h with
  | silent guard _ _ _ _ =>
    obtain ⟨_, _, _, eq, _, heap⟩ := guard
    cases eq
    exact heap
  | _ => assumption

theorem LifetimeInvariant.heap (h : LifetimeInvariant p w (.live k vs m)) : Heap m := by
  cases h with
  | active safe _ => exact safe.heap

private theorem Safe.account (h : Safe p phase q s) :
    (∀ x ∈ q, x.Valid) ∧ (ids q).Nodup := by
  cases s with
  | live => exact ⟨h.pending.valid, h.pending.distinct⟩
  | final =>
    cases h with
    | done => simp [ids]
    | silent _ edge _ _ _ => cases edge

theorem LifetimeInvariant.initial (h : Safe p false [] s) : LifetimeInvariant p [] s :=
  .active h (.building (by simp))

theorem LifetimeInvariant.step (h : LifetimeInvariant p w s) (edge : Step p mode s t) :
    LifetimeInvariant p (w ++ observe s t) t := by
  cases h with
  | escaped => cases edge
  | @active phase q s safe hist =>
    cases safe with
    | done => cases edge
    | silent _ st d quiet more =>
      cases fixed_deterministic st (d.fixed edge)
      rw [quiet.empty, List.append_nil]
      exact .active more hist
    | adopt _ _ member _ st d obs more =>
      cases fixed_deterministic st (d.fixed edge)
      cases hist with
      | building members =>
        rw [obs]
        refine .active more ?_
        simpa [tickets] using History.building (q := _ :: _)
          (by intro x hx; rcases List.mem_cons.mp hx with rfl | mem
              · exact member
              · exact members _ mem)
    | @publish m _ k vs t x _ _ auto _ st _ more =>
      cases fixed_deterministic st (Single.fixed rfl edge)
      cases hist with
      | building members =>
        refine .active more (.cleaning (members := q.reverse) (root := some x) (seen := [])
          ⟨?_, ?_, more.account.1, more.account.2, ?_, ?_⟩)
        · simpa using members
        · simpa using auto
        · simp
        · rfl
    | fail pending _ _ st more =>
      cases fixed_deterministic st (Single.fixed rfl edge)
      cases hist with
      | building members =>
        refine .active more (.cleaning (members := q.reverse) (root := none) (seen := [])
          ⟨?_, by simp, pending.valid, pending.distinct, ?_, ?_⟩)
        · simpa using members
        · simp
        · rfl
    | enter _ _ st obs _ more =>
      cases fixed_deterministic st (Single.fixed rfl edge)
      cases hist with
      | cleaning order =>
        rw [obs]
        exact .active more (.cleaning order.next)
    | escape _ _ _ st =>
      cases fixed_deterministic st (Single.fixed rfl edge)
      rw [show observe _ _ = [] from rfl, List.append_nil]
      exact .escaped hist

theorem LifetimeInvariant.walk (h : LifetimeInvariant p w s) (run : Walk p mode s v t) :
    LifetimeInvariant p (w ++ v) t := by
  induction run generalizing w with
  | refl => simpa using h
  | cons edge _ ih =>
    rw [← List.append_assoc]
    exact ih (h.step edge)

theorem LifetimeInvariant.reaches (h : LifetimeInvariant p w s) (run : Reaches p mode s t) :
    ∃ v, Walk p mode s v t ∧ LifetimeInvariant p (w ++ v) t := by
  obtain ⟨v, path⟩ := reaches_iff.mp run
  exact ⟨v, path, h.walk path⟩

theorem LifetimeInvariant.live (h : LifetimeInvariant p w (.live k vs m)) :
    ∃ phase q, History phase q w ∧ Pending m q := by
  cases h with
  | active safe hist => exact ⟨_, _, hist, safe.pending⟩

/-- Entry provenance at the actual dispatch step. The whole waiting suffix,
including the selected block, has its recorded contents in this store. -/
theorem LifetimeInvariant.entry {e : Ticket} (h : LifetimeInvariant p w (.live k vs m))
    (step : Step p mode (.live k vs m) t) (obs : observe (.live k vs m) t = [.entered e]) :
    ∃ members root seen x q tail,
      CleanupOrder members root seen (x :: q) w ∧ k = e.instr :: tail ∧
      x.ticket = e ∧ Pending m (x :: q) ∧ (x.block.storage = .member → e.Eligible m) := by
  cases h with
  | active safe hist =>
    cases safe with
    | silent _ st d quiet _ =>
      cases fixed_deterministic st (d.fixed step)
      rw [quiet.empty] at obs
      cases obs
    | adopt _ _ _ _ st d quiet _ =>
      cases fixed_deterministic st (d.fixed step)
      rw [quiet] at obs
      cases obs
    | enter pending _ st entered _ _ =>
      cases fixed_deterministic st (Single.fixed rfl step)
      rw [entered] at obs
      cases obs
      cases hist with
      | cleaning order => exact ⟨_, _, _, _, _, _, order, rfl, rfl, pending,
          pending.eligible (.head _)⟩
    | _ => contradiction

/-- At the successful transfer the new pending entry is a live member
of the recorded generation. Earlier obligations remain pending. -/
theorem LifetimeInvariant.adoption {e : Ticket} {k' : Code} {vs' : Stack} {out : Memory}
    (h : LifetimeInvariant p w (.live k vs m))
    (step : Step p mode (.live k vs m) (.live k' vs' out))
    (obs : observe (.live k vs m) (.live k' vs' out) = [.adopted e]) :
    ∃ x q, History false q w ∧ Pending m q ∧ Pending out (x :: q) ∧
      x.ticket = e ∧ e.Eligible out := by
  cases h with
  | active safe hist =>
    cases safe with
    | silent _ st d quiet _ =>
      cases fixed_deterministic st (d.fixed step)
      rw [quiet.empty] at obs
      contradiction
    | adopt pending _ member _ st d adopted more =>
      cases fixed_deterministic st (d.fixed step)
      rw [adopted] at obs
      cases obs
      exact ⟨_, _, hist, pending, more.pending, rfl, more.pending.eligible (.head _) member⟩
    | enter _ _ st entered _ _ =>
      cases fixed_deterministic st (Single.fixed rfl step)
      rw [entered] at obs
      cases obs
    | _ => contradiction

/-- A regular exit exhausts the debts. The escaping second exception can
stop at any prefix, including after the last entry. -/
theorem LifetimeInvariant.final (h : LifetimeInvariant p w (.final o)) :
    ∃ members root seen waiting, CleanupOrder members root seen waiting w ∧
      ((o = .normal 0 ∧ waiting = []) ∨ o = abort) := by
  cases h with
  | active safe hist =>
    cases safe with
    | done =>
      cases hist with
      | cleaning order => exact ⟨_, _, _, _, order, .inl ⟨rfl, rfl⟩⟩
    | silent _ edge _ _ _ => cases edge
  | escaped hist =>
    cases hist with
    | cleaning order => exact ⟨_, _, _, _, order, .inr rfl⟩

/-- Prefix safety is independent of path length and of the evaluation policy. -/
theorem Safe.invariant (h : Safe p false [] s) (run : Walk p mode s w t) :
    LifetimeInvariant p w t :=
  (LifetimeInvariant.initial h).walk run

theorem Safe.rollback (h : Safe p false [] s) (run : Walk p mode s w (.final o)) :
    ∃ members root seen waiting, CleanupOrder members root seen waiting w ∧
      ((o = .normal 0 ∧ waiting = []) ∨ o = abort) :=
  (h.invariant run).final

theorem Safe.outcome (h : Safe p false [] s) (run : Reaches p mode s (.final o)) :
    o = .normal 0 ∨ o = abort := by
  obtain ⟨_, walk⟩ := reaches_iff.mp run
  obtain ⟨_, _, _, _, _, stopped⟩ := h.rollback walk
  exact stopped.imp And.left id

private theorem Safe.path (h : Safe p phase q s) :
    ∃ w o, Path p (fun _ => True) s w (.final o) := by
  induction h with
  | done => exact ⟨_, _, .refl⟩
  | escape _ _ _ st => exact ⟨_, _, .cons trivial st rfl .refl⟩
  | silent _ st d _ _ ih | adopt _ _ _ _ st d _ _ ih =>
    obtain ⟨_, _, rest⟩ := ih
    exact ⟨_, _, .cons trivial st d rest⟩
  | publish _ _ _ _ st _ _ ih | fail _ _ _ st _ ih | enter _ _ st _ _ _ ih =>
    obtain ⟨_, _, rest⟩ := ih
    exact ⟨_, _, .cons trivial st rfl rest⟩

/-- Accessibility rules out infinite executions, including under .all. -/
theorem Safe.terminates (h : Safe p phase q s) (mode : Policy) :
    Acc (fun t s => Step p mode s t) s := by
  obtain ⟨_, _, path⟩ := h.path
  exact path.terminates

theorem Safe.finish (h : Safe p phase q s) (mode : Policy) :
    ∃ w o, Walk p mode s w (.final o) := by
  obtain ⟨_, _, path⟩ := h.path
  exact ⟨_, _, path.walk mode⟩

/-- For this deterministic fragment the unique fixed observed word and
outcome also characterize all complete unrestricted executions. -/
theorem Safe.unique {other : Policy} {o' : Outcome} (h : Safe p phase q s)
    (one : Walk p mode s w (.final o)) (two : Walk p other s v (.final o')) :
    w = v ∧ o = o' := by
  obtain ⟨_, _, path⟩ := h.path
  obtain ⟨_, left, tail⟩ := path.after one
  obtain ⟨_, right, rest⟩ := path.after two
  cases tail with
  | cons _ edge _ _ => cases edge
  | refl =>
    cases rest with
    | cons _ edge _ _ => cases edge
    | refl => exact ⟨by simpa using left.symm.trans right, rfl⟩

/-- Forgetting the ghost blocks leaves an order theorem solely in terms of
the machine's observations. Distinctness by allocation is stronger here
than distinctness by ticket, since the fragment has no replacement. -/
theorem Safe.trace (h : Safe p false [] s) (run : Walk p mode s w (.final o)) :
    ∃ (adoptions : List Ticket) (owner : Option Ticket) (entries : List Ticket),
      w = adoptions.map Event.adopted ++ entries.map Event.entered ∧
      ((owner.toList ++ adoptions.reverse).map (·.addr.block)).Nodup ∧
      (entries.map (·.addr.block)).Nodup ∧
      ((o = .normal 0 ∧ entries = owner.toList ++ adoptions.reverse) ∨
       (o = abort ∧ entries <+: owner.toList ++ adoptions.reverse)) := by
  obtain ⟨members, root, seen, waiting, hist, stop⟩ := h.rollback run
  obtain ⟨unique, order⟩ := hist.entries
  have owner : (root.map Debt.ticket).toList = tickets root.toList := by cases root <;> rfl
  refine ⟨tickets members, root.map Debt.ticket, tickets seen, hist.trace, ?_, ?_, ?_⟩
  · rw [owner, ← order]
    simpa [ids, tickets, Debt.ticket, Function.comp_def] using hist.distinct
  · simpa [ids, tickets, Debt.ticket, Function.comp_def] using unique
  · rw [owner]
    rcases stop with ⟨rfl, rfl⟩ | rfl
    · exact .inl ⟨rfl, by simpa [tickets] using order⟩
    · exact .inr ⟨rfl, _, order⟩

/-- Each cut, even inside a body, can be extended to a final execution.
The original prefix already satisfies the invariant without this extension. -/
theorem Safe.extend (h : Safe p phase q s) (run : Walk p mode s w t) :
    ∃ rest o, Walk p mode t rest (.final o) ∧ Walk p mode s (w ++ rest) (.final o) := by
  obtain ⟨_, _, path⟩ := h.path
  obtain ⟨_, _, tail⟩ := path.after run
  exact ⟨_, _, tail.walk mode, run.trans (tail.walk mode)⟩

end Theseus.Lifetime
