import Theseus.RollbackExecution

namespace Theseus.RollbackTrace

/-- Observe a finite attempt at a dispatch boundary or during a body.
There is no premise that this body or any pending destructor can finish.
The natural number counts calls, without identifying their targets. -/
inductive Interrupted (p : Program) (mode : Policy) (held : Nat → Prop) :
    Nat → Code → Stack → Memory → Code → Stack → Memory → Prop where
  | pause : Interrupted p mode held 0 k vs m k vs m
  | active : Call p mode held d a k vs m start ws called →
      Body p mode held start ws called c us out →
      Interrupted p mode held 1 (.destroy d (.loc a) :: k) vs m c us out
  | next : Call p mode held d a k vs m start ws called →
      Body p mode held start ws called (.destroyMembers (.loc a) :: gated barrier k) vs returned →
      Interrupted p mode held n k vs (returned.finishDestruction (.loc a)) c us out →
      Interrupted p mode held (n+1) (.destroy d (.loc a) :: k) vs m c us out

variable {n : Nat} {p : Program} {mode : Policy} {held : Nat → Prop} {parent : Addr}
  {old : ExceptionObject} {tail k c : Code} {vs us : Stack} {m out : Memory} {xs : List Ticket}

/-- The suffix stays eligible at the cut itself, even if the current
destructor has already changed shared state. -/
theorem Interrupted.execute (h : Interrupted p mode held n k vs m c us out)
    (code : k = xs.map Ticket.instr ++ .endObject (.loc parent) :: .propagate old :: tail)
    (q : Queue held m xs) :
    ∃ seen remaining, Entries p mode (.live k vs m) seen (.live c us out) ∧
      seen ++ remaining = xs ∧ seen.length = n ∧ Queue held out remaining := by
  induction h generalizing xs with
  | pause => exact ⟨[], _, .stop .refl, rfl, rfl, q⟩
  | active call body =>
    cases xs with
    | nil => simp at code
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, Ticket.instr, List.cons.injEq,
        Instr.destroy.injEq, Value.loc.injEq] at code
      rcases code with ⟨⟨rfl, rfl⟩, rfl⟩
      have live := q.active x (.head _)
      obtain ⟨enter, _, frame⟩ := call.enter (q.locked x (.head _)) live (q.leaves x (.head _))
      obtain ⟨run, edit⟩ := body.run
      exact ⟨[x], xs, .cons live enter run (.stop .refl), rfl, rfl,
        q.pending (fun j watch ne b hb => edit.keep watch (frame j watch ne b hb))⟩
  | next call body _ ih =>
    cases xs with
    | nil => simp at code
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, Ticket.instr, List.cons.injEq,
        Instr.destroy.injEq, Value.loc.injEq] at code
      rcases code with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨enter, run, _, pending⟩ := q.returned call body
      obtain ⟨seen, rem, rest, eq, len, ready⟩ := ih rfl pending
      exact ⟨x :: seen, rem, .cons (q.active x (.head _)) enter run rest,
        congrArg (x :: ·) eq, by simp [len], ready⟩

theorem Building.interrupted {guard : Code}
    (built : Building p mode parent owner start later done (.propagate old :: guard) vs m)
    (g : FailureGuard parent guard tail) (waiting : ∀ f ∈ later, Reserved m f)
    (protectedSlots : ∀ t ∈ done, held t.addr.block)
    {issued : Code} {stack : Stack} {store : Memory}
    (descent : Steps p mode 2 (.live (.propagate old :: guard) vs m) (.live issued stack store))
    (cut : Interrupted p mode held n issued stack store c us out) :
    let seen := done.reverse.take n
    n ≤ done.length ∧
    Walk p mode start (done.map Event.adopted ++ seen.map Event.entered) (.live c us out) ∧
    Entries p mode (.live issued stack store) seen (.live c us out) ∧
    Queue held out (done.reverse.drop n) ∧
    (seen.map (fun t => t.addr.block)).Nodup := by
  have checkpoint := (built.invariant.2.descent_iff waiting g).mp descent
  cases checkpoint
  obtain ⟨before, ready, unique⟩ := built.rollback g waiting
  have q : Queue held m done.reverse :=
    ⟨ready, built.leaves, fun t mem => protectedSlots t (List.mem_reverse.mp mem), unique⟩
  obtain ⟨seen, rem, entries, eq, len, pending⟩ := cut.execute rfl q
  have pref : seen <+: done.reverse := ⟨rem, eq⟩
  have length := pref.length_le
  rw [List.length_reverse, len] at length
  have part : done.reverse.take n = seen := by rw [← eq, ← len]; simp
  have suffix : done.reverse.drop n = rem := by rw [← eq, ← len]; simp
  dsimp only
  rw [part, suffix]
  exact ⟨length, before.trans entries.walk, entries, pending,
    unique.sublist (pref.sublist.map _)⟩

end Theseus.RollbackTrace
