import Theseus.Library.Mini.CopyRollback
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library.Mini

-- A failure can occur after any proper prefix, even when all payloads
-- are equal. The old borrow remains readable after the cleanup.
example {m : Memory} {s t : Site} {q u : Theseus.Library.Mini.State}
    {i j n : Nat} {b : Budget} {x : Item} {k rest : Code} {vs : Stack}
    (f : Copy.Frame m s q t u j b) (scope : Copy.ScopeOf m t j)
    (phase : Object.Ordinary k) (safe : ∀ r, escapesCleanup (Library.Catch.object r) k = false)
    (target : ∀ r, nextUnwind (Library.Catch.object r) k = .cleanup [.leave] rest)
    (room : m.blocks.size + 7*(q.size-u.size)+2*q.size+10 ≤ 2^31)
    (alloc : b.allocations < 0) (budget : b.copies = n)
    (strict : u.size+n < q.size) (view : q.Borrow i x) :
    ∃ (mid out : Memory) (v : Theseus.Library.Mini.State), Segment program (.live (.exec Source.copyLoop :: k) vs m)
        (.live (.expire :: .propagate (Library.Catch.object mid.blocks.size) :: rest) vs out)
        (t.entry :: releases v.items) ∧
      v.contents = q.contents.take (u.size+n) ∧ ItemAt out q.plan x ∧
      (t.entry :: releases v.items).Nodup ∧
      out.blocks[j]? = some none ∧ (∀ r, inside v.items r → out.blocks[r]? = some none) := by
  obtain ⟨mid,out,v,_,run,done,contents,old,dead⟩ :=
    Copy.rollback (vs := vs) linked f phase safe room alloc budget strict target scope
  exact ⟨mid,out,v,run,contents,old i x view,done.once,done.indexDead,dead⟩

example (n : Nat) (b : Budget) : ¬Copy.Passed ⟨-1,n,0⟩ (n+1) b := by
  intro paid
  have h := paid.balance.2.1
  simp only [Copy.Debited] at h
  omega

example : Copy.Passed ⟨-1,2,0⟩ 2 ⟨-1,0,0⟩ :=
  .step (by decide) (by decide) (.step (by decide) (by decide) (.nil _))

example (b : Budget) : ¬ Copy.Refused ⟨0,0,0⟩ 7 72 b := by
  rintro h
  cases h with
  | copy bad _ => exact bad rfl
