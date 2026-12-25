import Theseus.Library.Mini.CopyDrop

/-! Replay the lexical cleanup after the selected throw. The exit
has the old vector with the same identities, size, capacity and values,
the corrected budget and the still pending integer exception. -/
namespace Theseus.Library.Mini.Copy
open Logic

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j n : Nat} {b : Budget}
  {k rest : Code} {vs : Stack}

theorem rollback (link : Header.Linked library p) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+2*q.size+10 ≤ 2^31)
    (alloc : b.allocations < 0) (budget : b.copies = n)
    (strict : u.size+n < q.size)
    (target : ∀ i, nextUnwind (Catch.object i) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) :
    ∃ mid out v, Progress m mid s q t u v j ⟨b.allocations,0,b.destroyed⟩ n 7 ∧
      Segment p (.live (.exec Source.copyLoop :: k) vs m)
        (.live (.expire :: .propagate (Catch.object mid.blocks.size) :: rest) vs out)
        (t.entry :: releases v.items) ∧
      Dropped mid out s q t v j ⟨b.allocations,0,b.destroyed⟩ 72 ∧
      v.contents = q.contents.take (u.size+n) ∧
      (∀ i x, q.Borrow i x → ItemAt out q.plan x) ∧
      (∀ r, inside v.items r → out.blocks[r]? = some none) := by
  obtain ⟨mid,v,progress,path⟩ :=
    copy_failure (vs := vs) link f phase safe (by omega) alloc budget strict
  have enough : mid.blocks.size+1+2*v.size+2 ≤ 2^31 := by
    rw [progress.effect.size,progress.size]
    omega
  obtain ⟨out,run,done⟩ :=
    Frame.unwind (vs := vs) link progress.frame enough (target _) (scope.keep progress.effect.scopes) 72
  refine ⟨mid,out,v,progress,path.trans run,done,?_,
    fun _ x view => done.old.items x view.mem,fun r hit => done.effect.freed _ (.inr (.inr hit))⟩
  rw [progress.frame.values,progress.size]

end Theseus.Library.Mini.Copy
