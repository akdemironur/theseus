import Theseus.Library.Mini.RelocateLoop
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

-- No copy rights or further allocation credits are needed once the
-- destination prefix is fully constructed.
example {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
    {k : Code} {vs : Stack} (f : Relocate.Frame m s q t u j 0 b)
    (ordinary : Object.Ordinary k) (room : m.blocks.size+q.size ≤ 2^31) :
    ∃ out, ∃ v w : Mini.State, To program (.live (.exec Relocate.loop :: k) vs m) (.live k vs out) ∧
      w.contents = q.contents ∧ v.contents = List.replicate q.size 0 ∧
      w.dynamic = u.dynamic ∧ releases v.items = releases q.items ∧
      PlanAt out q.plan b ∧ out.blocks.size = m.blocks.size + q.size := by
  obtain ⟨out,v,w,run,effect,src,dst,after,moved,zero⟩ :=
    Relocate.move_loop (vs := vs) linked f ordinary room
  exact ⟨out,v,w,run,moved,zero,dst.dynamic,src.events,src.plan ▸ after.plan,effect.size⟩

-- A nonzero donor cannot still hold its old value after transfer.
example {xs : List Int} {q u : Mini.State} {x : Item} {i : Nat}
    (h : Relocate.Prefix xs q u q.size) (len : u.size = q.size)
    (nz : x.value ≠ 0) : ¬q.Borrow i x := by
  intro borrow
  have eq := borrow.read
  rw [(h.finish len rfl).2,List.getElem?_replicate_of_lt borrow.within] at eq
  exact nz (Option.some.inj eq.symm)

example : Relocate.Enough ⟨-1,0,0⟩ 2 := by decide
example : ¬Relocate.Enough ⟨2,99,0⟩ 2 := by decide
example : Relocate.pay ⟨3,0,2⟩ 3 = ⟨0,0,2⟩ := by decide
