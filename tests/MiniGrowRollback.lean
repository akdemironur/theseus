import Theseus.Library.Mini.GrowAttempt
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

variable {m : Memory} {s : Site} {q : Mini.State} {b : Budget}
  {k : Code} {vs stack : Stack} {i : Info} {n j : Nat} {last : Addr} {order : List Nat}
  (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal)
  (le : n ≤ limit) (space : q.size ≤ n) (lt : j < q.size)
  (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
  (ordinary : Object.Ordinary k) (safe : ∀ a, escapesCleanup (Catch.object a) k = false)
  (room : m.blocks.size+9*q.size+23 ≤ 2^31)

include h budget legal le space lt hd ordinary safe room

-- A failed copy attempt has already paid for its allocation, so it
-- consumes seven machine blocks before the exception. Drop exactly
-- the completed prefix and recover each borrow in the original vector.
example (alloc : b.allocations < 0) (copies : b.copies = j) :
    ∃ (out : Memory) (xs : List Item), xs.length = j ∧ values xs = q.contents.take j ∧
      Segment program (.live (.invoke i growName order :: k) stack m)
        (.live (.propagate (Catch.object (m.blocks.size+13+7*j+7)) :: k) vs out) (Grow.events m xs) ∧
      Grow.RolledBack m out q.plan (16+9*j+7) (m.blocks.size+13+7*j+7) 72 ∧
      (Grow.events m xs).Nodup ∧ ∀ a x, q.Borrow a x → ItemAt out q.plan x := by
  have path := Grow.attempt (i := i) linked h budget legal (by omega) (by omega) le space
    hd ordinary safe room
  have pay : b.spend .allocation = b := Budget.disabled alloc
  rcases path with ⟨_,v,_,passed,eq,_⟩|⟨v,out,paid,_,_,_,_,contents,passed,stop,run,post,old,_,once,_⟩
  · rw [pay] at passed
    have balance := passed.balance.2.1
    unfold Copy.Debited at balance
    omega
  · rw [pay] at passed
    obtain ⟨a,x,_⟩ := passed.balance
    unfold Copy.Debited at a x
    cases stop with
    | allocation => omega
    | copy =>
      have eq : v.size = j := by omega
      rw [eq] at contents run post
      exact ⟨out,v.items,eq,contents,run,post,once,fun _ x view => old.items x view.mem⟩

-- An allocation refusal is different. The table cost is paid first.
-- After j successful copies only two additional slots are used.
example (alloc : b.allocations = j+1) (copies : b.copies < 0) :
    ∃ (out : Memory) (xs : List Item), xs.length = j ∧
      Segment program (.live (.invoke i growName order :: k) stack m)
        (.live (.propagate (Catch.object (m.blocks.size+13+7*j+2)) :: k) vs out) (Grow.events m xs) ∧
      Grow.RolledBack m out q.plan (16+9*j+2) (m.blocks.size+13+7*j+2) 71 ∧
      Ready out s q := by
  have path := Grow.attempt (i := i) linked h budget legal (by omega) (by omega) le space
    hd ordinary safe room
  have pay : b.spend .allocation = ⟨j,b.copies,b.destroyed⟩ := by
    simp [Budget.spend,Budget.left,Budget.replace,alloc]
  rcases path with ⟨_,v,_,passed,eq,_⟩|⟨v,out,paid,_,_,_,_,_,passed,stop,run,post,old,_⟩
  · rw [pay] at passed
    have balance := passed.balance.1
    simp only [Copy.Debited] at balance
    omega
  · rw [pay] at passed
    obtain ⟨a,x,_⟩ := passed.balance
    simp only [Copy.Debited] at a x
    cases stop with
    | copy => omega
    | allocation =>
      have eq : v.size = j := by omega
      rw [eq] at run post
      exact ⟨out,v.items,eq,run,post,old⟩
