import Theseus.Library.Mini.GrowFilled
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

variable {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {x : Item} {j : Nat}
  {k : Code} {vs : Stack} {i : Info} {n : Nat}
  (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal)
  (guarded : m.blocks[0]? = some none) (le : n ≤ limit) (space : q.size+1 ≤ n)
  (ordinary : Object.Ordinary k) (safe : ∀ a, escapesCleanup (Catch.object a) k = false)
  (room : m.blocks.size+9*q.size+23 ≤ 2^31)
  (alloc : b.allocations < 0)

include h budget legal guarded le space ordinary safe room alloc

-- A push aliasing an original item reads the value before the assignment.
-- Exactly q.size copy credits suffice for reserve, but not for push.
example (borrow : q.Borrow j x) (copies : b.copies = q.size) :
    ∃ (out : Memory) (xs : List Item), values xs = q.contents ∧
      Segment program (.live (.invoke i growName [0,1,2] :: k)
        (.ptr x.loc :: .num n :: .ptr s.loc :: vs) m)
        (.live (.propagate (Catch.object (m.blocks.size+13+7*q.size+7)) :: k) vs out)
          (Grow.events m xs) ∧
      Grow.RolledBack m out q.plan (16+9*q.size+7) (m.blocks.size+13+7*q.size+7) 72 ∧
      ItemAt out q.plan x := by
  have run := Grow.fill (last := some x) (i := i) (vs := vs) (order := [0,1,2])
    (stack := .ptr x.loc :: .num n :: .ptr s.loc :: vs) linked h budget legal (by omega)
    guarded (.inl ⟨j,borrow⟩) (by omega : 0 < n) le space rfl ordinary safe room
  have pay : b.spend .allocation = b := Budget.disabled alloc
  rcases run with ⟨_,v,_,_,passed,len,_⟩|⟨v,out,paid,_,_,_,_,contents,passed,stop,path,post,old,_⟩
  · rw [pay] at passed
    change v.size = q.size+1 at len
    have balance := passed.balance.2.1
    unfold Copy.Debited at balance
    omega
  · rw [pay] at passed
    obtain ⟨a,c,_⟩ := passed.balance
    unfold Copy.Debited at a c
    cases stop with
    | allocation => omega
    | copy =>
      have eq : v.size = q.size := by omega
      rw [eq] at contents path post
      rw [show q.size = q.contents.length by simp [Mini.State.size,Mini.State.contents,values],
        List.take_length] at contents
      exact ⟨out,v.items,contents,path,post,old.items x borrow.mem⟩

example (copies : b.copies = q.size) :
    ∃ (out : Memory) (v : Mini.State) (paid : Budget),
      Grow.Pending (Grow.temp m s q n .null) out v paid q.size ∧ v.contents = q.contents ∧
      To program (.live (.invoke i growName [0,1,2] :: k)
        (.ptr .null :: .num n :: .ptr s.loc :: vs) m)
        (.live (Grow.commitCode k) vs out) := by
  have run := Grow.fill (last := none) (i := i) (vs := vs) (order := [0,1,2])
    (stack := .ptr .null :: .num n :: .ptr s.loc :: vs) linked h budget legal (by omega)
    guarded trivial (by omega : 0 < n) le (by change q.size ≤ n; omega) rfl ordinary safe room
  have pay : b.spend .allocation = b := Budget.disabled alloc
  rcases run with ⟨out,v,paid,pending,_,_,contents,run⟩|⟨v,_,paid,_,_,_,lt,_,passed,stop,_⟩
  · exact ⟨out,v,paid,pending,by simpa [Grow.desired,values] using contents,run⟩
  · rw [pay] at passed
    change v.size < q.size at lt
    obtain ⟨a,c,_⟩ := passed.balance
    unfold Copy.Debited at a c
    cases stop <;> omega
